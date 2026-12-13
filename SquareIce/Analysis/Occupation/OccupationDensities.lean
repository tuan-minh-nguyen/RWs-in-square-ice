import SquareIce.Analysis.Occupation.OccupationOffset
import SquareIce.Analysis.Occupation.LocalObservables
import SquareIce.Analysis.Occupation.LocalEstimates
import SquareIce.Probability.TiledCorrectorForwardBackwardCurrent

/-! # The two densities of Proposition 6.12 on the probability space of Proposition 6.13 -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

open MeasureTheory
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open SquareIce.ComponentBandBridge.O3LocalDependence
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The stationary density at the origin. For `true` we take the
normalized difference density, and for `false` the energy density. -/
def occupationDensity (R : ℝ) (U : Rect) (P : Datum2) (s : ℝ) (e : Bool)
    (a : Environment × GridOffset (doubleCell U)) : ℝ :=
  augmentedLocalVertexValue (planarAugmentedFaceField R) U
    (if e then fun g => canonicalDifferenceDensity U g P s
     else fun g => canonicalEnergyDensity U g P) (phaseOffsetMap U a) 0

private lemma offset_integral (D : StationaryModel) {U : Rect} (ho : Odd U.m) (ho' : Odd U.n)
    {f : Ω × GridOffset U → ℝ} (hf : Measurable f) :
    (∫ a, f (phaseOffsetMap U a) ∂jointLaw D (doubleCell U)) =
      ∫ a, f a ∂(law D).prod (offsetLaw U) := by
  have h := measurePreserving_phaseOffsetMap D U ho ho'
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

/-- We retain the two mean estimates of Proposition 6.12 with their
original normalizations after adjoining the phase to the offset. -/
theorem occupationDensity_means (D : StationaryModel) {r : ℕ} (hr : 0 < r) (ho : Odd r)
    {R s C δ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h : PlanarLocalEstimates D hr R s C δ p) :
    let U := smallSquare r hr
    let W := doubleCell U
    let μ := jointLaw D W
    let f := occupationDensity R U (pair p (s • p)) s
    (∫ a, f true a ∂μ) ≤ C * δ ∧ |(∫ a, f false a ∂μ) - 2 * s * ‖p‖ ^ 2| ≤ C * s * δ := by
  intro U W μ f
  have hm (Φ : (Face U → ℝ) → Vertex U → ℝ) :=
    offset_integral D (U := U) ho ho (planar_vertex_measurable_bounded R U Φ 0).1
  let P := pair p (s • p)
  unfold f occupationDensity
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [hm (fun g => canonicalDifferenceDensity U g P s),
    hm (fun g => canonicalEnergyDensity U g P)]
  exact ⟨(h.1 0).1, (h.1 0).2.1⟩

private theorem occupation_divergence (R : ℝ) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (a : Environment × GridOffset (doubleCell U)) :
    let V := augmentedLocalEdgeValue (planarAugmentedFaceField R) U Φ
    qfbCurrentDivergence (doubleCell U) (fun i b => V i (phaseOffsetMap U b) 0) a =
      MinimizerDivergence.currentDivergenceData (fun i y => V i (phaseOffsetMap U a) y) 0 := by
  intro V
  have ht (i : Axis) :
      V i (phaseOffsetMap U (jointTranslate (doubleCell U) (-step i) a)) 0 =
        V i (phaseOffsetMap U a) (0 - step i) := by
    rw [phaseOffsetMap_translate]
    simpa only [sub_neg_eq_add, sub_add_cancel] using
      augmentedLocalEdgeValue_translate (planarAugmentedFaceField R) U Φ i
        (-step i) (0 - step i) (phaseOffsetMap U a)
  unfold qfbCurrentDivergence qfbCurrentTranslate
  simp only [Fin.sum_univ_two, ht]
  rfl

private lemma occupation_current_integral (D : StationaryModel) {U : Rect}
    (ho : Odd U.m) (ho' : Odd U.n) (V : Axis → Ω × GridOffset U → ℝ)
    (hV : ∀ i, Measurable (V i) ∧ ∃ K, ∀ a, |V i a| ≤ K) :
    let μ := (law D).prod (offsetLaw U)
    (∫ a, qfbCurrentSquaredNorm (U := doubleCell U)
      (fun i b => V i (phaseOffsetMap U b)) a ∂jointLaw D (doubleCell U)) =
        (∫ a, V 0 a ^ 2 ∂μ) + (∫ a, V 1 a ^ 2 ∂μ) := by
  intro μ
  have hi (i : Axis) : Integrable (fun a => V i a ^ 2) μ := by
    obtain ⟨hi, K, hK⟩ := hV i
    exact Integrable.of_bound (hi.pow_const 2).aestronglyMeasurable (K ^ 2)
      (ae_of_all _ fun a => by
        simpa only [Real.norm_eq_abs, ← abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hK a) 2)
  simp only [qfbCurrentSquaredNorm, Fin.sum_univ_two]
  exact (offset_integral D ho ho' (f := fun a => V 0 a ^ 2 + V 1 a ^ 2)
    (((hV 0).1.pow_const 2).add ((hV 1).1.pow_const 2))).trans (integral_add (hi 0) (hi 1))

private theorem occupation_mean_bound {d g C s δ n : ℝ} (hC : 1 ≤ C)
    (hs : 1 ≤ s) (hδ : δ ≤ 1) (h₀ : 0 ≤ n) (hn : n ≤ 2)
    (h : g ≤ C * δ ∧ |d - 2 * s * n ^ 2| ≤ C * s * δ) :
    d ≤ 10 * C * s ∧ g ≤ 10 * C * s := by
  have hs₀ := zero_le_one.trans hs
  have hC₀ := zero_le_one.trans hC
  have hcs : s ≤ C * s := le_mul_of_one_le_left hs₀ hC
  have hc : C ≤ C * s := le_mul_of_one_le_right hC₀ hs
  have h₁ := (abs_le.mp h.2).2.trans (mul_le_of_le_one_right (by positivity) hδ)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hn 2) (show 0 ≤ 2 * s by positivity)
  have h₃ := h.1.trans (mul_le_of_le_one_right hC₀ hδ)
  constructor <;> linarith

/-- The observable, base term and current on the doubled grid satisfy
the hypotheses of the two occupation estimates in Section 6. -/
theorem occupationDensity_estimates (D : StationaryModel) {r : ℕ} (hr : 0 < r) (ho : Odd r)
    {R s C δ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (hs : 1 ≤ s) (hC : 1 ≤ C)
    (hδ : δ ≤ 1) (hp : ‖p‖ ≤ 2) (h : PlanarLocalEstimates D hr R s C δ p) (e : Bool) :
    let U := smallSquare r hr
    let W := doubleCell U
    let μ := jointLaw D W
    let f := occupationDensity R U (pair p (s • p)) s e
    Measurable f ∧ (∀ a, 0 ≤ f a) ∧ (∫ a, f a ∂μ) ≤ 10 * C * s ∧
    ∃ (b : Environment × GridOffset W → ℝ) (V : Axis → Environment × GridOffset W → ℝ) (K : ℝ),
      Measurable b ∧ (∀ a, |b a| ≤ K) ∧
      (∀ i, Measurable (V i)) ∧ (∀ i a, |V i a| ≤ K) ∧
      (∀ (θ : GridOffset W) {ω η}, BoxArrowAgreement (7 * ⌈R⌉₊) ω η →
        b (ω, θ) = b (η, θ)) ∧
      (∀ a, f a = b a + qfbCurrentDivergence W V a) ∧
      (∫ a, b a ^ 2 ∂μ) ≤ C * s ^ 8 ∧
      (∫ a, qfbCurrentSquaredNorm V a ∂μ) ≤ C * (r : ℝ) ^ 2 * s ^ 14 := by
  intro U W μ f
  let P := pair p (s • p)
  let Φ : (Face U → ℝ) → Vertex U → ℝ :=
    if e then fun g => canonicalDifferenceDensity U g P s else fun g => canonicalEnergyDensity U g P
  let B : (Face U → ℝ) → Vertex U → ℝ :=
    if e then fun g => cellBaseResidualDensity U g P s else fun g => cellBaseEnergyDensity U g P
  let Ψ : (Face U → ℝ) → EdgeField U :=
    if e then fun g => canonicalResidualCurrent U g P s else fun g => canonicalEnergyCurrent U g P
  let G := planarAugmentedFaceField R
  let b (a : Ω × GridOffset U) := augmentedLocalVertexValue G U B a 0
  let V (i : Axis) (a : Ω × GridOffset U) := augmentedLocalEdgeValue G U Ψ i a 0
  have hmap := measurePreserving_phaseOffsetMap D U ho ho
  have hb : Measurable b ∧ ∃ K, ∀ a, |b a| ≤ K :=
    planar_vertex_measurable_bounded R U B 0
  have hv (i : Axis) : Measurable (V i) ∧ ∃ K, ∀ a, |V i a| ≤ K :=
    planar_edge_measurable_bounded R U Ψ i 0
  obtain ⟨K, hK⟩ := hb.2
  choose L hL using fun i => (hv i).2
  refine ⟨(planar_vertex_measurable_bounded R U Φ 0).1.comp hmap.measurable, ?_, ?_,
    fun a => b (phaseOffsetMap U a), fun i a => V i (phaseOffsetMap U a),
    max K (max (L 0) (L 1)), hb.1.comp hmap.measurable, fun a => (hK _).trans (le_max_left _ _),
    fun i => (hv i).1.comp hmap.measurable, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have hnn := planar_densities_nonneg R U P (zero_lt_one.trans_le hs) (phaseOffsetMap U a) 0
    cases e
    · exact hnn.1
    · exact hnn.2
  · have hm := occupation_mean_bound hC hs hδ (norm_nonneg p) hp (occupationDensity_means D hr ho h)
    cases e
    · exact hm.1
    · exact hm.2
  · intro i a
    apply (hL i _).trans
    apply le_max_of_le_right
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro θ ω η ha
    let a := phaseOffsetMap U (ω, θ)
    have hloc := h.2.2.2 a.2 a.1.2 ha
    cases e
    · exact hloc.1
    · exact hloc.2
  · intro a
    have hd := planar_local_divergence R U rfl P s (phaseOffsetMap U a) 0
    rw [occupation_divergence R U Ψ a]
    cases e
    · exact hd.1
    · exact hd.2
  · rw [offset_integral D ho ho (hb.1.pow_const 2)]
    have ht := (h.1 0).2.2.1
    cases e
    · exact (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans ht
    · exact (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans ht
  · rw [occupation_current_integral D ho ho V hv]
    have ht := (h.1 0).2.2.2
    cases e
    · refine le_trans (le_add_of_nonneg_right ?_) ht
      exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    · refine le_trans (le_add_of_nonneg_left ?_) ht
      exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

end
end SquareIce.FiniteCell.ShortInterval
