import SquareIce.Analysis.Martingale.BracketSummability
import SquareIce.Analysis.Occupation.OccupationSimultaneous

/-! # Quenched summability and polarization of the bracket -/

set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open ProbabilityTheory
open scoped ENNReal Topology

/-- We can pass to the quenched probabilities even for events defined
by a supremum over uncountably many times. We first enlarge each event
to a measurable set of the same joint probability. -/
theorem ae_summable_commonQuenchedLaw {D : StationaryModel} {U : ℕ → Rect}
    {start : Lattice} {E : ℕ → Set (CommonEnvironment U × QuenchedSpace)}
    (hs : Summable (fun n => (commonQuenchedLaw D U start).real (E n))) :
    ∀ᵐ a ∂commonLaw D U, Summable (fun n =>
      (independentQuenchedLaw a.1.1 start).real (Prod.mk a ⁻¹' E n)) := by
  let μ := commonQuenchedLaw D U start
  let H n := toMeasurable μ (E n)
  let f (n : ℕ) (a : CommonEnvironment U) := commonWalk U start a (Prod.mk a ⁻¹' H n)
  have hf (n : ℕ) : Measurable (f n) :=
    Kernel.measurable_kernel_prodMk_left (measurableSet_toMeasurable _ _)
  have hI (n : ℕ) : (∫⁻ a, f n a ∂commonLaw D U) = μ (E n) :=
    (Measure.compProd_apply (measurableSet_toMeasurable μ (E n))).symm.trans
      (measure_toMeasurable _)
  have hsum : (∫⁻ a, ∑' n, f n a ∂commonLaw D U) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    simp_rw [hI]
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n => (hf n).aemeasurable) hsum] with a ha
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ (ENNReal.summable_toReal ha.ne)
  intro n
  unfold f
  rw [commonWalk_apply]
  exact measureReal_mono (preimage_mono (subset_toMeasurable μ (E n)))

/-- A single exceptional set suffices for every compact time interval
and every positive tolerance. -/
theorem ae_summable_common_deviation {D : StationaryModel} {U : ℕ → Rect}
    {start : Lattice} (Y : ℕ → ℝ → CommonEnvironment U × QuenchedSpace → ℝ)
    (hs : ∀ m ε : ℝ, 0 < m → 0 < ε → Summable (fun n =>
      (commonQuenchedLaw D U start).real {q | ∃ t ∈ Icc 0 m, |Y n t q| > ε})) :
    ∀ᵐ a ∂commonLaw D U, ∀ m ε : ℝ, 0 < m → 0 < ε → Summable (fun n =>
      (independentQuenchedLaw a.1.1 start).real {z | ∃ t ∈ Icc 0 m, |Y n t (a, z)| > ε}) := by
  have h (j k : ℕ) := ae_summable_commonQuenchedLaw
    (hs (j + 1) (1 / (k + 1)) (by positivity) (by positivity))
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (h j)] with a ha
  intro m ε _ hε
  obtain ⟨j, hj⟩ := exists_nat_gt m
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ (ha j k)
  intro n
  refine measureReal_mono ?_
  rintro z ⟨t, ht, he⟩
  exact ⟨t, ⟨ht.1, ht.2.trans (by linarith only [hj])⟩, hk.trans he⟩

/-- The two diagonal limits are one at unit time. For the third direction,
the sum of the coordinate vectors, the limit is two. -/
lemma norm_sq_occupationDirection :
    ‖occupationDirection 0‖ ^ 2 = 1 ∧ ‖occupationDirection 1‖ ^ 2 = 1 ∧
    ‖occupationDirection 2‖ ^ 2 = 2 := by
  refine ⟨by simp [occupationDirection], by simp [occupationDirection], ?_⟩
  change ‖EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single (ι := Fin 2) 1 1‖ ^ 2 = 2
  norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.single_apply]

/-- We recover the off-diagonal covariation from the three quadratic
variations by polarization. -/
def polarizedBracket (q : Fin 3 → ℝ) : ℝ := (q 2 - q 0 - q 1) / 2

theorem summable_bracket_polarization {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : ℕ → ℝ → Ω → Fin 3 → ℝ)
    {m ε : ℝ} (hε : 0 < ε)
    (hs : ∀ i, Summable (fun n => μ.real {z | ∃ t ∈ Icc 0 m,
      |Z n t z i - t * ‖occupationDirection i‖ ^ 2| > ε / 2})) :
    Summable (fun n => μ.real {z | ∃ t ∈ Icc 0 m, |polarizedBracket (Z n t z)| > ε}) := by
  let E (n : ℕ) (i : Fin 3) := {z | ∃ t ∈ Icc 0 m,
    |Z n t z i - t * ‖occupationDirection i‖ ^ 2| > ε / 2}
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ (((hs 0).add (hs 1)).add (hs 2))
  intro n
  refine (measureReal_mono (μ := μ) (s₂ := E n 0 ∪ E n 1 ∪ E n 2) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  rintro z ⟨t, ht, hz⟩
  by_contra he
  have h (i : Fin 3) (hi : z ∉ E n i) :
      |Z n t z i - t * ‖occupationDirection i‖ ^ 2| ≤ ε / 2 :=
    le_of_not_gt fun h => hi ⟨t, ht, h⟩
  have h₀ := h 0 fun h => he (Or.inl (Or.inl h))
  have h₁ := h 1 fun h => he (Or.inl (Or.inr h))
  have h₂ := h 2 fun h => he (Or.inr h)
  obtain ⟨e₀, e₁, e₂⟩ := norm_sq_occupationDirection
  rw [e₀] at h₀
  rw [e₁] at h₁
  rw [e₂] at h₂
  apply not_le.mpr hz
  unfold polarizedBracket
  rw [abs_le] at h₀ h₁ h₂ ⊢
  constructor <;> linarith

/-- The quadratic variation in one of the three directions, divided
by the square of the spatial scale at dyadic time. -/
def scaledPlanarBracket (D : StationaryModel) (x : ℕ) (C₀ A T₀ : ℝ)
    (n : ℕ) (t : ℝ) (q : CommonEnvironment (occupationCells D A) × QuenchedSpace)
    (i : Fin 3) : ℝ :=
  let U := occupationCells D A
  let T := (2 : ℝ) ^ n
  let s := occupationScale D A n
  let R := occupationCutoff D x C₀ A n
  let p := occupationDirection i
  let Q := commonBracketDensity U n R (pair p (s • p))
  commonOccupation U Q q.1 0 (T*t) q.2 / (planarSpatialScale D T₀ T) ^ 2

open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

/-- For almost every augmented environment the quenched probabilities
are summable simultaneously for all three directions, the off-diagonal
entry, every time horizon and every positive tolerance. -/
theorem ae_summable_planar_brackets {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    {β C C₀ a K γ A δ : ℝ} {x : ℕ}
    (hC : 1 ≤ C) (hparam : PlanarOccupationParameters plane.model β x C C₀ a K)
    (hocc : PlanarOccupationEstimate plane.model x C₀ a γ)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hA : 100 < γ * (A - x))
    (hδ : 0 < δ) (hδa : δ < a) (hδ' : δ < 1 / 8) (T₀ : ℝ) :
    let D := plane.model
    let U := occupationCells D A
    let Z := scaledPlanarBracket D x C₀ A T₀
    ∀ᵐ b ∂commonLaw D U, ∀ m ε : ℝ, 0 < m → 0 < ε →
      let μ := independentQuenchedLaw b.1.1 0
      (∀ i, Summable (fun n => μ.real {z | ∃ t ∈ Icc 0 m,
        |Z n t (b, z) i - t * ‖occupationDirection i‖ ^ 2| > ε})) ∧
      Summable (fun n => μ.real {z | ∃ t ∈ Icc 0 m, |polarizedBracket (Z n t (b, z))| > ε}) := by
  intro D U Z
  have hs (i : Fin 3) := ae_summable_common_deviation (D := D) (U := U) (start := 0)
    (fun n t q => Z n t q i - t * ‖occupationDirection i‖ ^ 2)
    (fun _ _ hm hε => summable_planar_bracket_error plane S hS P hmix hC hparam hocc
      hγ hγ₁ hA hδ hδa hδ' hm hε T₀ (norm_occupationDirection_le i))
  filter_upwards [ae_all_iff.mpr hs] with b hb
  intro m ε hm hε μ
  exact ⟨fun i => hb i m ε hm hε, summable_bracket_polarization μ
    (fun n t z => Z n t (b, z)) hε (fun i => hb i m (ε / 2) hm (by positivity))⟩

end
end SquareIce.FiniteCell.ShortInterval
