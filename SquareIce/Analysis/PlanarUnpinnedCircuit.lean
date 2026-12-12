import SquareIce.Analysis.PlanarCircuitProbability
import SquareIce.Probability.DKKLMAnnulusCircuitTail
import SquareIce.Components.O1UnpinnedContinuousNesting
import SquareIce.Components.O1SpinFlipSourceInput

/-! # Opposite circuits from the unpinned DKKLM conditional estimate -/

set_option autoImplicit false
set_option warningAsError true

open scoped ENNReal
open MeasureTheory Set
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.UnpinnedDKKLM

namespace SquareIce.FiniteCell.ShortInterval.OppositeCircuitBound

noncomputable section

/-- We retain the same polygon, sign and enclosing property when passing
from the real annulus to the lattice annulus. -/
private theorem jordan_of_plane_circuit {ω : PlaneSpinState} {seed : Lattice}
    {r A : ℕ} (hr : r ≤ A) {κ : ℤ}
    (hc : ω ∈ planeAnnularCircuitEvent (Pick.toReal seed) (A : ℝ) (2 * A) κ) :
    Nonempty (JordanSignedCircuit (planeHeight ω) seed r (2 * A) κ) := by
  obtain ⟨γ, C, hbound, hinside⟩ := hc
  have hann := circuitInAnnulus_floor_add_one_floor_of_polygon_boundary_subset
    (by positivity) (by positivity) C hbound
  rw [Nat.floor_natCast, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul,
    Nat.floor_natCast] at hann
  exact ⟨⟨γ, circuitInAnnulus_mono' (hr.trans (Nat.le_succ _)) le_rfl hann, C, hinside⟩⟩

/-- The positive inner and negative outer circuit on the unpinned law
have opposite signs for either choice of the additive height constant. -/
private theorem ordered_subset_two_orientation (seed : Lattice) (A : ℕ) :
    planeAnnularCircuitEvent (Pick.toReal seed) (16 * A) (2 * (16 * A)) (-1) ∩
      planeAnnularCircuitEvent (Pick.toReal seed) (2 * A) (2 * (2 * A)) 1 ⊆
        Prod.fst ⁻¹' actualFixedRatioTwoOrientationCircuitEvent seed A := by
  rintro ⟨ω, g⟩ ⟨ho, hi⟩
  have hrep : HeightRep ω (planeHeight (ω, g)) :=
    heightRep_add_const (normalizedHeight_rep ω) (twoGaugeOffset g)
  have he : Even (planeHeight (ω, g) 0) := by
    change Even (normalizedHeight ω 0 + twoGaugeOffset g)
    rw [normalizedHeight_zero, zero_add]
    cases g <;> simp [twoGaugeOffset]
  apply (fixedRatioTwoOrientationAtHeight_normalizedHeight_iff hrep he seed A).mpr
  left
  have hin := jordan_of_plane_circuit (ω := (ω, g)) (seed := seed)
    (show A ≤ 2 * A by omega) (κ := 1) (by push_cast; exact hi)
  have hout := jordan_of_plane_circuit (ω := (ω, g)) (seed := seed)
    (show 8 * A ≤ 16 * A by omega) (κ := -1) (by push_cast; exact ho)
  rw [show 2 * (2 * A) = 4 * A by omega] at hin
  rw [show 2 * (16 * A) = 32 * A by omega] at hout
  exact ⟨hin, hout⟩

/-- With $R=2r$ and $m=1$ in DKKLM, Theorem 19.7, equation (342), we
bound the probability that the two nested circuits fail to occur.
The outer circuit is positive and the inner one is negative. -/
theorem signed_circuit_of_arm_bound (π : ProbabilityMeasure Environment) {β : ℝ}
    (hβ : 0 < β)
    (harm : ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
      ∀ (hshift : r + 1 ≤ R - 1) (m : ℕ) (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E →
        (planeSpinLaw π : Measure PlaneSpinState)
          (E ∩ {s | m ≤ continuousSignedK (planeHeight s) x r R hshift 1 (-1)}) ≤
        ENNReal.ofReal ((r / R) ^ (β * (m : ℝ) ^ 2)) *
          (planeSpinLaw π : Measure PlaneSpinState) E) :
    0 < 1 - (1 / 2 : ℝ) ^ β ∧
      ∀ (x : ℝ × ℝ) (a : ℝ), 4 ≤ a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
        ∀ E : Set PlaneSpinState,
          MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] E →
          ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ β) * (planeSpinLaw π : Measure PlaneSpinState) E ≤
            (planeSpinLaw π : Measure PlaneSpinState) (E ∩ planeAnnularCircuitEvent x a (2 * a) κ) := by
  classical
  refine ⟨sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hβ), ?_⟩
  intro x a ha κ hκ E hE
  let μ : Measure PlaneSpinState := planeSpinLaw π
  have hs : a + 1 ≤ 2 * a - 1 := by linarith
  let F : Set PlaneSpinState := {s | 1 ≤ continuousSignedK (planeHeight s) x a (2 * a) hs 1 (-1)}
  have hf := harm x a (2 * a) ha le_rfl hs 1 E hE
  rw [show a / (2 * a) = (1 / 2 : ℝ) by
        have h : 0 < a := by linarith
        field_simp, Nat.cast_one, one_pow, mul_one] at hf
  have hsub : E ⊆ (E ∩ planeAnnularCircuitEvent x a (2 * a) κ) ∪ (E ∩ F) := by
    intro ω hω
    by_cases h : continuousNestedCircuit (planeHeight ω) x a (2 * a) 1 (-1)
    · obtain ⟨γ, η, _, _, ho, hi, hγ, hη, _, hx, hin⟩ := h
      left
      refine ⟨hω, ?_⟩
      rcases hκ with rfl | rfl
      · exact ⟨γ, ho, hγ, hin hx⟩
      · exact ⟨η, hi, hη, hx⟩
    · right
      refine ⟨hω, ?_⟩
      change 1 ≤ continuousSignedK (planeHeight ω) x a (2 * a) hs 1 (-1)
      rw [continuousSignedK, if_neg h]
      exact le_max_left _ _
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.sub_mul (fun _ _ => measure_ne_top _ _), one_mul, tsub_le_iff_right]
  exact (measure_mono (μ := μ) hsub).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl hf))

/-- Assume the conditional signed circuit bound of DKKLM, Corollary 16.6
and Theorem 17.1(vi), in intersection form on the unpinned plane law.
We first estimate the outer circuit and then condition on it at the
inner scale. We forget the gauge only after taking both sign orders. -/
def of_unpinned {D : StationaryModel} {δ : ℝ} (hδ : 0 < δ)
    (hcircuits : ∀ (x : ℝ × ℝ) (a : ℝ), 4 ≤ a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
      ∀ E : Set PlaneSpinState,
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] E →
        ENNReal.ofReal δ * (planeSpinLaw ⟨D.π, D.probability⟩ : Measure PlaneSpinState) E ≤
          (planeSpinLaw ⟨D.π, D.probability⟩ : Measure PlaneSpinState)
            (E ∩ planeAnnularCircuitEvent x a (2 * a) κ)) :
    OppositeCircuitBound D where
  mass := ENNReal.ofReal δ
  mass_pos := ENNReal.ofReal_pos.mpr hδ
  mass_sq_le seed A hA := by
    let π : ProbabilityMeasure Environment := ⟨D.π, D.probability⟩
    let μ : Measure PlaneSpinState := planeSpinLaw π
    let x := Pick.toReal seed
    let a := 2 * (A : ℝ)
    let b := 16 * (A : ℝ)
    let I := planeAnnularCircuitEvent x a (2 * a) 1
    let O := planeAnnularCircuitEvent x b (2 * b) (-1)
    have ha : 4 ≤ a := by unfold a; exact_mod_cast hA
    have hab : 2 * a < b := by dsimp only [a, b] at ha ⊢; linarith only [ha]
    have hext : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] O := by
      apply measurableSet_planeAnnularCircuitEvent_of_disjoint
      rw [Finset.disjoint_left]
      intro z hzO hzI
      rw [mem_annulusEvenFaces] at hzO hzI
      exact (not_lt_of_ge (hzO.2.1.trans hzI.2.2)) hab
    have ho : ENNReal.ofReal δ ≤ μ O := by
      simpa only [measure_univ, mul_one, Set.univ_inter] using
        hcircuits x b (by linarith only [ha, hab]) (-1) (Or.inr rfl) Set.univ MeasurableSet.univ
    have hi : ENNReal.ofReal δ * μ O ≤ μ (O ∩ I) :=
      hcircuits x a ha 1 (Or.inl rfl) O hext
    have hmap : Measure.map Prod.fst μ = D.π := map_fst_planeSpinLaw π
    calc
      _ ≤ ENNReal.ofReal δ * μ O := by rw [pow_two]; exact mul_le_mul_right ho _
      _ ≤ μ (O ∩ I) := hi
      _ ≤ μ (Prod.fst ⁻¹' actualFixedRatioTwoOrientationCircuitEvent seed A) :=
        measure_mono (ordered_subset_two_orientation seed A)
      _ = _ := by
        rw [← hmap, Measure.map_apply measurable_fst
          (measurableSet_actualFixedRatioTwoOrientationCircuitEvent (by omega))]

end
end SquareIce.FiniteCell.ShortInterval.OppositeCircuitBound
