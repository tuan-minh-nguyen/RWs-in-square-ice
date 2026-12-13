import Mathlib.Analysis.Complex.ExponentialBounds
import SquareIce.Analysis.Occupation.AugmentedField
import SquareIce.Analysis.Occupation.FiniteSetMaximum
import SquareIce.Components.Radius.RealPlanarRadiusMoments
import SquareIce.InfiniteVolume.NativeO3MaximumMoments

/-! # Face moments on the stationary square with a planar radius cutoff -/

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial NativeO3MaximumMoments
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge CumulativeFairResidual RealPlanarRadiusCutoff O3FiniteSetMaximum
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Components SquareIce.TorusLimit

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : Nonempty (Face U) := ⟨(⟨0, U.hm⟩, ⟨0, U.hn⟩)⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)

private lemma one_le_cutoff_log {R : ℝ} (hR : 1 ≤ R) : 1 ≤ Real.log (2 + R) := by
  refine (Real.le_log_iff_exp_le (by linarith)).2 ?_
  linarith only [hR, Real.exp_one_lt_three]

private lemma face_card_log_le (R : ℝ) (U : Rect) (hR : 1 ≤ R) (hm : (U.m : ℝ) ≤ R)
    (hU : U.m = U.n) (k : ℕ) :
    (k : ℝ) + 1 + Real.logb 2 (2 + (Fintype.card (Face U) : ℝ)) ≤
      (k + 1 + 2 / Real.log 2 : ℝ) * Real.log (2 + R) := by
  have hcard : (Fintype.card (Face U) : ℝ) = (U.m : ℝ) ^ 2 := by
    simp [Face, hU, sq]
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 + (U.m : ℝ) ^ 2)
    (show 2 + (U.m : ℝ) ^ 2 ≤ (2 + R) ^ 2 by nlinarith [Nat.cast_nonneg (α := ℝ) U.m])
  rw [Real.log_pow, Nat.cast_ofNat] at h
  rw [hcard, Real.logb, add_mul, div_mul_eq_mul_div]
  exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_cutoff_log hR))
    (div_le_div_of_nonneg_right h (Real.log_nonneg (by norm_num)))

include S hS

/-- We retain the same constants at every moment order before taking the
maximum over the faces. The grid offset is averaged with its uniform law. -/
theorem exists_planarCellFace_factorial_bound :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (R : ℝ) (U : Rect)
      (z : Face U), 1 ≤ R →
      (∫ a, augmentedCellFaceData (planarAugmentedFaceField R) U a 0 z ^ (2*k)
        ∂(law D).prod (offsetLaw U)) ≤
        A * (B * Real.log (2 + R)) ^ k * ((2*k).factorial : ℝ) := by
  obtain ⟨A, B, hA, hB, hm⟩ := exists_planarBand_and_cutoff_factorial_bounds_of_source S hS
  refine ⟨A, 2 * B, hA, by linarith, ?_⟩
  intro k hk R U z hR
  have hM : R - 2 ≤ (⌈R⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil R]
  have hI : (fun r : ℝ => r + 2) ⁻¹' Iic R ⊆ Iic ((⌈R⌉₊ : ℝ) + 1) := by
    rw [preimage_add_two_Iic]
    exact Iic_subset_Iic.mpr hM
  rw [integral_augmentedCellObservable_atZero_eq_fixedOffset D _
    (planarAugmentedFaceField_finite_range R) U (fun g => g z ^ (2 * k))]
  let x := cellAnchor U 0 0 + ((z.1.val : ℤ), (z.2.val : ℤ))
  have he := integral_phaseField_pow_le D (Iic R) ⌈R⌉₊ (2 * k) hI
    (C := A * (B * (1 + Real.log (2 + R))) ^ k * ((2*k).factorial : ℝ))
    (fun y => by simpa only [BandMoments.abs_pow_two_mul] using
      (hm k hk).2 R hR ⌈R⌉₊ hM y) x
  have hl := one_le_cutoff_log hR
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ B * (1 + Real.log (2 + R)))
      (show B * (1 + Real.log (2 + R)) ≤ 2 * B * Real.log (2 + R) by
        nlinarith only [hB, hl]) k) hA.le) (Nat.cast_nonneg _))
  simp only [phaseField_apply_eq_cylinder, cylinder_Iic_eq_dual] at he
  exact he

theorem exists_planarCellFace_pow_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C > (0 : ℝ), ∀ (R : ℝ) (U : Rect) (z : Face U), 1 ≤ R →
      (∫ a, augmentedCellFaceData (planarAugmentedFaceField R) U a 0 z ^ (2*k)
        ∂(law D).prod (offsetLaw U)) ≤ C * Real.log (2 + R) ^ k := by
  obtain ⟨A, B, hA, hB, hm⟩ := exists_planarCellFace_factorial_bound S hS
  refine ⟨A * B ^ k * ((2*k).factorial : ℝ), by positivity, ?_⟩
  intro R U z hR
  exact (hm k hk R U z hR).trans_eq (by rw [mul_pow]; ring)

/-- We take the maximum on a square of side at most the cutoff. Only the
logarithm of the number of faces enters the estimate. -/
theorem exists_planarCellFaceMaxSq_pow_bound (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (R : ℝ) (U : Rect), 1 ≤ R → (U.m : ℝ) ≤ R → U.m = U.n →
      (∫ a, cellFaceMaxSq U (augmentedCellFaceData (planarAugmentedFaceField R) U a 0) ^ k
        ∂(law D).prod (offsetLaw U)) ≤ C * Real.log (2 + R) ^ (3*k) := by
  by_cases hk : k = 0
  · subst k
    exact ⟨1, one_pos, by intros; simp⟩
  obtain ⟨A, B, hA, hB, hm⟩ := exists_planarCellFace_factorial_bound S hS
  let K := (k : ℝ) + 1 + 2 / Real.log 2
  have hK : 0 < K := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [K]
    positivity
  refine ⟨(1 + A) * (16 * B) ^ k * K ^ (2*k), by positivity, ?_⟩
  intro R U hR hr hU
  let G := augmentedJointCellDataMapOfFiniteRange (planarAugmentedFaceField R)
    (planarAugmentedFaceField_finite_range R) U 0
  let X (z : Face U) (a : Ω × GridOffset U) := G.toFun a z
  have hl := one_le_cutoff_log hR
  have hmax := integral_finiteSetMaxSq_pow_le_of_factorial ((law D).prod (offsetLaw U))
    Finset.univ Finset.univ_nonempty X
    (fun z _ => (measurable_pi_apply z).comp G.measurable_toFun)
    (fun z _ p => G.integrable_comp (fun g => g z ^ (2 * p)))
    (show 1 ≤ k by omega) hA.le (show 0 < B * Real.log (2 + R) by positivity)
    (fun z _ p hp => hm p hp R U z hR)
  rw [Finset.card_univ] at hmax
  have hlog := Real.logb_nonneg (b := 2) (by norm_num)
    (show 1 ≤ 2 + (Fintype.card (Face U) : ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Face U))])
  refine hmax.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (face_card_log_le R U hR hr hU k) (2 * k))
    (by positivity)).trans_eq ?_)
  dsimp only [K]
  rw [← mul_assoc 16, mul_pow (16 * B), mul_pow _ (Real.log _), show 3 * k = k + 2*k by omega,
    pow_add]
  ring

end
end SquareIce.FiniteCell.ShortInterval
