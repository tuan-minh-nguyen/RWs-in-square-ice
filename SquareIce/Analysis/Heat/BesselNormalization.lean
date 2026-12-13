import Mathlib.Analysis.SpecialFunctions.Exponential
import SquareIce.Analysis.Heat.ModifiedBesselOrder

/-!
# Exact normalization of the classical lattice heat kernel

We define the modified Bessel coefficients by their factorial power series and
identify them with the diagonal slices of a product of two exponential series.
Summing all diagonal slices therefore proves the exact mass-one law, without
using a Fourier identity or a semigroup identity.
-/

open scoped BigOperators Topology
open Filter Set

namespace SquareIce
namespace MassiveHeat

noncomputable section

/-- The scalar parameter `r` is half the conventional Bessel argument. -/
def besselSeries (r : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, r ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))

/-- The diagonal-series coefficient is the canonical modified Bessel function,
with argument doubled to match the fiber computation. -/
lemma modifiedBesselI_two_mul_eq_besselSeries (r : ℝ) (n : ℕ) :
    modifiedBesselI n (2 * r) = besselSeries r n := by
  unfold modifiedBesselI besselSeries
  simp only [show 2 * r / 2 = r by ring, besselSeriesTerm]

/-- The two exponential series forming the Laurent generating function. -/
def expTerm (r : ℝ) (n : ℕ) : ℝ := r ^ n / (n.factorial : ℝ)

/-- The summand on `ℕ × ℕ` whose diagonal `a - b = k` is a Bessel series. -/
def pairTerm (r : ℝ) (p : ℕ × ℕ) : ℝ := expTerm r p.1 * expTerm r p.2

/-- The actual kernel is the one defined in `ModifiedBesselOrder`. -/

lemma summable_norm_expTerm (r : ℝ) : Summable (fun n : ℕ => ‖expTerm r n‖) := by
  convert Real.summable_pow_div_factorial ‖r‖ using 1
  ext n
  simp [expTerm, norm_div, norm_pow]

lemma summable_expTerm (r : ℝ) : Summable (expTerm r) :=
  (summable_norm_expTerm r).of_norm

lemma tsum_expTerm (r : ℝ) : ∑' n : ℕ, expTerm r n = Real.exp r := by
  rw [Real.exp_eq_exp_ℝ]
  exact (congrFun NormedSpace.exp_eq_tsum_div r).symm

lemma summable_pairTerm (r : ℝ) : Summable (pairTerm r) := by
  exact summable_mul_of_summable_norm (summable_norm_expTerm r) (summable_norm_expTerm r)

lemma hasSum_pairTerm (r : ℝ) : HasSum (pairTerm r) (Real.exp (2 * r)) := by
  have hsum : ∑' p : ℕ × ℕ, pairTerm r p = Real.exp (2 * r) := by
    unfold pairTerm
    rw [← tsum_mul_tsum_of_summable_norm (summable_norm_expTerm r)
      (summable_norm_expTerm r)]
    change (∑' n : ℕ, expTerm r n) * (∑' n : ℕ, expTerm r n) = _
    rw [tsum_expTerm, ← Real.exp_add]
    congr 1
    ring
  exact hsum ▸ (summable_pairTerm r).hasSum

/-- The positive diagonal fiber is parametrized by its second coordinate. -/
def positiveDiagonalEquiv (n : ℕ) :
    ℕ ≃ ((fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) ⁻¹' {(n : ℤ)}) where
  toFun j := ⟨(j + n, j), by simp⟩
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp
      have h := p.property
      simp only [mem_preimage, mem_singleton_iff] at h
      omega
    · rfl

/-- The negative diagonal fiber is parametrized by its first coordinate. -/
def negativeDiagonalEquiv (n : ℕ) :
    ℕ ≃ ((fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) ⁻¹' {-(n : ℤ)}) where
  toFun j := ⟨(j, j + n), by simp⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      have h := p.property
      simp only [mem_preimage, mem_singleton_iff] at h
      omega

lemma pairTerm_eq_besselSummand (r : ℝ) (n j : ℕ) :
    pairTerm r (j + n, j) =
      r ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ)) := by
  simp only [pairTerm, expTerm]
  rw [div_mul_div_comm, ← pow_add]
  rw [show (j + n) + j = 2 * j + n by omega]
  ring

lemma pairTerm_swap_eq_besselSummand (r : ℝ) (n j : ℕ) :
    pairTerm r (j, j + n) =
      r ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ)) := by
  simp only [pairTerm, expTerm]
  rw [div_mul_div_comm, ← pow_add]
  rw [show j + (j + n) = 2 * j + n by omega]

lemma tsum_positiveDiagonal (r : ℝ) (n : ℕ) :
    (∑' p : ((fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) ⁻¹' {(n : ℤ)}),
      pairTerm r p.1) = besselSeries r n := by
  rw [← (positiveDiagonalEquiv n).tsum_eq (fun p => pairTerm r p.1)]
  unfold besselSeries
  apply tsum_congr
  intro j
  exact pairTerm_eq_besselSummand r n j

lemma tsum_negativeDiagonal (r : ℝ) (n : ℕ) :
    (∑' p : ((fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) ⁻¹' {-(n : ℤ)}),
      pairTerm r p.1) = besselSeries r n := by
  rw [← (negativeDiagonalEquiv n).tsum_eq (fun p => pairTerm r p.1)]
  unfold besselSeries
  apply tsum_congr
  intro j
  exact pairTerm_swap_eq_besselSummand r n j

end
end MassiveHeat
end SquareIce

namespace SquareIce
namespace MassiveHeat

noncomputable section

lemma tsum_diagonal (r : ℝ) (k : ℤ) :
    (∑' p : ((fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) ⁻¹' {k}),
      pairTerm r p.1) = besselSeries r k.natAbs := by
  rcases Int.natAbs_eq k with hk | hk
  · rw [hk]
    simpa only [Int.natCast_natAbs, Int.natAbs_abs] using tsum_positiveDiagonal r k.natAbs
  · rw [hk]
    simpa only [Int.natCast_natAbs, Int.natAbs_abs, Int.natAbs_neg] using
      tsum_negativeDiagonal r k.natAbs

/-- The Laurent generating function at `t = 1`, summed over all integer
indices. Absolute summability is provided by the product exponential series. -/
theorem hasSum_besselSeries (r : ℝ) :
    HasSum (fun k : ℤ => besselSeries r k.natAbs) (Real.exp (2 * r)) := by
  have h := (hasSum_pairTerm r).tsum_fiberwise
    (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
  apply h.congr_fun
  intro k
  exact (tsum_diagonal r k).symm

lemma summable_besselSeries (r : ℝ) : Summable (fun k : ℤ => besselSeries r k.natAbs) :=
  (hasSum_besselSeries r).summable

lemma modifiedBesselI_two_mul (s : ℝ) (n : ℕ) :
    modifiedBesselI n (2 * s) = besselSeries s n :=
  modifiedBesselI_two_mul_eq_besselSeries s n

/-- Exact mass-one law for `exp (-2s) I_|k|(2s)` on the whole integer line. -/
theorem hasSum_classicalWalkKernel (s : ℝ) : HasSum (classicalWalkKernel s) 1 := by
  have h := (hasSum_besselSeries s).mul_left (Real.exp (-2 * s))
  have hmass : Real.exp (-2 * s) * Real.exp (2 * s) = 1 := by
    rw [← Real.exp_add]
    have hz : -2 * s + 2 * s = 0 := by ring
    rw [hz, Real.exp_zero]
  rw [hmass] at h
  change HasSum (fun k : ℤ => Real.exp (-2 * s) * modifiedBesselI k.natAbs (2 * s)) 1
  simpa only [modifiedBesselI_two_mul] using h

lemma summable_classicalWalkKernel (s : ℝ) : Summable (classicalWalkKernel s) :=
  (hasSum_classicalWalkKernel s).summable

theorem tsum_classicalWalkKernel (s : ℝ) : ∑' k : ℤ, classicalWalkKernel s k = 1 :=
  (hasSum_classicalWalkKernel s).tsum_eq

lemma besselSeries_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ besselSeries r n := by
  unfold besselSeries
  apply tsum_nonneg
  intro j
  positivity

/-- Nonnegativity and summable monotonicity are imported from the canonical
order layer; they are not duplicated with a competing kernel definition. -/

@[simp] lemma classicalWalkKernel_neg (s : ℝ) (k : ℤ) :
    classicalWalkKernel s (-k) = classicalWalkKernel s k := by
  simp [classicalWalkKernel]

/-- All non-center/non-monotonicity hypotheses of the existing first-difference
heat estimate are discharged for the actual classical-walk kernel. -/
theorem classicalWalkKernel_summable_even_nonneg_mass {s : ℝ} (hs : 0 ≤ s) :
    Summable (classicalWalkKernel s) ∧
      (∀ k : ℤ, classicalWalkKernel s (-k) = classicalWalkKernel s k) ∧
      (∀ k : ℤ, 0 ≤ classicalWalkKernel s k) ∧
      (∑' k : ℤ, classicalWalkKernel s k = 1) := by
  exact ⟨summable_classicalWalkKernel s, classicalWalkKernel_neg s,
    classicalWalkKernel_nonneg hs, tsum_classicalWalkKernel s⟩

end
end MassiveHeat
end SquareIce
