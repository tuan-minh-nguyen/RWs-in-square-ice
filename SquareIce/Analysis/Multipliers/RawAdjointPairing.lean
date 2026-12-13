import SquareIce.Analysis.Multipliers.FirstFamilyDualKernel

open scoped BigOperators ENNReal NNReal ComplexConjugate
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier

noncomputable section

/-- Reversed-conjugate raw convolution pairing.  The test function is
supported on a finite set, so no unjustified infinite double-sum exchange is
used. -/
theorem kernelConvolution_pairing_finset {K Ka f : TwoIndex → ℂ}
    (hK : Summable K) {B : ℝ} (hf : ∀ m, ‖f m‖ ≤ B)
    (hKa : ∀ k, Ka k = conj (K (-k)))
    (s : Finset TwoIndex) (g : TwoIndex → ℂ)
    (hg : ∀ n, n ∉ s → g n = 0) :
    ∑ n ∈ s, conj (kernelConvolution K f n) * g n =
      ∑' m, conj (f m) * kernelConvolution Ka g m := by
  have hpoint (m : TwoIndex) :
      conj (f m) * kernelConvolution Ka g m =
        ∑ n ∈ s, conj (f m) * (conj (K (n - m)) * g n) := by
    unfold kernelConvolution
    have hterm (n : TwoIndex) : Ka (m - n) * g n = conj (K (n - m)) * g n := by
      rw [hKa]
      congr 3
      abel
    simp_rw [hterm]
    rw [tsum_eq_sum (s := s)]
    · rw [Finset.mul_sum]
    · intro n hn
      simp [hg n hn]
  simp_rw [hpoint]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    unfold kernelConvolution
    rw [Complex.conj_tsum, ← tsum_mul_right]
    apply tsum_congr
    intro m
    simp only [map_mul]
    ring
  · intro n hn
    have hrow : Summable (fun m => K (n - m) * f m) :=
      summable_kernelConvolution_terms_of_bound hK hf n
    have hconj : Summable (fun m => conj (K (n - m) * f m)) :=
      summable_star_iff.mpr hrow
    have heq : (fun m => conj (f m) * (conj (K (n - m)) * g n)) =
        (fun m => conj (K (n - m) * f m) * g n) := by
      funext m
      simp only [map_mul]
      ring
    rw [heq]
    exact hconj.mul_right (g n)

end
end SquareIce.MassiveMultiplier
