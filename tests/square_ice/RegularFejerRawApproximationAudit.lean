import SquareIce.Analysis.RegularFejerRawApproximation

open Filter MeasureTheory
open scoped BigOperators Topology

#check @SquareIce.Analysis.RegularFejer.fejerWeight
#print axioms SquareIce.Analysis.RegularFejer.fejerWeight
#check @SquareIce.Analysis.RegularFejer.fejerLinePolynomial
#print axioms SquareIce.Analysis.RegularFejer.fejerLinePolynomial
#check @SquareIce.Analysis.RegularFejer.regularFejerSymbol
#print axioms SquareIce.Analysis.RegularFejer.regularFejerSymbol
#check @SquareIce.Analysis.RegularFejer.tendstoUniformly_regularFejerSymbol
#print axioms SquareIce.Analysis.RegularFejer.tendstoUniformly_regularFejerSymbol
#check @SquareIce.Analysis.RegularFejer.periodicKernel_regularFejerSymbol
#print axioms SquareIce.Analysis.RegularFejer.periodicKernel_regularFejerSymbol
#check @SquareIce.Analysis.RegularFejer.hasDerivAt_deriv_regularFejerSymbol
#print axioms SquareIce.Analysis.RegularFejer.hasDerivAt_deriv_regularFejerSymbol
#check @SquareIce.Analysis.RegularFejer.secondDerivativeL1Error
#print axioms SquareIce.Analysis.RegularFejer.secondDerivativeL1Error
#check @SquareIce.Analysis.RegularFejer.tendsto_secondDerivativeL1Error_regularFejerSymbol
#print axioms SquareIce.Analysis.RegularFejer.tendsto_secondDerivativeL1Error_regularFejerSymbol
#check @SquareIce.Analysis.RegularFejer.regularFejerKernel
#print axioms SquareIce.Analysis.RegularFejer.regularFejerKernel
#check @SquareIce.Analysis.RegularFejer.regularFejerKernel_zero
#print axioms SquareIce.Analysis.RegularFejer.regularFejerKernel_zero
#check @SquareIce.Analysis.RegularFejer.summable_regularFejerKernel
#print axioms SquareIce.Analysis.RegularFejer.summable_regularFejerKernel
#check @SquareIce.Analysis.RegularFejer.quadraticFrequency
#print axioms SquareIce.Analysis.RegularFejer.quadraticFrequency
#check @SquareIce.Analysis.RegularFejer.quadraticTail
#print axioms SquareIce.Analysis.RegularFejer.quadraticTail
#check @SquareIce.Analysis.RegularFejer.tsum_norm_regularFejerKernel_sub_le
#print axioms SquareIce.Analysis.RegularFejer.tsum_norm_regularFejerKernel_sub_le
#check @SquareIce.Analysis.RegularFejer.tendsto_tsum_norm_regularFejerKernel_sub
#print axioms SquareIce.Analysis.RegularFejer.tendsto_tsum_norm_regularFejerKernel_sub

open SquareIce.Analysis.RegularFejer

/-- The exact zero mode is independent of both the symbol and the Fejér index. -/
example (m : ℝ → ℂ) (N : ℕ) :
    regularFejerKernel m N 0 - DiscreteMikhlin.periodicKernel m 0 = 0 := by
  rw [regularFejerKernel_zero, sub_self]

/-- A direct client of the full native majorant and limit, retaining every
regularity and derivative witness in the call. -/
example {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) :
    (∀ (N : ℕ) (x : ℝ), HasDerivAt (deriv (regularFejerSymbol m N))
      (regularFejerSymbol m₂ N x) x) ∧
    (∀ N : ℕ,
      (∑' n : ℤ, ‖regularFejerKernel m N n - DiscreteMikhlin.periodicKernel m n‖) ≤
        secondDerivativeL1Error (regularFejerSymbol m₂ N) m₂ * quadraticTail) ∧
    Tendsto (fun N : ℕ =>
      ∑' n : ℤ, ‖regularFejerKernel m N n - DiscreteMikhlin.periodicKernel m n‖)
      atTop (𝓝 0) := by
  exact ⟨hasDerivAt_deriv_regularFejerSymbol hm hm₁ hder hder₁ hm₂,
    tsum_norm_regularFejerKernel_sub_le hm hm₁ hder hder₁ hm₂,
    tendsto_tsum_norm_regularFejerKernel_sub hm hm₁ hder hder₁ hm₂⟩
