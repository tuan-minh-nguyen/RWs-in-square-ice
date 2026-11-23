import SquareIce.Analysis.SecondFamilyMultiplierL2Verified

open SquareIce MassiveMultiplier

example {μ : ℝ} (hμ : 0 < μ) :
    ‖secondFamilyMultiplierOperator μ hμ‖ ≤ 1 :=
  norm_secondFamilyMultiplierOperator_le hμ

example {μ : ℝ} (hμ : 0 < μ) (n m : TwoIndex) :
    secondFamilyMultiplierOperator μ hμ (lp.single 2 m (1 : ℂ)) n =
      periodicSecondSymbol1Kernel μ (n - m) :=
  secondFamilyMultiplierOperator_single hμ n m

#print axioms secondFamilyMultiplierOperator
#print axioms norm_secondSymbolLp_le
#print axioms norm_secondTorusMultiplication_apply_le
#print axioms norm_secondFamilyMultiplierOperator_le
#print axioms secondFamilyMultiplierOperator_single
