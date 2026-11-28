import SquareIce.TorusLimit.ReflectedHeightCounting

open SquareIce.TorusLimit

#check @reflectedBoxHeight_oneLipschitz
#print axioms reflectedBoxHeight_oneLipschitz
#check @reflectedBoxHeight_horizontal_period
#print axioms reflectedBoxHeight_horizontal_period
#check @reflectedBoxHeight_vertical_period
#print axioms reflectedBoxHeight_vertical_period
#check @reflectedBoxHeight_at_interior
#print axioms reflectedBoxHeight_at_interior
#check @paddedPeriodicHeight_oneLipschitz
#print axioms paddedPeriodicHeight_oneLipschitz
#check @paddedPeriodicHeight_eq_on_square
#print axioms paddedPeriodicHeight_eq_on_square
#check @card_pow_le_zeroWindingEnvironment_of_common_boundary
#print axioms card_pow_le_zeroWindingEnvironment_of_common_boundary

private def boxHeight (upper : Bool) (x y : ℤ) : ℤ :=
  if x = 1 ∧ y = 1 then (if upper then 2 else 0) else (x + y) % 2

/-- The two possible values at the centre of a box of side two can be chosen
independently in each of the four boxes and preserved after padding to side six. -/
theorem sixteen_zeroWindingConfigurations_on_side_six :
    16 ≤ Fintype.card (ZeroWindingEnvironment 6) := by
  have bound := card_pow_le_zeroWindingEnvironment_of_common_boundary
    2 1 1 (by decide) (by decide) boxHeight
    (by
      intro upper a b ha₀ ha₁ hb₀ hb₁
      interval_cases a <;> interval_cases b <;> cases upper <;> decide)
    (by
      intro upper a b ha₀ ha₁ hb₀ hb₁
      interval_cases a <;> interval_cases b <;> cases upper <;> decide)
    (by
      intro u v a b ha₀ ha₁ hb₀ hb₁ hboundary
      have h : ¬ (a = 1 ∧ b = 1) := by omega
      simp [boxHeight, h])
    (by intro upper; rfl)
    (by
      intro u v he
      have h := he 1 1 (by decide) (by decide) (by decide) (by decide)
      cases u <;> cases v <;> simp [boxHeight] at h ⊢)
  norm_num [Fintype.card_bool] at bound
  exact bound

#check @sixteen_zeroWindingConfigurations_on_side_six
#print axioms sixteen_zeroWindingConfigurations_on_side_six
