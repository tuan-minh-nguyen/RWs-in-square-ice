import SquareIce.Probability.RaySpinkaAdaptiveOriginalOutputVector

/-!
# Dependence of the unconditioned original-diamond output coordinates

The unconditioned output law is the uniform pushforward of every original
colouring, including all regular-fallback duplicates. This module computes its
centre, east and joint centre/east marginal PMFs as exact finite sums. It then
proves that the joint law is not the product of its two scalar marginals.

The contrast is explicit at `(2,-1)`: that joint value has probability zero,
although both corresponding scalar values have positive probability. The
argument covers every off-good colouring and every fallback contribution. It
is a finite fixed-diamond statement, not a general spatial-mixing assertion.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

local instance diamondOutputDependenceColouringNonempty : Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- Explicit centre value supplied by the plus donor, independently of whether
its fibre is selected directly or through the regular fallback. -/
theorem originalDiamondDonorVector_plus_centre :
    originalDiamondVectorCentre (originalDiamondDonorVector diamondPlus_finite) = 2 := by
  change diamondSampledHeight diamondPlus_finite 0 = 2
  rw [diamondSampledHeight, diamondHeight_zero]
  with_unfolding_all change (diamondAnchor
    (if h : LevelReflectionCompatible diamondModel diamondRegion 0 diamondPlus_finite ∧
        diamondPlus_finite.1 diamondOrigin ≠ 0 then
      (⟨diamondPlus_finite, h⟩ : DiamondAdaptiveFiber) else diamondPlusFiber) = 2)
  by_cases h : LevelReflectionCompatible diamondModel diamondRegion 0 diamondPlus_finite ∧
      diamondPlus_finite.1 diamondOrigin ≠ 0
  · refine (congrArg diamondAnchor (dif_pos h)).trans ?_
    norm_num [diamondAnchor, diamondOrigin, diamondPlus_finite_apply,
      diamondPlusColor, alternatingColor, EvenVertex, parity_simps]
    decide
  · refine (congrArg diamondAnchor (dif_neg h)).trans ?_
    norm_num [diamondAnchor, diamondPlusFiber, diamondOrigin, diamondPlus_finite_apply,
      diamondPlusColor, alternatingColor, EvenVertex, parity_simps]
    decide

/-- Explicit centre value supplied by the minus donor. -/
theorem originalDiamondDonorVector_minus_centre :
    originalDiamondVectorCentre (originalDiamondDonorVector diamondMinus_finite) = -2 := by
  change diamondSampledHeight diamondMinus_finite 0 = -2
  rw [diamondSampledHeight, diamondHeight_zero]
  with_unfolding_all change (diamondAnchor
    (if h : LevelReflectionCompatible diamondModel diamondRegion 0 diamondMinus_finite ∧
        diamondMinus_finite.1 diamondOrigin ≠ 0 then
      (⟨diamondMinus_finite, h⟩ : DiamondAdaptiveFiber) else diamondPlusFiber) = -2)
  by_cases h : LevelReflectionCompatible diamondModel diamondRegion 0 diamondMinus_finite ∧
      diamondMinus_finite.1 diamondOrigin ≠ 0
  · refine (congrArg diamondAnchor (dif_pos h)).trans ?_
    norm_num [diamondAnchor, diamondOrigin, diamondMinus_finite_apply, diamondMinusColor]
  · exact (h ⟨diamondMinus_compatible, by
      simp [diamondOrigin, diamondMinus_finite_apply, diamondMinusColor]⟩).elim

/-- Explicit east value supplied by the plus donor. -/
theorem originalDiamondDonorVector_plus_east :
    originalDiamondVectorEast (originalDiamondDonorVector diamondPlus_finite) = 1 := by
  change diamondSampledHeight diamondPlus_finite (1, 0) = 1
  rw [diamondSampledHeight]
  with_unfolding_all change (diamondHeight
    (if h : LevelReflectionCompatible diamondModel diamondRegion 0 diamondPlus_finite ∧
        diamondPlus_finite.1 diamondOrigin ≠ 0 then
      (⟨diamondPlus_finite, h⟩ : DiamondAdaptiveFiber) else diamondPlusFiber) (1, 0) = 1)
  by_cases h : LevelReflectionCompatible diamondModel diamondRegion 0 diamondPlus_finite ∧
      diamondPlus_finite.1 diamondOrigin ≠ 0
  · refine (congrArg (fun c : DiamondAdaptiveFiber => diamondHeight c (1, 0))
      (dif_pos h)).trans ?_
    let c : DiamondAdaptiveFiber := ⟨diamondPlus_finite, h⟩
    change diamondHeight c (1, 0) = 1
    have hl := lift_east_coord (diamondGlobalColor c) (diamondGlobalColor_proper c)
      (diamondAnchor c) 0 0
    change diamondHeight c (1, 0) - diamondHeight c 0 =
      eastStep (diamondGlobalColor c) 0 at hl
    rw [diamondHeight_zero] at hl
    have horigin : diamondGlobalColor c 0 = 2 := by
      rw [diamondGlobalColor_origin]
      exact diamondPlusColor_zero
    have heast : diamondGlobalColor c (1, 0) = 1 := by
      rw [show (1, 0) = diamondEast.1 from rfl, diamondGlobalColor_east]
      norm_num [c, diamondEast, diamondPlus_finite_apply, diamondPlusColor,
        diamondOutside, alternatingColor, EvenVertex, parity_simps]
    simp only [eastStep] at hl
    change diamondHeight c (1, 0) - diamondAnchor c =
      colorIncrement (diamondGlobalColor c 0) (diamondGlobalColor c (1, 0)) at hl
    rw [horigin, heast] at hl
    have ha : diamondAnchor c = 2 := by
      norm_num [diamondAnchor, c, diamondOrigin, diamondPlus_finite_apply, diamondPlusColor]
      decide
    rw [ha] at hl
    have hcol : colorIncrement (2 : ZMod 3) 1 = -1 := by decide
    rw [hcol] at hl
    omega
  · exact (h ⟨diamondPlus_compatible, by
      simp [diamondOrigin, diamondPlus_finite_apply, diamondPlusColor]
      decide⟩).elim

/-- Explicit east value supplied by the minus donor. -/
theorem originalDiamondDonorVector_minus_east :
    originalDiamondVectorEast (originalDiamondDonorVector diamondMinus_finite) = -1 := by
  change diamondSampledHeight diamondMinus_finite (1, 0) = -1
  rw [diamondSampledHeight]
  with_unfolding_all change (diamondHeight
    (if h : LevelReflectionCompatible diamondModel diamondRegion 0 diamondMinus_finite ∧
        diamondMinus_finite.1 diamondOrigin ≠ 0 then
      (⟨diamondMinus_finite, h⟩ : DiamondAdaptiveFiber) else diamondPlusFiber) (1, 0) = -1)
  by_cases h : LevelReflectionCompatible diamondModel diamondRegion 0 diamondMinus_finite ∧
      diamondMinus_finite.1 diamondOrigin ≠ 0
  · refine (congrArg (fun c : DiamondAdaptiveFiber => diamondHeight c (1, 0))
      (dif_pos h)).trans ?_
    let c : DiamondAdaptiveFiber := ⟨diamondMinus_finite, h⟩
    change diamondHeight c (1, 0) = -1
    have hl := lift_east_coord (diamondGlobalColor c) (diamondGlobalColor_proper c)
      (diamondAnchor c) 0 0
    change diamondHeight c (1, 0) - diamondHeight c 0 =
      eastStep (diamondGlobalColor c) 0 at hl
    rw [diamondHeight_zero] at hl
    have horigin : diamondGlobalColor c 0 = 1 := by
      rw [diamondGlobalColor_origin]
      exact diamondMinusColor_zero
    have heast : diamondGlobalColor c (1, 0) = 2 := by
      rw [show (1, 0) = diamondEast.1 from rfl, diamondGlobalColor_east]
      norm_num [c, diamondEast, diamondMinus_finite_apply, diamondMinusColor,
        unitCross, diamondOutside, alternatingColor, EvenVertex, parity_simps]
    simp only [eastStep] at hl
    change diamondHeight c (1, 0) - diamondAnchor c =
      colorIncrement (diamondGlobalColor c 0) (diamondGlobalColor c (1, 0)) at hl
    rw [horigin, heast] at hl
    have ha : diamondAnchor c = -2 := by
      norm_num [diamondAnchor, c, diamondOrigin, diamondMinus_finite_apply, diamondMinusColor]
    rw [ha] at hl
    have hcol : colorIncrement (1 : ZMod 3) 2 = 1 := by decide
    rw [hcol] at hl
    omega
  · exact (h ⟨diamondMinus_compatible, by
      simp [diamondOrigin, diamondMinus_finite_apply, diamondMinusColor]⟩).elim

/-- Unconditioned centre marginal of the full original output vector. -/
noncomputable def originalDiamondOutputCentreLaw : PMF ℤ :=
  originalDiamondOutputVectorLaw.map originalDiamondVectorCentre

/-- Unconditioned east marginal of the full original output vector. -/
noncomputable def originalDiamondOutputEastLaw : PMF ℤ :=
  originalDiamondOutputVectorLaw.map originalDiamondVectorEast

/-- Unconditioned joint centre/east marginal of the original output vector. -/
noncomputable def originalDiamondOutputCentreEastLaw : PMF (ℤ × ℤ) :=
  originalDiamondOutputVectorLaw.map originalDiamondVectorCentreEast

/-- The independent product formed from the two scalar output marginals. This
is a comparison law only; the final theorem proves that it is not the joint law. -/
noncomputable def originalDiamondIndependentCentreEastLaw : PMF (ℤ × ℤ) :=
  originalDiamondOutputCentreLaw.bind fun x =>
    originalDiamondOutputEastLaw.map fun y => (x, y)

/-- The centre marginal as a direct uniform pushforward over original donors. -/
theorem originalDiamondOutputCentreLaw_eq_map :
    originalDiamondOutputCentreLaw =
      (PMF.uniformOfFintype (Coloring diamondModel)).map
        (fun d => originalDiamondVectorCentre (originalDiamondDonorVector d)) := by
  rw [originalDiamondOutputCentreLaw, originalDiamondOutputVectorLaw, PMF.map_comp]
  rfl

/-- The east marginal as a direct uniform pushforward over original donors. -/
theorem originalDiamondOutputEastLaw_eq_map :
    originalDiamondOutputEastLaw =
      (PMF.uniformOfFintype (Coloring diamondModel)).map
        (fun d => originalDiamondVectorEast (originalDiamondDonorVector d)) := by
  rw [originalDiamondOutputEastLaw, originalDiamondOutputVectorLaw, PMF.map_comp]
  rfl

/-- The joint marginal as a direct uniform pushforward over original donors. -/
theorem originalDiamondOutputCentreEastLaw_eq_map :
    originalDiamondOutputCentreEastLaw =
      (PMF.uniformOfFintype (Coloring diamondModel)).map
        (fun d => originalDiamondVectorCentreEast (originalDiamondDonorVector d)) := by
  rw [originalDiamondOutputCentreEastLaw, originalDiamondOutputVectorLaw, PMF.map_comp]
  rfl

/-- The literal original-pair law has the declared unconditioned centre marginal. -/
theorem originalDiamondPairLaw_map_outputCentre :
    originalDiamondPairLaw.map originalDiamondSplicedCentre =
      originalDiamondOutputCentreLaw := by
  rw [originalDiamondOutputCentreLaw, ← originalDiamondPairLaw_map_splicedFirstVector,
    PMF.map_comp]
  rfl

/-- The literal original-pair law has the declared unconditioned east marginal. -/
theorem originalDiamondPairLaw_map_outputEast :
    originalDiamondPairLaw.map originalDiamondSplicedEast =
      originalDiamondOutputEastLaw := by
  rw [originalDiamondOutputEastLaw, ← originalDiamondPairLaw_map_splicedFirstVector,
    PMF.map_comp]
  rfl

/-- The literal original-pair law has the declared joint output marginal. -/
theorem originalDiamondPairLaw_map_outputCentreEast :
    originalDiamondPairLaw.map originalDiamondSplicedCentreEast =
      originalDiamondOutputCentreEastLaw := by
  rw [originalDiamondOutputCentreEastLaw, ← originalDiamondPairLaw_map_splicedFirstVector,
    PMF.map_comp]
  rfl

private lemma uniformOriginalDiamond_map_apply {α : Type*} [DecidableEq α]
    (F : Coloring diamondModel → α) (a : α) :
    ((PMF.uniformOfFintype (Coloring diamondModel)).map F) a =
      ∑ d : Coloring diamondModel,
        if a = F d then (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro d _hd
  rw [PMF.uniformOfFintype_apply]
  by_cases h : a = F d <;> simp [h]

/-- Exact point masses of the unconditioned centre marginal. Repeated donor
values, including fallback duplicates, remain separate summands. -/
theorem originalDiamondOutputCentreLaw_apply (z : ℤ) :
    originalDiamondOutputCentreLaw z =
      ∑ d : Coloring diamondModel,
        if z = originalDiamondVectorCentre (originalDiamondDonorVector d) then
          (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ else 0 := by
  rw [originalDiamondOutputCentreLaw_eq_map]
  exact uniformOriginalDiamond_map_apply _ z

/-- Exact point masses of the unconditioned east marginal. -/
theorem originalDiamondOutputEastLaw_apply (z : ℤ) :
    originalDiamondOutputEastLaw z =
      ∑ d : Coloring diamondModel,
        if z = originalDiamondVectorEast (originalDiamondDonorVector d) then
          (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ else 0 := by
  rw [originalDiamondOutputEastLaw_eq_map]
  exact uniformOriginalDiamond_map_apply _ z

/-- Exact point masses of the unconditioned joint centre/east marginal. -/
theorem originalDiamondOutputCentreEastLaw_apply (z : ℤ × ℤ) :
    originalDiamondOutputCentreEastLaw z =
      ∑ d : Coloring diamondModel,
        if z = originalDiamondVectorCentreEast (originalDiamondDonorVector d) then
          (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ else 0 := by
  rw [originalDiamondOutputCentreEastLaw_eq_map]
  exact uniformOriginalDiamond_map_apply _ z

/-- Pointwise product formula for the independent comparison law. -/
theorem originalDiamondIndependentCentreEastLaw_apply (z : ℤ × ℤ) :
    originalDiamondIndependentCentreEastLaw z =
      originalDiamondOutputCentreLaw z.1 * originalDiamondOutputEastLaw z.2 := by
  classical
  rcases z with ⟨x, y⟩
  rw [originalDiamondIndependentCentreEastLaw, PMF.bind_apply]
  have hmap (x' : ℤ) :
      (originalDiamondOutputEastLaw.map fun y' => (x', y')) (x, y) =
        if x' = x then originalDiamondOutputEastLaw y else 0 := by
    by_cases hx : x' = x
    · subst x'
      simp only [PMF.map_apply, Prod.mk.injEq, true_and, if_true]
      exact (tsum_eq_single y (fun y' hy' => if_neg (Ne.symm hy'))).trans (if_pos rfl)
    · simp [PMF.map_apply, hx, Ne.symm hx]
  simp_rw [hmap]
  rw [tsum_eq_single x]
  · simp
  · intro x' hx'
    simp [hx']

private lemma invCard_le_uniformOriginalDiamond_map_apply {α : Type*} [DecidableEq α]
    (F : Coloring diamondModel → α) (a : α) (d : Coloring diamondModel)
    (hd : F d = a) :
    (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ ≤
      ((PMF.uniformOfFintype (Coloring diamondModel)).map F) a := by
  rw [uniformOriginalDiamond_map_apply]
  calc
    (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ =
        if a = F d then (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ else 0 := by
      simp [hd]
    _ ≤ ∑ c : Coloring diamondModel,
        if a = F c then (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ else 0 := by
      exact Finset.single_le_sum
        (f := fun c : Coloring diamondModel =>
          if a = F c then (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ else 0)
        (fun _c _hc => bot_le) (Finset.mem_univ d)

/-- The centre value `2` has strictly positive unconditioned probability. -/
theorem originalDiamondOutputCentreLaw_two_pos :
    0 < originalDiamondOutputCentreLaw 2 := by
  rw [originalDiamondOutputCentreLaw_eq_map]
  exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    (invCard_le_uniformOriginalDiamond_map_apply _ 2 diamondPlus_finite
      originalDiamondDonorVector_plus_centre)

/-- The east value `-1` has strictly positive unconditioned probability. -/
theorem originalDiamondOutputEastLaw_negOne_pos :
    0 < originalDiamondOutputEastLaw (-1) := by
  rw [originalDiamondOutputEastLaw_eq_map]
  exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    (invCard_le_uniformOriginalDiamond_map_apply _ (-1) diamondMinus_finite
      originalDiamondDonorVector_minus_east)

/-- No original colouring produces the mixed centre/east value `(2,-1)`.
Sampling compatibility and the plus-fibre fallback make no difference: every
sampled height has unit increments along the east edge. -/
theorem originalDiamondOutputCentreEastLaw_two_negOne :
    originalDiamondOutputCentreEastLaw (2, -1) = 0 := by
  rw [originalDiamondOutputCentreEastLaw_apply]
  apply Finset.sum_eq_zero
  intro d _hd
  have hne : ((2, -1) : ℤ × ℤ) ≠
      originalDiamondVectorCentreEast (originalDiamondDonorVector d) := by
    intro h
    have hc := congrArg Prod.fst h
    have he := congrArg Prod.snd h
    change 2 = diamondSampledHeight d 0 at hc
    change -1 = diamondSampledHeight d (1, 0) at he
    have hs := (diamondSampledHeight_isHeight d 0).1
    change |diamondSampledHeight d (1, 0) - diamondSampledHeight d 0| = 1 at hs
    rw [← hc, ← he] at hs
    norm_num at hs
  simp [hne]

/-- The unconditioned centre and east coordinates are not independent: their
actual joint PMF differs from the product of the two actual scalar marginals. -/
theorem originalDiamondOutputCentreEastLaw_ne_independent :
    originalDiamondOutputCentreEastLaw ≠ originalDiamondIndependentCentreEastLaw := by
  intro h
  have ha := congrArg (fun μ : PMF (ℤ × ℤ) => μ (2, -1)) h
  rw [originalDiamondOutputCentreEastLaw_two_negOne,
    originalDiamondIndependentCentreEastLaw_apply] at ha
  have hp : 0 < originalDiamondOutputCentreLaw 2 * originalDiamondOutputEastLaw (-1) :=
    ENNReal.mul_pos (ne_of_gt originalDiamondOutputCentreLaw_two_pos)
      (ne_of_gt originalDiamondOutputEastLaw_negOne_pos)
  exact hp.ne ha

end

end SquareIce.RaySpinka
