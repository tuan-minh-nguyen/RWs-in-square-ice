import SquareIce.Probability.RaySpinkaAdaptiveOriginalGoodLaw

/-!
# A joint interior-coordinate law for the original adaptive good splice

On the explicit four-pair good event, the literal original adaptive splice
inserts its second donor on the whole radius-two diamond.  Thus the first
post-splice height at the centre and at `(1,0)` has the exact joint two-point
law on `(2,1)` and `(-2,-1)`.  These coordinates are completely coupled, not
independent.  The statement remains conditional on the named good event and
says nothing about off-event output, other successful pairs, global mixing or
QIP.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The first full output height before selecting a coordinate in the literal
original adaptive splice.  Failure retains the first input, exactly as in
`originalDiamondSplicedCentre`. -/
noncomputable def originalDiamondSplicedFirstHeight
    (q : Unit × (Coloring diamondModel × Coloring diamondModel)) : ℤ × ℤ → ℤ :=
  (if CommonZeroHeightLoop DiamondLoopSuccessState
      (diamondSampledHeight q.2.1) (diamondSampledHeight q.2.2) then
    commonZeroHeightPair DiamondLoopSuccessState
      (diamondSampledHeight q.2.1) (diamondSampledHeight q.2.2)
  else (diamondSampledHeight q.2.1, diamondSampledHeight q.2.2)).1

/-- The actual first output at the neighbouring interior point `(1,0)`. -/
noncomputable def originalDiamondSplicedEast
    (q : Unit × (Coloring diamondModel × Coloring diamondModel)) : ℤ :=
  originalDiamondSplicedFirstHeight q (1, 0)

/-- The centre/east vector of the actual first output height. -/
noncomputable def originalDiamondSplicedCentreEast
    (q : Unit × (Coloring diamondModel × Coloring diamondModel)) : ℤ × ℤ :=
  (originalDiamondSplicedCentre q, originalDiamondSplicedEast q)

/-- The generalized first output specializes at zero to the original centre. -/
theorem originalDiamondSplicedFirstHeight_zero
    (q : Unit × (Coloring diamondModel × Coloring diamondModel)) :
    originalDiamondSplicedFirstHeight q 0 = originalDiamondSplicedCentre q := rfl

/-- On a good pair, every coordinate in the actual common enclosure is the
second donor.  This includes both sides of the successful-splice branch; no
statement is made on the failure branch. -/
theorem originalDiamondSplicedFirstHeight_of_good
    (q : Unit × (Coloring diamondModel × Coloring diamondModel))
    (hq : q ∈ originalDiamondGoodEvent) {z : ℤ × ℤ} (hz : z ∈ diamond 2) :
    originalDiamondSplicedFirstHeight q z = diamondSampledHeight q.2.2 z := by
  have hs := diamondSampledHeight_commonZeroLoop_of_good q.2.1 q.2.2 hq.1 hq.2
  rw [originalDiamondSplicedFirstHeight, if_pos hs]
  exact (commonInteriorHeightPair_eq_donor_of_mem
    (R := DiamondLoopSuccessState.unprimed) hz).1

private lemma originalVector_sampledHeight_plus_zero :
    diamondSampledHeight diamondPlus_finite 0 = 2 := by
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

private lemma originalVector_sampledHeight_minus_zero :
    diamondSampledHeight diamondMinus_finite 0 = -2 := by
  rw [diamondSampledHeight, diamondHeight_zero]
  with_unfolding_all change (diamondAnchor
    (if h : LevelReflectionCompatible diamondModel diamondRegion 0 diamondMinus_finite ∧
        diamondMinus_finite.1 diamondOrigin ≠ 0 then
      (⟨diamondMinus_finite, h⟩ : DiamondAdaptiveFiber) else diamondPlusFiber) = -2)
  by_cases h : LevelReflectionCompatible diamondModel diamondRegion 0 diamondMinus_finite ∧
      diamondMinus_finite.1 diamondOrigin ≠ 0
  · refine (congrArg diamondAnchor (dif_pos h)).trans ?_
    norm_num [diamondAnchor, diamondOrigin, diamondMinus_finite_apply,
      diamondMinusColor, alternatingColor, EvenVertex, parity_simps]
  · exact (h ⟨diamondMinus_compatible, by
      simp [diamondOrigin, diamondMinus_finite_apply, diamondMinusColor]⟩).elim

private lemma originalVector_sampledHeight_plus_east :
    diamondSampledHeight diamondPlus_finite (1, 0) = 1 := by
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

private lemma originalVector_sampledHeight_minus_east :
    diamondSampledHeight diamondMinus_finite (1, 0) = -1 := by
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

private lemma originalVector_diamondPlus_ne_diamondMinus :
    diamondPlus_finite ≠ diamondMinus_finite := by
  intro h
  have hv := congrArg (fun c : Coloring diamondModel => c.1 diamondOrigin) h
  change diamondPlusColor 0 = diamondMinusColor 0 at hv
  rw [diamondPlusColor_zero, diamondMinusColor_zero] at hv
  exact (by decide : (2 : ZMod 3) ≠ 1) hv

private lemma originalVector_east_of_good (q) (hq : q ∈ originalDiamondGoodEvent) :
    originalDiamondSplicedEast q = diamondSampledHeight q.2.2 (1, 0) := by
  rw [originalDiamondSplicedEast, originalDiamondSplicedFirstHeight_of_good q hq]
  norm_num [mem_diamond]

private lemma originalVector_east_plus_plus :
    originalDiamondSplicedEast ((), (diamondPlus_finite, diamondPlus_finite)) = 1 := by
  rw [originalVector_east_of_good _ ⟨Or.inl rfl, Or.inl rfl⟩,
    originalVector_sampledHeight_plus_east]

private lemma originalVector_east_plus_minus :
    originalDiamondSplicedEast ((), (diamondPlus_finite, diamondMinus_finite)) = -1 := by
  rw [originalVector_east_of_good _ ⟨Or.inl rfl, Or.inr rfl⟩,
    originalVector_sampledHeight_minus_east]

private lemma originalVector_east_minus_plus :
    originalDiamondSplicedEast ((), (diamondMinus_finite, diamondPlus_finite)) = 1 := by
  rw [originalVector_east_of_good _ ⟨Or.inr rfl, Or.inl rfl⟩,
    originalVector_sampledHeight_plus_east]

private lemma originalVector_east_minus_minus :
    originalDiamondSplicedEast ((), (diamondMinus_finite, diamondMinus_finite)) = -1 := by
  rw [originalVector_east_of_good _ ⟨Or.inr rfl, Or.inr rfl⟩,
    originalVector_sampledHeight_minus_east]

private lemma originalVector_centre_of_good (q) (hq : q ∈ originalDiamondGoodEvent) :
    originalDiamondSplicedCentre q = diamondSampledHeight q.2.2 0 := by
  rw [← originalDiamondSplicedFirstHeight_zero,
    originalDiamondSplicedFirstHeight_of_good q hq]
  norm_num [mem_diamond]

private lemma originalVector_centre_plus_plus :
    originalDiamondSplicedCentre ((), (diamondPlus_finite, diamondPlus_finite)) = 2 := by
  rw [originalVector_centre_of_good _ ⟨Or.inl rfl, Or.inl rfl⟩,
    originalVector_sampledHeight_plus_zero]

private lemma originalVector_centre_plus_minus :
    originalDiamondSplicedCentre ((), (diamondPlus_finite, diamondMinus_finite)) = -2 := by
  rw [originalVector_centre_of_good _ ⟨Or.inl rfl, Or.inr rfl⟩,
    originalVector_sampledHeight_minus_zero]

private lemma originalVector_centre_minus_plus :
    originalDiamondSplicedCentre ((), (diamondMinus_finite, diamondPlus_finite)) = 2 := by
  rw [originalVector_centre_of_good _ ⟨Or.inr rfl, Or.inl rfl⟩,
    originalVector_sampledHeight_plus_zero]

private lemma originalVector_centre_minus_minus :
    originalDiamondSplicedCentre ((), (diamondMinus_finite, diamondMinus_finite)) = -2 := by
  rw [originalVector_centre_of_good _ ⟨Or.inr rfl, Or.inr rfl⟩,
    originalVector_sampledHeight_minus_zero]

private lemma originalVector_centreEast_plus_plus :
    originalDiamondSplicedCentreEast ((), (diamondPlus_finite, diamondPlus_finite)) =
      (2, 1) := by
  rw [originalDiamondSplicedCentreEast, originalVector_centre_plus_plus,
    originalVector_east_plus_plus]

private lemma originalVector_centreEast_plus_minus :
    originalDiamondSplicedCentreEast ((), (diamondPlus_finite, diamondMinus_finite)) =
      (-2, -1) := by
  rw [originalDiamondSplicedCentreEast, originalVector_centre_plus_minus,
    originalVector_east_plus_minus]

private lemma originalVector_centreEast_minus_plus :
    originalDiamondSplicedCentreEast ((), (diamondMinus_finite, diamondPlus_finite)) =
      (2, 1) := by
  rw [originalDiamondSplicedCentreEast, originalVector_centre_minus_plus,
    originalVector_east_minus_plus]

private lemma originalVector_centreEast_minus_minus :
    originalDiamondSplicedCentreEast ((), (diamondMinus_finite, diamondMinus_finite)) =
      (-2, -1) := by
  rw [originalDiamondSplicedCentreEast, originalVector_centre_minus_minus,
    originalVector_east_minus_minus]

/-- Exact point mass of an arbitrary pushforward of the four-pair good law. -/
private lemma originalVector_map_apply {α : Type*}
    (F : Unit × (Coloring diamondModel × Coloring diamondModel) → α) (a : α) :
    (originalDiamondGoodPairLaw.map F) a =
      (if a = F ((), (diamondPlus_finite, diamondPlus_finite)) then 1 / 4 else 0) +
      (if a = F ((), (diamondPlus_finite, diamondMinus_finite)) then 1 / 4 else 0) +
      (if a = F ((), (diamondMinus_finite, diamondPlus_finite)) then 1 / 4 else 0) +
      (if a = F ((), (diamondMinus_finite, diamondMinus_finite)) then 1 / 4 else 0) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [PUnit.default_eq_unit]
  let S : Finset (Coloring diamondModel × Coloring diamondModel) :=
    ({diamondPlus_finite, diamondMinus_finite} ×ˢ
      {diamondPlus_finite, diamondMinus_finite})
  have hout : ∀ p ∈ (Finset.univ : Finset (Coloring diamondModel × Coloring diamondModel)),
      p ∉ S → (if a = F ((), p) then originalDiamondGoodPairLaw ((), p) else 0) = 0 := by
    rintro ⟨c, d⟩ _ hp
    have hnot : ¬(DiamondLoopGoodColoring c ∧ DiamondLoopGoodColoring d) := by
      simpa [S, DiamondLoopGoodColoring] using hp
    have hq : ((), (c, d)) ∉ originalDiamondGoodEvent := hnot
    simp [originalDiamondGoodPairLaw_apply, hq]
  rw [← Finset.sum_subset (Finset.subset_univ S) hout]
  simp only [S, Finset.sum_product]
  simp only [Finset.sum_pair originalVector_diamondPlus_ne_diamondMinus]
  simp [originalDiamondGoodPairLaw_apply, originalDiamondGoodEvent,
    DiamondLoopGoodColoring]
  ac_rfl

private lemma originalVector_inv_four_add_inv_four :
    (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rw [h4, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- The fair two-point law on the east values `1` and `-1`. -/
noncomputable def originalDiamondGoodEastLaw : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map (fun b => cond b 1 (-1))

private lemma originalVector_eastLaw_apply (z : ℤ) :
    originalDiamondGoodEastLaw z =
      (if z = 1 then 1 / 2 else 0) + (if z = -1 then 1 / 2 else 0) := by
  rw [originalDiamondGoodEastLaw, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [one_div]

/-- The conditional law of the new east component of the actual original
splice.  Its value depends only on the second good donor. -/
theorem originalDiamondGoodPairLaw_map_splicedEast :
    originalDiamondGoodPairLaw.map originalDiamondSplicedEast =
      originalDiamondGoodEastLaw := by
  classical
  apply PMF.ext
  intro z
  rw [originalVector_map_apply, originalVector_eastLaw_apply,
    originalVector_east_plus_plus, originalVector_east_plus_minus,
    originalVector_east_minus_plus, originalVector_east_minus_minus]
  by_cases hz : z = 1
  · subst z
    simpa using originalVector_inv_four_add_inv_four
  · by_cases hz' : z = -1
    · subst z
      simpa using originalVector_inv_four_add_inv_four
    · simp [hz, hz']

/-- The fair, completely coupled two-point law on `(2,1)` and `(-2,-1)`. -/
noncomputable def originalDiamondGoodCentreEastLaw : PMF (ℤ × ℤ) :=
  (PMF.uniformOfFintype Bool).map (fun b => cond b (2, 1) (-2, -1))

private lemma originalVector_centreEastLaw_apply (z : ℤ × ℤ) :
    originalDiamondGoodCentreEastLaw z =
      (if z = (2, 1) then 1 / 2 else 0) +
        (if z = (-2, -1) then 1 / 2 else 0) := by
  rw [originalDiamondGoodCentreEastLaw, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [one_div]

/-- The exact joint PMF of the actual centre and east coordinates on the
original four-pair good event.  Both coordinates are determined by the same
second donor; this is not a product law. -/
theorem originalDiamondGoodPairLaw_map_splicedCentreEast :
    originalDiamondGoodPairLaw.map originalDiamondSplicedCentreEast =
      originalDiamondGoodCentreEastLaw := by
  classical
  apply PMF.ext
  intro z
  rw [originalVector_map_apply, originalVector_centreEastLaw_apply,
    originalVector_centreEast_plus_plus, originalVector_centreEast_plus_minus,
    originalVector_centreEast_minus_plus, originalVector_centreEast_minus_minus]
  by_cases hz : z = (2, 1)
  · subst z
    simpa using originalVector_inv_four_add_inv_four
  · by_cases hz' : z = (-2, -1)
    · subst z
      simpa using originalVector_inv_four_add_inv_four
    · simp [hz, hz']

end

end SquareIce.RaySpinka
