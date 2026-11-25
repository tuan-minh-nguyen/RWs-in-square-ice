import SquareIce.Probability.RaySpinkaAdaptiveOriginalGoodCentre

/-!
# Conditional law of the original adaptive good splice

The reveal-empty original adaptive pair law is filtered on the explicit
four-pair good event. Its normalized filter has mass `1/4` at each good pair
and zero elsewhere. Consequently the actual first spliced centre has the fair
two-point law on `2` and `-2`. This is a finite PMF statement about the
original adaptive fibres, not a claim about the off-event output law or the
whole success event.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

local instance diamondOriginalGoodLawColouringNonempty : Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- The explicit good event used to condition the original adaptive pair law. -/
def originalDiamondGoodEvent : Set (Unit × (Coloring diamondModel × Coloring diamondModel)) :=
  {q | DiamondLoopGoodColoring q.2.1 ∧ DiamondLoopGoodColoring q.2.2}

private def originalLawEmptyExtensionEquiv {V : Type*} [Fintype V]
    (M : FiniteColoringModel V) (ι : Empty → V) (f : Empty → ZMod 3) :
    Extension M ι f ≃ Coloring M where
  toFun c := c.1
  invFun c := ⟨c, Subsingleton.elim _ _⟩
  left_inv c := by apply Subtype.ext; rfl
  right_inv _ := rfl

private lemma originalLawConditionalCouplingAt_empty {V : Type*} [Fintype V]
    (M : FiniteColoringModel V) (ι : Empty → V)
    (f : JointlyFeasible M M ι ι) [Nonempty (Coloring M)] :
    conditionalCouplingAt M M ι ι f =
      independentColoringCoupling
        (PMF.uniformOfFintype (Coloring M))
        (PMF.uniformOfFintype (Coloring M)) := by
  classical
  apply PMF.ext
  rintro ⟨a, b⟩
  let ea : Extension M ι f.1 := ⟨a, Subsingleton.elim _ _⟩
  let eb : Extension M ι f.1 := ⟨b, Subsingleton.elim _ _⟩
  have h := conditionalCouplingAt_extension_pair_apply M ι f ea eb
  have hc : Fintype.card (Extension M ι f.1) = Fintype.card (Coloring M) :=
    Fintype.card_congr (originalLawEmptyExtensionEquiv M ι f.1)
  rw [hc] at h
  rw [independentColoringCoupling_apply, PMF.uniformOfFintype_apply,
    PMF.uniformOfFintype_apply]
  exact h

private lemma originalDiamondPairLaw_uniform :
    originalDiamondPairLaw =
      (PMF.uniformOfFintype (Coloring diamondModel × Coloring diamondModel)).map
        (fun p => ((), p)) := by
  classical
  rw [originalDiamondPairLaw, adaptiveCommonInteriorCoupling]
  simp_rw [originalLawConditionalCouplingAt_empty]
  simp only [PMF.bind_const]
  rw [independentColoringCoupling_uniform]

private lemma originalDiamondPairLaw_apply (c d : Coloring diamondModel) :
    originalDiamondPairLaw ((), (c, d)) =
      (Fintype.card (Coloring diamondModel × Coloring diamondModel) : ℝ≥0∞)⁻¹ := by
  rw [originalDiamondPairLaw_uniform, PMF.map_apply]
  rw [tsum_eq_single (c, d)]
  · simp
  · intro p hp
    simp [Ne.symm hp]

private lemma originalDiamondGoodEvent_support :
    ∃ q ∈ originalDiamondGoodEvent, q ∈ originalDiamondPairLaw.support := by
  refine ⟨((), (diamondPlus_finite, diamondPlus_finite)), ?_, ?_⟩
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  · rw [PMF.mem_support_iff, originalDiamondPairLaw_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- The original adaptive pair law conditioned on the explicit four-pair event. -/
noncomputable def originalDiamondGoodPairLaw :
    PMF (Unit × (Coloring diamondModel × Coloring diamondModel)) :=
  originalDiamondPairLaw.filter originalDiamondGoodEvent originalDiamondGoodEvent_support

private lemma originalDiamondGoodPairLaw_apply_of_good (q)
    (hq : q ∈ originalDiamondGoodEvent) : originalDiamondGoodPairLaw q = 1 / 4 := by
  rcases q with ⟨u, c, d⟩
  cases u
  rw [originalDiamondGoodPairLaw, PMF.filter_apply, Set.indicator_of_mem hq,
    ← PMF.toOuterMeasure_apply]
  change originalDiamondPairLaw ((), (c, d)) *
    ((adaptiveCommonInteriorCoupling diamondModel
      (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())).toOuterMeasure
      {q | DiamondLoopGoodColoring q.2.1 ∧ DiamondLoopGoodColoring q.2.2})⁻¹ = _
  rw [originalDiamondPairLaw_apply, adaptiveDiamondGoodPair_outerMeasure,
    Fintype.card_prod]
  simp only [Nat.cast_mul]
  have hN : (Fintype.card (Coloring diamondModel) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Coloring diamondModel) ≠ 0)
  have hA : (Fintype.card (Coloring diamondModel) : ℝ≥0∞) *
      (Fintype.card (Coloring diamondModel) : ℝ≥0∞) ≠ 0 := mul_ne_zero hN hN
  have hA' : (Fintype.card (Coloring diamondModel) : ℝ≥0∞) *
      (Fintype.card (Coloring diamondModel) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  rw [ENNReal.inv_div (Or.inl hA') (Or.inl hA), div_eq_mul_inv, ← mul_assoc,
    ENNReal.inv_mul_cancel hA hA', one_mul, one_div]

/-- Pointwise mass of the original pair law after conditioning on the good event.
All four retained pairs have mass `1/4`; every off-event pair has mass zero. -/
theorem originalDiamondGoodPairLaw_apply (q) :
    originalDiamondGoodPairLaw q = if q ∈ originalDiamondGoodEvent then 1 / 4 else 0 := by
  by_cases hq : q ∈ originalDiamondGoodEvent
  · rw [if_pos hq, originalDiamondGoodPairLaw_apply_of_good q hq]
  · rw [if_neg hq]
    exact PMF.filter_apply_eq_zero_of_notMem originalDiamondGoodEvent_support hq

private lemma originalLawSplicedCentre_of_good (q)
    (hq : q ∈ originalDiamondGoodEvent) :
    originalDiamondSplicedCentre q = diamondSampledHeight q.2.2 0 := by
  have hs := diamondSampledHeight_commonZeroLoop_of_good q.2.1 q.2.2 hq.1 hq.2
  have hz : (0 : ℤ × ℤ) ∈ diamond 2 := by norm_num [mem_diamond]
  rw [originalDiamondSplicedCentre, if_pos hs]
  exact (commonInteriorHeightPair_eq_donor_of_mem
    (R := DiamondLoopSuccessState.unprimed) hz).1

private lemma originalLaw_sampledHeight_plus_zero :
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

private lemma originalLaw_sampledHeight_minus_zero :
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

private lemma originalLaw_diamondPlus_ne_diamondMinus :
    diamondPlus_finite ≠ diamondMinus_finite := by
  intro h
  have hv := congrArg (fun c : Coloring diamondModel => c.1 diamondOrigin) h
  change diamondPlusColor 0 = diamondMinusColor 0 at hv
  rw [diamondPlusColor_zero, diamondMinusColor_zero] at hv
  exact (by decide : (2 : ZMod 3) ≠ 1) hv

private lemma originalLaw_centre_plus_plus :
    originalDiamondSplicedCentre ((), (diamondPlus_finite, diamondPlus_finite)) = 2 := by
  rw [originalLawSplicedCentre_of_good _ ⟨Or.inl rfl, Or.inl rfl⟩,
    originalLaw_sampledHeight_plus_zero]

private lemma originalLaw_centre_plus_minus :
    originalDiamondSplicedCentre ((), (diamondPlus_finite, diamondMinus_finite)) = -2 := by
  rw [originalLawSplicedCentre_of_good _ ⟨Or.inl rfl, Or.inr rfl⟩,
    originalLaw_sampledHeight_minus_zero]

private lemma originalLaw_centre_minus_plus :
    originalDiamondSplicedCentre ((), (diamondMinus_finite, diamondPlus_finite)) = 2 := by
  rw [originalLawSplicedCentre_of_good _ ⟨Or.inr rfl, Or.inl rfl⟩,
    originalLaw_sampledHeight_plus_zero]

private lemma originalLaw_centre_minus_minus :
    originalDiamondSplicedCentre ((), (diamondMinus_finite, diamondMinus_finite)) = -2 := by
  rw [originalLawSplicedCentre_of_good _ ⟨Or.inr rfl, Or.inr rfl⟩,
    originalLaw_sampledHeight_minus_zero]

/-- The fair two-point law on the centre values `2` and `-2`. -/
noncomputable def originalDiamondGoodCentreLaw : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map (fun b => cond b 2 (-2))

private lemma originalDiamondGoodCentreLaw_apply (z : ℤ) :
    originalDiamondGoodCentreLaw z =
      (if z = 2 then 1 / 2 else 0) + (if z = -2 then 1 / 2 else 0) := by
  rw [originalDiamondGoodCentreLaw, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [one_div]

private lemma ennreal_inv_four_add_inv_four :
    (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rw [h4, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- The conditional law of the literal original adaptive splice's first centre
coordinate on the explicit four-pair good event. -/
theorem originalDiamondGoodPairLaw_map_splicedCentre :
    originalDiamondGoodPairLaw.map originalDiamondSplicedCentre =
      originalDiamondGoodCentreLaw := by
  classical
  apply PMF.ext
  intro z
  rw [PMF.map_apply, originalDiamondGoodCentreLaw_apply, tsum_fintype,
    Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [PUnit.default_eq_unit]
  let S : Finset (Coloring diamondModel × Coloring diamondModel) :=
    ({diamondPlus_finite, diamondMinus_finite} ×ˢ
      {diamondPlus_finite, diamondMinus_finite})
  have hout : ∀ p ∈ (Finset.univ : Finset (Coloring diamondModel × Coloring diamondModel)),
      p ∉ S → (if z = originalDiamondSplicedCentre ((), p) then
        originalDiamondGoodPairLaw ((), p) else 0) = 0 := by
    rintro ⟨c, d⟩ _ hp
    have hnot : ¬(DiamondLoopGoodColoring c ∧ DiamondLoopGoodColoring d) := by
      simpa [S, DiamondLoopGoodColoring] using hp
    have hq : ((), (c, d)) ∉ originalDiamondGoodEvent := hnot
    simp [originalDiamondGoodPairLaw_apply, hq]
  rw [← Finset.sum_subset (Finset.subset_univ S) hout]
  simp only [S, Finset.sum_product]
  simp only [Finset.sum_pair originalLaw_diamondPlus_ne_diamondMinus]
  simp [originalDiamondGoodPairLaw_apply, originalDiamondGoodEvent,
    DiamondLoopGoodColoring, originalLaw_centre_plus_plus,
    originalLaw_centre_plus_minus, originalLaw_centre_minus_plus,
    originalLaw_centre_minus_minus]
  by_cases hz : z = 2
  · subst z
    simpa using ennreal_inv_four_add_inv_four
  · by_cases hz' : z = -2
    · subst z
      simpa using ennreal_inv_four_add_inv_four
    · simp [hz, hz']

end

end SquareIce.RaySpinka
