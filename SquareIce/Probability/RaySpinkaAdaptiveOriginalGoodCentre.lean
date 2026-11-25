import SquareIce.Probability.RaySpinkaAdaptiveConcretePostSpliceCoordinate

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

local instance diamondOriginalGoodColouringNonempty : Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- The actual reveal-empty adaptive pair law on the original finite colourings. -/
noncomputable def originalDiamondPairLaw :
    PMF (Unit × (Coloring diamondModel × Coloring diamondModel)) :=
  adaptiveCommonInteriorCoupling diamondModel
    (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())

/-- The first output height at the centre, before the final `PMF.map` in the
literal original adaptive splice. -/
noncomputable def originalDiamondSplicedCentre
    (q : Unit × (Coloring diamondModel × Coloring diamondModel)) : ℤ :=
  (if CommonZeroHeightLoop DiamondLoopSuccessState
      (diamondSampledHeight q.2.1) (diamondSampledHeight q.2.2) then
    commonZeroHeightPair DiamondLoopSuccessState
      (diamondSampledHeight q.2.1) (diamondSampledHeight q.2.2)
  else (diamondSampledHeight q.2.1, diamondSampledHeight q.2.2)).1 0

private lemma sampledHeight_plus_zero : diamondSampledHeight diamondPlus_finite 0 = 2 := by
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

private lemma sampledHeight_minus_zero : diamondSampledHeight diamondMinus_finite 0 = -2 := by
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

private def originalEmptyExtensionEquiv {V : Type*} [Fintype V]
    (M : FiniteColoringModel V) (ι : Empty → V) (f : Empty → ZMod 3) :
    Extension M ι f ≃ Coloring M where
  toFun c := c.1
  invFun c := ⟨c, Subsingleton.elim _ _⟩
  left_inv c := by apply Subtype.ext; rfl
  right_inv _ := rfl

private lemma originalConditionalCouplingAt_empty {V : Type*} [Fintype V]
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
    Fintype.card_congr (originalEmptyExtensionEquiv M ι f.1)
  rw [hc] at h
  rw [independentColoringCoupling_apply, PMF.uniformOfFintype_apply,
    PMF.uniformOfFintype_apply]
  exact h

private lemma originalDiamondPairLaw_empty :
    originalDiamondPairLaw =
      (independentColoringCoupling
        (PMF.uniformOfFintype (Coloring diamondModel))
        (PMF.uniformOfFintype (Coloring diamondModel))).map (fun p => ((), p)) := by
  classical
  rw [originalDiamondPairLaw, adaptiveCommonInteriorCoupling]
  simp_rw [originalConditionalCouplingAt_empty]
  simp only [PMF.bind_const]

private lemma originalDiamondPairLaw_snd :
    originalDiamondPairLaw.map Prod.snd =
      PMF.uniformOfFintype (Coloring diamondModel × Coloring diamondModel) := by
  rw [originalDiamondPairLaw_empty, PMF.map_comp]
  rw [show (Prod.snd ∘ fun p : Coloring diamondModel × Coloring diamondModel => ((), p)) =
      id from rfl, PMF.map_id]
  exact independentColoringCoupling_uniform diamondModel diamondModel

private lemma originalDiamondSplicedCentre_of_good
    (q : Unit × (Coloring diamondModel × Coloring diamondModel))
    (hq : DiamondLoopGoodColoring q.2.1 ∧ DiamondLoopGoodColoring q.2.2) :
    originalDiamondSplicedCentre q = diamondSampledHeight q.2.2 0 := by
  have hs := diamondSampledHeight_commonZeroLoop_of_good q.2.1 q.2.2 hq.1 hq.2
  have hz : (0 : ℤ × ℤ) ∈ diamond 2 := by norm_num [mem_diamond]
  rw [originalDiamondSplicedCentre, if_pos hs]
  exact (commonInteriorHeightPair_eq_donor_of_mem
    (R := DiamondLoopSuccessState.unprimed) hz).1

private lemma diamondPlus_ne_diamondMinus :
    diamondPlus_finite ≠ diamondMinus_finite := by
  intro h
  have hv := congrArg (fun c : Coloring diamondModel => c.1 diamondOrigin) h
  change diamondPlusColor 0 = diamondMinusColor 0 at hv
  rw [diamondPlusColor_zero, diamondMinusColor_zero] at hv
  exact (by decide : (2 : ZMod 3) ≠ 1) hv

private lemma sum_originalGood (G : Coloring diamondModel → ℝ) :
    (∑ c : Coloring diamondModel,
      (if DiamondLoopGoodColoring c then G c else 0)) =
        G diamondPlus_finite + G diamondMinus_finite := by
  classical
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun c : Coloring diamondModel =>
      DiamondLoopGoodColoring c) = {diamondPlus_finite, diamondMinus_finite} := by
    apply Finset.ext
    intro c
    rw [Finset.mem_filter]
    simp [DiamondLoopGoodColoring]
  rw [hset]
  simp [diamondPlus_ne_diamondMinus]

private lemma originalGood_integrand (F : ℤ → ℝ)
    (c d : Coloring diamondModel) :
    (if DiamondLoopGoodColoring c ∧ DiamondLoopGoodColoring d then
      F (originalDiamondSplicedCentre ((), (c, d))) else 0) =
    (if DiamondLoopGoodColoring c then (1 : ℝ) else 0) *
      (if DiamondLoopGoodColoring d then F (diamondSampledHeight d 0) else 0) := by
  by_cases hc : DiamondLoopGoodColoring c <;> by_cases hd : DiamondLoopGoodColoring d
  · rw [if_pos ⟨hc, hd⟩, if_pos hc, if_pos hd, one_mul]
    exact congrArg F (originalDiamondSplicedCentre_of_good ((), (c, d)) ⟨hc, hd⟩)
  · simp [hc, hd]
  · simp [hc, hd]
  · simp [hc, hd]

/-- Exact good-event mass times the conditional centre expectation for the
original adaptive splice.  The coefficient `4/N²` is the four-pair mass from
Wave72.  On that event the literal splice inserts the second original donor
into the first, giving the fair two-point centre law `2` and `-2`. -/
theorem originalDiamondGoodSplicedCentre_expect (F : ℤ → ℝ) :
    Coupling.expect originalDiamondPairLaw (fun q =>
      if DiamondLoopGoodColoring q.2.1 ∧ DiamondLoopGoodColoring q.2.2 then
        F (originalDiamondSplicedCentre q) else 0) =
      (4 / ((Fintype.card (Coloring diamondModel) : ℝ) *
        (Fintype.card (Coloring diamondModel) : ℝ))) * ((F 2 + F (-2)) / 2) := by
  let G : Coloring diamondModel × Coloring diamondModel → ℝ := fun p =>
    if DiamondLoopGoodColoring p.1 ∧ DiamondLoopGoodColoring p.2 then
      F (originalDiamondSplicedCentre ((), p)) else 0
  rw [show (fun q => if DiamondLoopGoodColoring q.2.1 ∧
      DiamondLoopGoodColoring q.2.2 then F (originalDiamondSplicedCentre q) else 0) =
      (fun q => G q.2) by rfl]
  rw [Coupling.expect_comp_of_map originalDiamondPairLaw
    (PMF.uniformOfFintype (Coloring diamondModel × Coloring diamondModel))
    Prod.snd originalDiamondPairLaw_snd G, expect_uniformOfFintype]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod]
  simp only [Nat.cast_mul]
  rw [Fintype.sum_prod_type]
  simp only [G]
  simp_rw [originalGood_integrand]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_originalGood, sum_originalGood]
  rw [sampledHeight_plus_zero, sampledHeight_minus_zero]
  norm_num only [if_pos, one_mul, Nat.cast_ofNat, Finset.sum_const_zero,
    add_zero, mul_add, mul_one]
  ring

/-- The normalized conditional-good formula for the original adaptive splice.
This is a finite original-colouring computation, not the independent adaptive
fibre pair law and not an assertion off the named four-pair event. -/
theorem originalDiamondGoodSplicedCentre_conditionalExpect (F : ℤ → ℝ) :
    (((Fintype.card (Coloring diamondModel) : ℝ) *
      (Fintype.card (Coloring diamondModel) : ℝ)) / 4) *
      Coupling.expect originalDiamondPairLaw (fun q =>
        if DiamondLoopGoodColoring q.2.1 ∧ DiamondLoopGoodColoring q.2.2 then
          F (originalDiamondSplicedCentre q) else 0) = (F 2 + F (-2)) / 2 := by
  rw [originalDiamondGoodSplicedCentre_expect]
  have hN : (Fintype.card (Coloring diamondModel) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Coloring diamondModel) ≠ 0)
  field_simp

end

end SquareIce.RaySpinka
