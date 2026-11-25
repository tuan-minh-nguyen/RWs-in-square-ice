import SquareIce.Probability.RaySpinkaAdaptiveOriginalOutputVector

/-!
# Full output law of the original diamond splice

The earlier original-output theorem identifies only the restriction to the
common interior. Here the first output is retained as a height on the whole
integer lattice. Since every original pair is successful, it is obtained by
retaining the first sampled height outside `diamond 2` and inserting the second
sampled height inside it. The reveal-empty adaptive pair is independent, so
this identifies the full output law as the pushforward of the product of the
two actual original uniform laws. Its pointwise PMF is also computed, without
coalescing fallback duplicates before the finite sum.

This remains the prescribed finite original-diamond construction. It is not a
nested-loop, infinite-volume, separated-region mixing, or Ray--Spinka global
output theorem.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

private instance diamondOriginalFullOutputPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance diamondOriginalFullOutputColouringNonempty :
    Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- A full-lattice height formed by retaining the first input outside the
common enclosure and inserting the second input inside it. -/
noncomputable def originalDiamondStitchedHeight
    (p : Coloring diamondModel × Coloring diamondModel) : ℤ × ℤ → ℤ :=
  fun z => if z ∈ diamond 2 then diamondSampledHeight p.2 z else diamondSampledHeight p.1 z

private def originalFullOutputEmptyExtensionEquiv {V : Type*} [Fintype V]
    (M : FiniteColoringModel V) (ι : Empty → V) (f : Empty → ZMod 3) :
    Extension M ι f ≃ Coloring M where
  toFun c := c.1
  invFun c := ⟨c, Subsingleton.elim _ _⟩
  left_inv c := by apply Subtype.ext; rfl
  right_inv _ := rfl

private lemma originalFullOutputConditionalCouplingAt_empty {V : Type*} [Fintype V]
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
    Fintype.card_congr (originalFullOutputEmptyExtensionEquiv M ι f.1)
  rw [hc] at h
  rw [independentColoringCoupling_apply, PMF.uniformOfFintype_apply,
    PMF.uniformOfFintype_apply]
  exact h

/-- The original reveal-empty pair is literally two independent samples from
its original uniform colouring law. -/
private lemma originalDiamondPairLaw_eq_map_independent :
    originalDiamondPairLaw =
      (independentColoringCoupling
        (PMF.uniformOfFintype (Coloring diamondModel))
        (PMF.uniformOfFintype (Coloring diamondModel))).map (fun p => ((), p)) := by
  classical
  rw [originalDiamondPairLaw, adaptiveCommonInteriorCoupling]
  simp_rw [originalFullOutputConditionalCouplingAt_empty]
  simp only [PMF.bind_const]

/-- The full output height is the stitching formula at every lattice point,
including both the interior and its infinite exterior. -/
theorem originalDiamondSplicedFirstHeight_eq_stitched
    (q : Unit × (Coloring diamondModel × Coloring diamondModel)) :
    originalDiamondSplicedFirstHeight q = originalDiamondStitchedHeight q.2 := by
  classical
  funext z
  rw [originalDiamondSplicedFirstHeight,
    if_pos (originalDiamondSampledHeight_commonZeroLoop q.2.1 q.2.2)]
  by_cases hz : z ∈ diamond 2
  · rw [originalDiamondStitchedHeight, if_pos hz]
    exact (commonInteriorHeightPair_eq_donor_of_mem
      (R := DiamondLoopSuccessState.unprimed) hz).1
  · rw [originalDiamondStitchedHeight, if_neg hz]
    exact (commonZeroHeightPair_eq_exterior_of_not_mem hz).1

/-- The exact unconditioned law of the full output height: independently sample
two original colourings, retain the first outside `diamond 2`, and insert the
second inside it. -/
noncomputable def originalDiamondOutputHeightLaw : PMF (ℤ × ℤ → ℤ) :=
  (independentColoringCoupling
    (PMF.uniformOfFintype (Coloring diamondModel))
    (PMF.uniformOfFintype (Coloring diamondModel))).map originalDiamondStitchedHeight

/-- The literal original adaptive pair law pushes forward to the exact full
output-height law. No goodness restriction or coordinate restriction remains. -/
theorem originalDiamondPairLaw_map_splicedFirstHeight :
    originalDiamondPairLaw.map originalDiamondSplicedFirstHeight =
      originalDiamondOutputHeightLaw := by
  classical
  rw [originalDiamondPairLaw_eq_map_independent, originalDiamondOutputHeightLaw,
    PMF.map_comp]
  congr 1
  funext p
  exact originalDiamondSplicedFirstHeight_eq_stitched ((), p)

/-- The literal adaptive splice, sampled with its Boolean success flag and
carried stopping branch, has the same exact full first-height marginal. -/
theorem adaptiveDiamondOriginalSplice_map_firstHeight :
    (adaptiveCommonZeroHeightSplice diamondModel
      (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())
      (fun _ => DiamondLoopSuccessState) diamondSampledHeight diamondSampledHeight).map
      (fun q => q.2.2.1) = originalDiamondOutputHeightLaw := by
  classical
  rw [← originalDiamondPairLaw_map_splicedFirstHeight]
  rw [adaptiveCommonZeroHeightSplice, originalDiamondPairLaw, PMF.map_comp]
  congr 1

/-- Equivalent uniform-product form of the exact full output-height law. -/
theorem originalDiamondOutputHeightLaw_eq_uniform_map :
    originalDiamondOutputHeightLaw =
      (PMF.uniformOfFintype (Coloring diamondModel × Coloring diamondModel)).map
        originalDiamondStitchedHeight := by
  rw [originalDiamondOutputHeightLaw, independentColoringCoupling_uniform]

/-- Point masses of the full output law. Equal full heights supplied by
different colourings, including every regular-fallback duplicate, remain
separate summands in this exact formula. -/
theorem originalDiamondOutputHeightLaw_apply (h : ℤ × ℤ → ℤ) :
    originalDiamondOutputHeightLaw h =
      ∑ p : Coloring diamondModel × Coloring diamondModel,
        if h = originalDiamondStitchedHeight p then
          (Fintype.card (Coloring diamondModel × Coloring diamondModel) : ℝ≥0∞)⁻¹
        else 0 := by
  classical
  rw [originalDiamondOutputHeightLaw_eq_uniform_map, PMF.map_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [PMF.uniformOfFintype_apply]

end

end SquareIce.RaySpinka
