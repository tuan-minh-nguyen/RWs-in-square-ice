import SquareIce.Probability.RaySpinkaAdaptiveOriginalGoodFullVector

/-!
# Unconditioned output vector of the original diamond splice

Every colouring is assigned a height through a `DiamondAdaptiveFiber`, including
the explicit regular fallback.  Heights on every such fibre vanish on the fixed
diamond circuit.  Consequently the literal `CommonZeroHeightLoop` premise holds
for *every* pair of original colourings, not only for the named four-pair event.
The splice failure branch is therefore unreachable in this concrete model.

The full first interior output vector is always the restriction of the second
donor.  Its unconditioned law is the pushforward of the original uniform second
marginal.  The pointwise formula keeps all equal donor vectors as separate finite
PMF contributions.  This is only the prescribed finite original-diamond model;
it is not a separated-region, nested-loop or infinite-volume Ray--Spinka law.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

local instance diamondOriginalOutputColouringNonempty : Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- The actual sampled-height common-zero splice succeeds for every ordered
pair of original diamond colourings.  Incompatible samples are handled by the
already-defined regular fibre fallback before this theorem is applied. -/
theorem originalDiamondSampledHeight_commonZeroLoop (c d : Coloring diamondModel) :
    CommonZeroHeightLoop DiamondLoopSuccessState
      (diamondSampledHeight c) (diamondSampledHeight d) := by
  exact diamondAdaptiveFiberCommonZeroLoop _ _

/-- On the full common enclosure, the first output of every original pair is
its second donor.  No four-pair goodness hypothesis is required. -/
theorem originalDiamondSplicedFirstHeight_eq_donor
    (q : Unit × (Coloring diamondModel × Coloring diamondModel))
    {z : ℤ × ℤ} (hz : z ∈ diamond 2) :
    originalDiamondSplicedFirstHeight q z = diamondSampledHeight q.2.2 z := by
  rw [originalDiamondSplicedFirstHeight,
    if_pos (originalDiamondSampledHeight_commonZeroLoop q.2.1 q.2.2)]
  exact (commonInteriorHeightPair_eq_donor_of_mem
    (R := DiamondLoopSuccessState.unprimed) hz).1

/-- The second-donor height restricted to the actual finite interior carrier. -/
noncomputable def originalDiamondDonorVector (d : Coloring diamondModel) :
    OriginalDiamondInterior → ℤ :=
  fun z => diamondSampledHeight d z.1

/-- The full first interior output vector is the second donor for every pair,
including every pair outside the named four-pair good event. -/
theorem originalDiamondSplicedFirstVector_eq_donor
    (q : Unit × (Coloring diamondModel × Coloring diamondModel)) :
    originalDiamondSplicedFirstVector q = originalDiamondDonorVector q.2.2 := by
  funext z
  exact originalDiamondSplicedFirstHeight_eq_donor q z.2

/-- Explicit complement-case form of the universal second-donor identity. -/
theorem originalDiamondSplicedFirstVector_eq_donor_of_not_good
    (q : Unit × (Coloring diamondModel × Coloring diamondModel))
    (_hq : q ∉ originalDiamondGoodEvent) :
    originalDiamondSplicedFirstVector q = originalDiamondDonorVector q.2.2 :=
  originalDiamondSplicedFirstVector_eq_donor q

/-- The exact probability of applying the original common-zero splice is one.
This strengthens the earlier four-pair lower bound and shows that the Boolean
failure flag is never produced in this concrete sampled-height model. -/
theorem adaptiveDiamondLoopSuccess_outerMeasure :
    (adaptiveCommonZeroHeightSplice diamondModel
      (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())
      (fun _ => DiamondLoopSuccessState) diamondSampledHeight diamondSampledHeight).toOuterMeasure
      {q | q.1 = true} = 1 := by
  rw [adaptiveCommonZeroHeightSplice_success_outerMeasure,
    PMF.toOuterMeasure_apply_eq_one_iff]
  intro q _hq
  exact originalDiamondSampledHeight_commonZeroLoop q.2.1 q.2.2

/-- The named plus donor agrees with the already-defined explicit plus vector. -/
theorem originalDiamondDonorVector_plus :
    originalDiamondDonorVector diamondPlus_finite = originalDiamondGoodPlusVector := rfl

/-- The named minus donor agrees with the already-defined explicit minus vector. -/
theorem originalDiamondDonorVector_minus :
    originalDiamondDonorVector diamondMinus_finite = originalDiamondGoodMinusVector := rfl

/-- The exact unconditioned full-vector output law: sample an original colouring
uniformly and use its assigned second-donor interior vector. -/
noncomputable def originalDiamondOutputVectorLaw : PMF (OriginalDiamondInterior → ℤ) :=
  (PMF.uniformOfFintype (Coloring diamondModel)).map originalDiamondDonorVector

/-- The second original input marginal is the exact uniform colouring law. -/
theorem originalDiamondPairLaw_map_second :
    originalDiamondPairLaw.map (fun q => q.2.2) =
      PMF.uniformOfFintype (Coloring diamondModel) := by
  unfold originalDiamondPairLaw
  apply adaptiveCommonInteriorCoupling_snd
  intro c d _hcd
  rfl

/-- The literal unconditioned original-pair law pushes forward to the exact
second-donor full-vector law.  No independence between interior coordinates is
asserted: every coordinate comes from the same donor function. -/
theorem originalDiamondPairLaw_map_splicedFirstVector :
    originalDiamondPairLaw.map originalDiamondSplicedFirstVector =
      originalDiamondOutputVectorLaw := by
  change originalDiamondPairLaw.map originalDiamondSplicedFirstVector =
    (PMF.uniformOfFintype (Coloring diamondModel)).map originalDiamondDonorVector
  rw [← originalDiamondPairLaw_map_second, PMF.map_comp]
  congr 1
  funext q
  exact originalDiamondSplicedFirstVector_eq_donor q

/-- Pointwise PMF formula for the full-vector law.  Equal donor restrictions
are intentionally not identified until their equal summands are added. -/
theorem originalDiamondOutputVectorLaw_apply (v : OriginalDiamondInterior → ℤ) :
    originalDiamondOutputVectorLaw v =
      ∑ d : Coloring diamondModel,
        if v = originalDiamondDonorVector d then
          (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [originalDiamondOutputVectorLaw, PMF.map_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro d _hd
  rw [PMF.uniformOfFintype_apply]
  by_cases h : v = originalDiamondDonorVector d <;> simp [h]

/-- Direct pointwise form of the unconditioned original full-vector output PMF. -/
theorem originalDiamondPairLaw_map_splicedFirstVector_apply
    (v : OriginalDiamondInterior → ℤ) :
    (originalDiamondPairLaw.map originalDiamondSplicedFirstVector) v =
      ∑ d : Coloring diamondModel,
        if v = originalDiamondDonorVector d then
          (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ else 0 := by
  rw [originalDiamondPairLaw_map_splicedFirstVector,
    originalDiamondOutputVectorLaw_apply]

end

end SquareIce.RaySpinka
