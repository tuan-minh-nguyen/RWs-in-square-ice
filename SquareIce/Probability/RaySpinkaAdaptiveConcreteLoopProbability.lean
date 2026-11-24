import SquareIce.Probability.RaySpinkaAdaptiveLoopSuccessProbability
import SquareIce.Probability.RaySpinkaAdaptiveConcrete

/-!
# An explicit positive-probability successful diamond-loop event

The radius-two concrete diamond supplies two explicit finite configurations and
an actual eight-vertex separating circuit.  Every finite colouring is assigned
a genuine full-plane unit-step height through the existing compatible-fibre
lift; the compatible plus fibre is the explicit fallback.  The selected
plus/minus pairs therefore satisfy the literal `CommonZeroHeightLoop` predicate
on the common radius-two enclosure.

With an empty adaptive observation, the adaptive common-interior law is proved
to be exactly the independent uniform product.  Consequently the named
four-pair event has exact mass `4/N²`, strictly between zero and one, where `N`
is the native finite configuration cardinality.  Its mass is a lower bound for
the actual flagged splice success probability.  This does not identify the
whole success event or the first post-splice marginal, and supplies no
scale-uniform, infinite-volume, almost-sure, nested-coupling, or power-law claim.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

private def explicitDiamondCertificate (h : ℤ × ℤ → ℤ)
    (hzero : ∀ z ∈ diamondCircuit, h z = 0) : CertifiedLevelLoop h 0 6 where
  circuit := diamondCircuit
  enclosed := diamond 2
  exterior := diamondParentGeometry.exterior
  target_mem := diamondParentGeometry.target_mem
  circuit_subset := diamondParentGeometry.circuit_subset
  exterior_not_mem := diamondParentGeometry.exterior_not_mem
  exterior_not_circuit := diamondParentGeometry.exterior_not_circuit
  separates := diamondParentGeometry.separates
  level z hz := by rw [hzero z hz]; norm_num
  circuit_ne := diamondParentGeometry.circuit_ne

/-- The fixed successful state on the actual radius-two diamond enclosure. -/
def DiamondLoopSuccessState : AdaptiveLoopState 0 where
  unprimed := diamond 2
  prime := some (diamond 2)
  prime_subset := by
    intro D hD
    simp only [Option.some.injEq] at hD
    subst D
    exact Finset.Subset.rfl
  succeeded := true

private lemma commonZeroLoop_of_zero_on_diamondCircuit (h h' : ℤ × ℤ → ℤ)
    (hh : ∀ z ∈ diamondCircuit, h z = 0)
    (hh' : ∀ z ∈ diamondCircuit, h' z = 0) :
    CommonZeroHeightLoop DiamondLoopSuccessState h h' := by
  let γ := explicitDiamondCertificate h hh
  let C : Finset (CertifiedLevelLoop h 0 6) := {γ}
  have hC : C.Nonempty := Finset.singleton_nonempty γ
  have houter : outermostEnclosedLoop C hC = γ := by
    have hm := outermostEnclosedLoop_mem C hC
    simpa [C] using hm
  refine ⟨C, hC, ?_⟩
  dsimp only
  rw [houter]
  refine ⟨(outermostLoop?_eq_some C hC).trans (congrArg some houter), ?_, rfl, rfl, ?_⟩
  · rfl
  · intro z hz
    change z ∈ diamondCircuit at hz
    exact ⟨hh z hz, hh' z hz⟩

/-- The two named finite configurations constituting the explicit event. -/
def DiamondLoopGoodColoring (c : Coloring diamondModel) : Prop :=
  c = diamondPlus_finite ∨ c = diamondMinus_finite

private lemma diamondPlus_ne_minus : diamondPlus_finite ≠ diamondMinus_finite := by
  intro h
  have hv := congrArg (fun c : Coloring diamondModel => c.1 diamondOrigin) h
  change diamondPlusColor 0 = diamondMinusColor 0 at hv
  rw [diamondPlusColor_zero, diamondMinusColor_zero] at hv
  exact (by decide : (2 : ZMod 3) ≠ 1) hv

private def diamondMinusFiber : DiamondAdaptiveFiber :=
  ⟨diamondMinus_finite, diamondMinus_compatible, by
    simp [diamondOrigin, diamondMinus_finite_apply, diamondMinusColor]⟩

private noncomputable def diamondFiberOfColoring (c : Coloring diamondModel) :
    DiamondAdaptiveFiber :=
  if h : LevelReflectionCompatible diamondModel diamondRegion 0 c ∧
      c.1 diamondOrigin ≠ 0 then ⟨c, h⟩ else diamondPlusFiber

/-- A genuine full-plane unit-step height assigned to every finite colouring.
Compatible samples retain their own colouring; the fallback is the explicit
compatible plus fibre, not an invalid constant-height sentinel. -/
noncomputable def diamondSampledHeight (c : Coloring diamondModel) : ℤ × ℤ → ℤ :=
  diamondHeight (diamondFiberOfColoring c)

/-- Every assigned sampled height is an actual unit-step height. -/
theorem diamondSampledHeight_isHeight (c : Coloring diamondModel) :
    IsHeight (diamondSampledHeight c) :=
  diamondHeight_isHeight (diamondFiberOfColoring c)

private lemma diamondSampledHeight_circuit (c : Coloring diamondModel)
    {z : ℤ × ℤ} (hz : z ∈ diamondCircuit) : diamondSampledHeight c z = 0 :=
  diamondHeight_circuit (diamondFiberOfColoring c) hz

/-- Every named good pair of genuinely assigned heights has the literal
common-zero loop on the actual eight-vertex diamond circuit. -/
theorem diamondSampledHeight_commonZeroLoop_of_good (c d : Coloring diamondModel)
    (_hc : DiamondLoopGoodColoring c) (_hd : DiamondLoopGoodColoring d) :
    CommonZeroHeightLoop DiamondLoopSuccessState
      (diamondSampledHeight c) (diamondSampledHeight d) := by
  exact commonZeroLoop_of_zero_on_diamondCircuit _ _
    (fun _ hz => diamondSampledHeight_circuit c hz)
    (fun _ hz => diamondSampledHeight_circuit d hz)

private def emptyExtensionEquiv {V : Type*} [Fintype V]
    (M : FiniteColoringModel V) (ι : Empty → V) (f : Empty → ZMod 3) :
    Extension M ι f ≃ Coloring M where
  toFun c := c.1
  invFun c := ⟨c, Subsingleton.elim _ _⟩
  left_inv c := by apply Subtype.ext; rfl
  right_inv _ := rfl

private lemma conditionalCouplingAt_empty {V : Type*} [Fintype V]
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
    Fintype.card_congr (emptyExtensionEquiv M ι f.1)
  rw [hc] at h
  rw [independentColoringCoupling_apply, PMF.uniformOfFintype_apply,
    PMF.uniformOfFintype_apply]
  exact h

private lemma adaptiveCommonInteriorCoupling_empty {V : Type*} [Fintype V]
    (M : FiniteColoringModel V) [Nonempty (Coloring M)] (ι : Empty → V) :
    adaptiveCommonInteriorCoupling M (fun _ : Unit => ι) (fun _ => ()) =
      (independentColoringCoupling
        (PMF.uniformOfFintype (Coloring M))
        (PMF.uniformOfFintype (Coloring M))).map (fun p => ((), p)) := by
  classical
  rw [adaptiveCommonInteriorCoupling]
  simp_rw [conditionalCouplingAt_empty]
  simp only [PMF.bind_const]

local instance diamondColoringNonempty : Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

private noncomputable def diamondAlternating : Coloring diamondModel :=
  alternatingSquareLatticeColoring (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

private lemma diamondPlus_ne_alternating : diamondPlus_finite ≠ diamondAlternating := by
  intro h
  have hv := congrArg (fun c : Coloring diamondModel => c.1 diamondOrigin) h
  change diamondPlusColor 0 = alternatingColor 0 1 0 at hv
  rw [diamondPlusColor_zero] at hv
  have ha : alternatingColor 0 1 (0 : ℤ × ℤ) = 0 := by
    norm_num [alternatingColor, EvenVertex, parity_simps]
  rw [ha] at hv
  exact (by decide : (2 : ZMod 3) ≠ 0) hv

private lemma diamondMinus_ne_alternating : diamondMinus_finite ≠ diamondAlternating := by
  intro h
  have hv := congrArg (fun c : Coloring diamondModel => c.1 diamondOrigin) h
  change diamondMinusColor 0 = alternatingColor 0 1 0 at hv
  rw [diamondMinusColor_zero] at hv
  have ha : alternatingColor 0 1 (0 : ℤ × ℤ) = 0 := by
    norm_num [alternatingColor, EvenVertex, parity_simps]
  rw [ha] at hv
  exact (by decide : (1 : ZMod 3) ≠ 0) hv

private noncomputable def threeDiamondColorings : Fin 3 → Coloring diamondModel :=
  ![diamondPlus_finite, diamondMinus_finite, diamondAlternating]

private lemma threeDiamondColorings_injective : Function.Injective threeDiamondColorings := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [threeDiamondColorings, diamondPlus_ne_minus,
      diamondPlus_ne_alternating, diamondMinus_ne_alternating,
      Ne.symm diamondPlus_ne_minus, Ne.symm diamondPlus_ne_alternating,
      Ne.symm diamondMinus_ne_alternating]

/-- The native finite diamond model has at least the three named colourings. -/
theorem three_le_diamondColoring_card :
    3 ≤ Fintype.card (Coloring diamondModel) := by
  exact Fintype.card_le_of_injective threeDiamondColorings threeDiamondColorings_injective

/-- Exact probability of the named four-pair event under the actual adaptive
common-interior law with its empty observation.  Here `N` is the native finite
configuration count; no large configuration enumeration is performed. -/
theorem adaptiveDiamondGoodPair_outerMeasure :
    (adaptiveCommonInteriorCoupling diamondModel
      (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())).toOuterMeasure
      {q | DiamondLoopGoodColoring q.2.1 ∧ DiamondLoopGoodColoring q.2.2} =
    (4 : ℝ≥0∞) / ((Fintype.card (Coloring diamondModel) : ℝ≥0∞) *
      (Fintype.card (Coloring diamondModel) : ℝ≥0∞)) := by
  classical
  rw [adaptiveCommonInteriorCoupling_empty, PMF.toOuterMeasure_map_apply]
  change (independentColoringCoupling
    (PMF.uniformOfFintype (Coloring diamondModel))
    (PMF.uniformOfFintype (Coloring diamondModel))).toOuterMeasure
      {p | DiamondLoopGoodColoring p.1 ∧ DiamondLoopGoodColoring p.2} = _
  rw [independentColoringCoupling_uniform]
  let S : Finset (Coloring diamondModel × Coloring diamondModel) :=
    ({diamondPlus_finite, diamondMinus_finite} ×ˢ
      {diamondPlus_finite, diamondMinus_finite})
  have hmem : ∀ p, p ∈ S ↔ p ∈ {p : Coloring diamondModel × Coloring diamondModel |
      DiamondLoopGoodColoring p.1 ∧ DiamondLoopGoodColoring p.2} := by
    rintro ⟨a, b⟩
    simp [S, DiamondLoopGoodColoring]
  let _ : Fintype ↥{p : Coloring diamondModel × Coloring diamondModel |
      DiamondLoopGoodColoring p.1 ∧ DiamondLoopGoodColoring p.2} := Fintype.ofFinset S hmem
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  have hcard : Fintype.card ↥{p : Coloring diamondModel × Coloring diamondModel |
      DiamondLoopGoodColoring p.1 ∧ DiamondLoopGoodColoring p.2} = 4 := by
    calc
      _ = S.card := Fintype.card_ofFinset S hmem
      _ = 4 := by simp [S, diamondPlus_ne_minus]
  rw [hcard, Fintype.card_prod]
  simp only [Nat.cast_ofNat, Nat.cast_mul]

/-- The same exact four-pair mass is a lower bound for the actual flagged
common-zero splice. -/
theorem adaptiveDiamondLoopSuccess_lowerBound :
    (4 : ℝ≥0∞) / ((Fintype.card (Coloring diamondModel) : ℝ≥0∞) *
      (Fintype.card (Coloring diamondModel) : ℝ≥0∞)) ≤
    (adaptiveCommonZeroHeightSplice diamondModel
      (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())
      (fun _ => DiamondLoopSuccessState) diamondSampledHeight diamondSampledHeight).toOuterMeasure
      {q | q.1 = true} := by
  rw [adaptiveCommonZeroHeightSplice_success_outerMeasure]
  calc
    _ = (adaptiveCommonInteriorCoupling diamondModel
        (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())).toOuterMeasure
        {q | DiamondLoopGoodColoring q.2.1 ∧ DiamondLoopGoodColoring q.2.2} :=
      adaptiveDiamondGoodPair_outerMeasure.symm
    _ ≤ (adaptiveCommonInteriorCoupling diamondModel
        (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())).toOuterMeasure
        {q | CommonZeroHeightLoop DiamondLoopSuccessState
          (diamondSampledHeight q.2.1) (diamondSampledHeight q.2.2)} := by
      apply (adaptiveCommonInteriorCoupling diamondModel
        (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())).toOuterMeasure.mono
      intro q hq
      exact diamondSampledHeight_commonZeroLoop_of_good q.2.1 q.2.2 hq.1 hq.2

/-- The explicit four-pair event has strictly positive probability. -/
theorem adaptiveDiamondGoodPair_pos :
    0 < (adaptiveCommonInteriorCoupling diamondModel
      (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())).toOuterMeasure
      {q | DiamondLoopGoodColoring q.2.1 ∧ DiamondLoopGoodColoring q.2.2} := by
  rw [adaptiveDiamondGoodPair_outerMeasure]
  exact ENNReal.div_pos (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))


/-- The explicit event is proper as well as nonempty: its exact probability is
strictly below one. -/
theorem adaptiveDiamondGoodPair_lt_one :
    (adaptiveCommonInteriorCoupling diamondModel
      (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())).toOuterMeasure
      {q | DiamondLoopGoodColoring q.2.1 ∧ DiamondLoopGoodColoring q.2.2} < 1 := by
  rw [adaptiveDiamondGoodPair_outerMeasure]
  rw [ENNReal.div_lt_iff (Or.inr (by norm_num : (4 : ℝ≥0∞) ≠ 0))
    (Or.inr (by norm_num : (4 : ℝ≥0∞) ≠ ∞))]
  have hc := three_le_diamondColoring_card
  have hnat : 4 < Fintype.card (Coloring diamondModel) *
      Fintype.card (Coloring diamondModel) := by nlinarith
  simpa only [one_mul, Nat.cast_ofNat, Nat.cast_mul] using
    (show (4 : ℝ≥0∞) < (Fintype.card (Coloring diamondModel) : ℝ≥0∞) *
      (Fintype.card (Coloring diamondModel) : ℝ≥0∞) by exact_mod_cast hnat)


/-- The constructed certificates also make the actual flagged splice succeed
with strictly positive probability. -/
theorem adaptiveDiamondLoopSuccess_pos :
    0 < (adaptiveCommonZeroHeightSplice diamondModel
      (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())
      (fun _ => DiamondLoopSuccessState) diamondSampledHeight diamondSampledHeight).toOuterMeasure
      {q | q.1 = true} := by
  have hp : 0 < (4 : ℝ≥0∞) /
      ((Fintype.card (Coloring diamondModel) : ℝ≥0∞) *
        (Fintype.card (Coloring diamondModel) : ℝ≥0∞)) := by
    rw [← adaptiveDiamondGoodPair_outerMeasure]
    exact adaptiveDiamondGoodPair_pos
  exact hp.trans_le adaptiveDiamondLoopSuccess_lowerBound

end

end SquareIce.RaySpinka
