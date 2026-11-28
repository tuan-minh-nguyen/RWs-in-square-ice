import SquareIce.TorusLimit.ConditionalFiber
import SquareIce.TorusLimit.ConditionedEquivariance
import SquareIce.TorusLimit.CommonLimit.RawColoringRecovery
import SquareIce.TorusLimit.CommonTorusLimitReversible
import SquareIce.TorusLimit.Entropy.TorusEntropy
import SquareIce.TorusLimit.Entropy.LocalFibers

/-!
# Conditional torus fibres and the common limit

The finite-box laws below are maps of the actual uniform source laws on the
balanced and both-zero-winding subtypes, with one independent uniform colour.
-/

open scoped BigOperators ENNReal ProbabilityTheory Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimitConstruction

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.ConditionalFiber
open SquareIce.TorusLimit.ConditionedEquivariance
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles
open SquareIce.TorusLimit.CommonTorusLimitReversible

noncomputable section

-- Keep the actual sector instances ahead of the generic subtype instances.
attribute [local instance 10000]
  balancedFintype balancedMeasurableSpace balancedMeasurableSingletonClass
  balancedPositiveEvenNonempty zeroWindingFintype zeroWindingMeasurableSpace
  zeroWindingMeasurableSingletonClass zeroWindingPositiveEvenNonempty

/-- The shifted finite-box observation on an arbitrary finite source subtype. -/
def sectorShiftedBoxMap (N n : ℕ) [NeZero N]
    (p : IceEnvironment N → Prop) (x : Subtype p × ZMod 3) : BoxColoring n :=
  shiftedBoxColoring n (periodicLift x.1.1, x.2)

/-- Box restriction of a shifted proper colouring is the reviewed shifted-box
observation, including its independent colour coordinate. -/
lemma sectorShiftedBoxMap_eq_boxRestriction (N n : ℕ) [NeZero N]
    (p : IceEnvironment N → Prop) (x : Subtype p × ZMod 3) :
    sectorShiftedBoxMap N n p x =
      boxRestriction n (shiftedIceColoring (periodicLift x.1.1, x.2)) := rfl

/-- A finite source subtype has at most the raw fixed-colour fibre cardinality
for every separately fixed colour shift. -/
lemma card_sectorShiftedBoxMap_fiber_le (N n : ℕ) [NeZero N]
    (hN : N = n + 1) (p : IceEnvironment N → Prop) [Fintype (Subtype p)]
    (c : BoxColoring n) (t : ZMod 3) :
    (Fintype.card {a : Subtype p // sectorShiftedBoxMap N n p (a, t) = c} : ℝ) ≤
      (2 : ℝ) ^ (2 * (n + 1)) := by
  classical
  subst N
  let F : {a : Subtype p // sectorShiftedBoxMap (n + 1) n p (a, t) = c} →
      ShiftedBoxFiber n c := fun a => ⟨⟨a.1.1, t⟩, a.2⟩
  have hF : Function.Injective F := by
    intro a a' h
    apply Subtype.ext
    apply Subtype.ext
    simpa only [F] using congrArg (fun z : ShiftedBoxFiber n c => z.1.1) h
  have hcard := Fintype.card_le_of_injective F hF
  have hraw := (hcard.trans (card_shiftedBoxFiber_le n c))
  exact_mod_cast hraw

/-- The finite-box marginal of any independently shifted pushforward of a
finite uniform source is itself a map of the uniform source-colour product. -/
lemma boxLaw_shifted_eq_map_uniform_of_source
    {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (π : ProbabilityMeasure Environment) (l : α → Environment) (hl : Measurable l)
    (hπ : (π : Measure Environment) =
      Measure.map l (PMF.uniformOfFintype α).toMeasure) (n : ℕ) :
    (boxLaw (shiftedColoringLaw π) n : Measure (BoxColoring n)) =
      Measure.map (fun x : α × ZMod 3 =>
        boxRestriction n (shiftedIceColoring (l x.1, x.2)))
        ((PMF.uniformOfFintype α).toMeasure.prod
          (PMF.uniformOfFintype (ZMod 3)).toMeasure) := by
  change Measure.map (boxRestriction n)
    (Measure.map shiftedIceColoring
      ((π : Measure Environment).prod uniformShiftMeasure)) = _
  rw [Measure.map_map (measurable_boxRestriction n) measurable_shiftedIceColoring]
  exact map_prod_uniform_of_eq_map (π : Measure Environment) l hl hπ
    (boxRestriction n ∘ shiftedIceColoring)
    ((measurable_boxRestriction n).comp measurable_shiftedIceColoring)

/-- Exact shifted-box law of the actual balanced positive-even torus source. -/
lemma boxLaw_shifted_balancedProbability (k : ℕ) :
    (boxLaw (shiftedColoringLaw (balancedProbability k)) (2 * k + 1) :
      Measure (BoxColoring (2 * k + 1))) =
    Measure.map (fun x : BalancedEnvironment (2 * (k + 1)) × ZMod 3 =>
      sectorShiftedBoxMap (2 * (k + 1)) (2 * k + 1) Balanced x)
      ((balancedMeasure (2 * (k + 1))).prod uniformShiftMeasure) := by
  change _ = Measure.map (fun x : BalancedEnvironment (2 * (k + 1)) × ZMod 3 =>
    boxRestriction (2 * k + 1) (shiftedIceColoring (periodicLift x.1.1, x.2))) _
  have hπ : (balancedProbability k : Measure Environment) =
      Measure.map (fun ω : BalancedEnvironment (2 * (k + 1)) => periodicLift ω.1)
        (PMF.uniformOfFintype _).toMeasure := rfl
  simpa only [balancedMeasure,
    uniformShiftMeasure] using
    (@boxLaw_shifted_eq_map_uniform_of_source
      (BalancedEnvironment (2 * (k + 1))) (balancedFintype _)
      (balancedPositiveEvenNonempty k) (balancedMeasurableSpace _)
      (balancedMeasurableSingletonClass _) (balancedProbability k)
      (fun ω : BalancedEnvironment (2 * (k + 1)) => periodicLift ω.1)
      (measurable_balancedLift (2 * (k + 1))) hπ (2 * k + 1))

/-- Exact shifted-box law of the actual both-zero-winding positive-even source. -/
lemma boxLaw_shifted_zeroWindingProbability (k : ℕ) :
    (boxLaw (shiftedColoringLaw (zeroWindingProbability k)) (2 * k + 1) :
      Measure (BoxColoring (2 * k + 1))) =
    Measure.map (fun x : ZeroWindingEnvironment (2 * (k + 1)) × ZMod 3 =>
      sectorShiftedBoxMap (2 * (k + 1)) (2 * k + 1) ZeroWinding x)
      ((zeroWindingMeasure (2 * (k + 1))).prod uniformShiftMeasure) := by
  change _ = Measure.map (fun x : ZeroWindingEnvironment (2 * (k + 1)) × ZMod 3 =>
    boxRestriction (2 * k + 1) (shiftedIceColoring (periodicLift x.1.1, x.2))) _
  have hπ : (zeroWindingProbability k : Measure Environment) =
      Measure.map (fun ω : ZeroWindingEnvironment (2 * (k + 1)) => periodicLift ω.1)
        (PMF.uniformOfFintype _).toMeasure := rfl
  simpa only [zeroWindingMeasure,
    uniformShiftMeasure] using
    (@boxLaw_shifted_eq_map_uniform_of_source
      (ZeroWindingEnvironment (2 * (k + 1))) (zeroWindingFintype _)
      (zeroWindingPositiveEvenNonempty k) (zeroWindingMeasurableSpace _)
      (zeroWindingMeasurableSingletonClass _) (zeroWindingProbability k)
      (fun ω : ZeroWindingEnvironment (2 * (k + 1)) => periodicLift ω.1)
      (measurable_zeroWindingLift (2 * (k + 1))) hπ (2 * k + 1))

/-- Every separate atom of the balanced shifted-box law has the reviewed
fixed-colour fibre mass bound. -/
lemma measureMass_boxLaw_shifted_balancedProbability_le (k : ℕ) (c : BoxColoring (2 * k + 1)) :
    measureMass (boxLaw (shiftedColoringLaw (balancedProbability k)) (2 * k + 1)) c ≤
      (2 : ℝ) ^ (2 * (2 * k + 1 + 1)) /
        Fintype.card (BalancedEnvironment (2 * (k + 1))) := by
  classical
  apply measureMass_le_of_uniform_prod_map (α := BalancedEnvironment (2 * (k + 1))) _
    (sectorShiftedBoxMap (2 * (k + 1)) (2 * k + 1) Balanced) Measurable.of_discrete
    (boxLaw_shifted_balancedProbability k)
  intro b t
  exact card_sectorShiftedBoxMap_fiber_le (2 * (k + 1)) (2 * k + 1) (by omega) Balanced b t

/-- Every separate atom of the both-zero shifted-box law has the same bound. -/
lemma measureMass_boxLaw_shifted_zeroWindingProbability_le (k : ℕ)
    (c : BoxColoring (2 * k + 1)) :
    measureMass (boxLaw (shiftedColoringLaw (zeroWindingProbability k)) (2 * k + 1)) c ≤
      (2 : ℝ) ^ (2 * (2 * k + 1 + 1)) /
        Fintype.card (ZeroWindingEnvironment (2 * (k + 1))) := by
  classical
  apply measureMass_le_of_uniform_prod_map (α := ZeroWindingEnvironment (2 * (k + 1))) _
    (sectorShiftedBoxMap (2 * (k + 1)) (2 * k + 1) ZeroWinding) Measurable.of_discrete
    (boxLaw_shifted_zeroWindingProbability k)
  intro b t
  exact card_sectorShiftedBoxMap_fiber_le (2 * (k + 1)) (2 * k + 1) (by omega) ZeroWinding b t

/-- Log-cardinality minus the local boundary cost lower-bounds balanced
finite-box Shannon entropy. -/
lemma log_card_sub_boundary_le_balancedBoxEntropy (k : ℕ) :
    Real.log (Fintype.card (BalancedEnvironment (2 * (k + 1)))) -
        2 * ((2 * k + 1 + 1 : ℕ) : ℝ) * Real.log 2 ≤
      probabilityEntropy
        (boxLaw (shiftedColoringLaw (balancedProbability k)) (2 * k + 1)) := by
  classical
  apply log_card_sub_two_mul_log_two_le_probabilityEntropy_of_uniform_prod_map (α := BalancedEnvironment (2 * (k + 1))) _
    (sectorShiftedBoxMap (2 * (k + 1)) (2 * k + 1) Balanced) Measurable.of_discrete
    (boxLaw_shifted_balancedProbability k)
  intro b t
  exact card_sectorShiftedBoxMap_fiber_le (2 * (k + 1)) (2 * k + 1) (by omega) Balanced b t

/-- Log-cardinality minus the local boundary cost lower-bounds both-zero
finite-box Shannon entropy. -/
lemma log_card_sub_boundary_le_zeroWindingBoxEntropy (k : ℕ) :
    Real.log (Fintype.card (ZeroWindingEnvironment (2 * (k + 1)))) -
        2 * ((2 * k + 1 + 1 : ℕ) : ℝ) * Real.log 2 ≤
      probabilityEntropy
        (boxLaw (shiftedColoringLaw (zeroWindingProbability k)) (2 * k + 1)) := by
  classical
  apply log_card_sub_two_mul_log_two_le_probabilityEntropy_of_uniform_prod_map (α := ZeroWindingEnvironment (2 * (k + 1))) _
    (sectorShiftedBoxMap (2 * (k + 1)) (2 * k + 1) ZeroWinding) Measurable.of_discrete
    (boxLaw_shifted_zeroWindingProbability k)
  intro b t
  exact card_sectorShiftedBoxMap_fiber_le (2 * (k + 1)) (2 * k + 1) (by omega) ZeroWinding b t

end
end SquareIce.TorusLimit.CommonLimitConstruction
