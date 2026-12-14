import SquareIce.TorusLimit.CommonLimit.PlanarComponents.CommonLawNativeRealization

/-!
# Translation/isometry-invariant AE extraction on the common limit

A countably indexed family of measure-preserving maps can be applied before
choosing the exceptional set of an almost-everywhere statement.  We use this
with all lattice translations and all words in the native reflection and
transposition generators of a `BalancedPlaneLimit`.

The geometric event below is exactly the finite-component, global-path and
masked-band-gradient package already constructed on the common intended law.
The new theorem gives one full-measure event on which that package holds at
*every* point of the translation/generated-isometry orbit.  The same proof
field `hfinite` is used by every dyadic band.  No new finiteness, sign, radius,
or positivity hypothesis is introduced.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitInvariantAEPackage

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open UnsignedCovariance SquareIce.TorusLimit SquareIce.EnvironmentCompact
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open CommonLawNativeRealization

noncomputable section

/-- A countable family of measure-preserving maps has one common exceptional
set.  Measurability of the predicate is not needed for an AE intersection. -/
theorem ae_all_comp_of_countable_measurePreserving
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω}
    (T : ι → Ω → Ω) (hT : ∀ i, MeasurePreserving (T i) μ μ)
    {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω) :
    ∀ᵐ ω ∂μ, ∀ i, P (T i ω) := by
  apply ae_all_iff.mpr
  intro i
  exact (hT i).quasiMeasurePreserving.ae hP

/-- The literal common-limit AE geometry package.  In particular, all finite
marked cylinders, all finite face paths, and every dyadic band use the same
simultaneous finite-component event. -/
def NativeFiniteGeometryEvent
    (E : E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (ω : Environment) : Prop :=
  (∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
    Bornology.IsBounded
      (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p)) ∧
  (∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
  (∀ s : Finset OddFaceIndex, GoodSeeds s ω) ∧
  (∀ {u v : Lattice} (p : ComponentFacePath u v),
    ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
      globalNormalizedPathSum ω p) ∧
  (∀ (n : ℕ) {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u),
    globalNormalizedBandGradient (AEActualBandData.dyadicBand E.model hfinite n)
        u v ω =
      if (AEActualBandData.dyadicBand E.model hfinite n).IsActiveAt
        ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω then
        ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) else 0)

/-- Intersect one AE statement through every lattice translation and every
finite word in the two native lattice-isometry generators. -/
theorem ae_all_translate_generatedIsometry
    (E : E1.BalancedPlaneLimit) {P : Environment → Prop}
    (hP : ∀ᵐ ω ∂E.model.π, P ω) :
    ∀ᵐ ω ∂E.model.π, ∀ (z : Lattice) (w : List E1.BalancedPlaneLimit.IsometryGenerator),
      P (E1.BalancedPlaneLimit.generatedIsometry w (translate z ω)) := by
  let encode : E1.BalancedPlaneLimit.IsometryGenerator → Bool
    | .reflect => false
    | .transpose => true
  let : Countable E1.BalancedPlaneLimit.IsometryGenerator := by
    apply Function.Injective.countable (β := Bool) (f := encode)
    intro a b hab
    cases a <;> cases b <;> simp_all [encode]
  let T : (Lattice × List E1.BalancedPlaneLimit.IsometryGenerator) →
      Environment → Environment := fun q =>
    E1.BalancedPlaneLimit.generatedIsometry q.2 ∘ translate q.1
  have hT (q : Lattice × List E1.BalancedPlaneLimit.IsometryGenerator) :
      MeasurePreserving (T q) E.model.π E.model.π :=
    E.measurePreserving_translate_generatedIsometry q.1 q.2
  filter_upwards [ae_all_comp_of_countable_measurePreserving T hT hP] with ω hω
  intro z w
  exact hω (z, w)

/-- On the common intended full-plane law, one probability-one event supports
the exact native finite-component geometry package after every lattice
translation and every generated reflection/transposition.  This conclusion
uses the existing native realization theorem; its `H`, `U`, `A`, and `hK`
inputs are unchanged. -/
theorem commonLimit_nativeFiniteGeometryEvent_on_orbit
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    ∃ hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω,
      ∀ᵐ ω ∂E.model.π,
        NativeFiniteGeometryEvent E hfinite ω ∧
        ∀ (z : Lattice) (w : List E1.BalancedPlaneLimit.IsometryGenerator),
          NativeFiniteGeometryEvent E hfinite
            (E1.BalancedPlaneLimit.generatedIsometry w (translate z ω)) := by
  dsimp only
  obtain ⟨_hraw, _hbal, _hzero, _hflip, _hE3, hfinite, hAE,
    _hcov, _hcross, _hsign⟩ :=
    commonLimit_nativeRealization_of_actualJordanCutArmTails H U A hK
  refine ⟨hfinite, ?_⟩
  filter_upwards [hAE, ae_all_translate_generatedIsometry _ hAE] with ω hω horbit
  exact ⟨hω, horbit⟩

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitInvariantAEPackage
