import SquareIce.Probability.SourceStrictTerminalBridge
import SquareIce.Probability.RaySpinkaTwoStepDeepHistoryClient
import SquareIce.Probability.RaySpinkaTwoStepScale

set_option warningAsError true
set_option autoImplicit false

/-!
# Concrete strict second-observation domain data

The published radius-six/four/two reference tower supplies an actual retained
one-observation history and an actual next observation.  This client constructs
bounded-loss domain data on its radius-four retained terminal and radius-two
next current.  In this bounded example `newPrime = current`; the important
second inclusion `current ⊂ oldPrime` is genuinely strict and is witnessed by
the actual observation, not postulated.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.SourceStrictTerminalBridge.Client

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.ProcessInputs
open SquareIce.RaySpinka.ProtectedIteration.LaterKernel
open SquareIce.RaySpinka.Cor43SourceGeometry
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.AdaptiveDeepHistory
open SquareIce.RaySpinka.RawReferenceCertificates.Client
open SquareIce.RaySpinka.TwoStepDeepHistory.Client
open SquareIce.RaySpinka.ProtectedIteration.SourceStrictTerminalBridge
open SquareIce.RaySpinka.ProtectedIteration.SourceTerminalBridge
open LoopGeometry

noncomputable section

/-- Bounded loss on the actual radius-four retained terminal and the radius-two
normalized second child.  At `a=s=1`, the prescale box is the radius-one box. -/
theorem sixSecondStrictLoss :
    BoundedLossGeometry 0 1 1
      (sixReferenceHistory sixConeRevealed).terminalCurrent.γ.enclosed
      sixSecondObservation.advance.γ.enclosed
      sixSecondObservation.advance.γ.enclosed := by
  refine ⟨?_, Finset.Subset.refl _, sixSecondObservation.child_subset, ?_⟩
  · change vertexBox 0 (2 ^ (1 - 1)) ⊆ diamond 2
    intro z hz
    rw [mem_diamond_iff_radius]
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hz
    norm_num at hz
    omega
  · change ¬ vertexBox 0 (2 ^ (1 + 1)) ⊆ diamond 4
    exact not_vertexBox_subset_diamond_four_of_two_le (n := 1 + 1) (by omega)

/-- The retained radius-four domain has the required exact dyadic exponent. -/
theorem sixSecondStrict_oldExponent :
    enclosedDyadicExponent
      (sixReferenceHistory sixConeRevealed).terminalCurrent.γ.enclosed 0 = 1 := by
  change enclosedDyadicExponent (diamond 4) 0 = 1
  exact enclosedDyadicExponent_diamond_four

/-- Actual strict domain data for the retained one-observation history and its
published second observation. -/
noncomputable def sixSecondStrictDomainData : DomainData 0 0 1 1 :=
  strictTerminalDomainData (sixReferenceHistory sixConeRevealed) sixSecondObservation
    sixSecondObservation.advance.γ sixSecondStrictLoss sixSecondStrict_oldExponent
    (by omega) (by omega) (by omega)

/-- The concrete source domains are literally `diamond 2 ⊆ diamond 2 ⊂ diamond 4`.
No radii or strict-separation premise is added for this closed instance. -/
theorem sixSecondStrictDomainData_sourceDomains :
    sixSecondStrictDomainData.newPrime.enclosed = diamond 2 ∧
      sixSecondStrictDomainData.current.enclosed = diamond 2 ∧
      sixSecondStrictDomainData.oldPrime.enclosed = diamond 4 ∧
      sixSecondStrictDomainData.newPrime.enclosed ⊆
        sixSecondStrictDomainData.current.enclosed ∧
      sixSecondStrictDomainData.current.enclosed ⊂
        sixSecondStrictDomainData.oldPrime.enclosed := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · exact sixSecondStrictLoss.2.1
  · exact observation_advance_enclosed_ssubset sixSecondObservation

/-- The actual stopped-source domains therefore give a strict later-domain
bridge in the closed second-observation example, for every retained success
predicate and observation constants. -/
theorem sixSecondStrict_laterDomainBridge
    (oldSuccess : ℕ → (sixReferenceHistory sixConeRevealed).fibre → Prop) (C₀ r : ℕ) :
    laterDomainBridge sixSecondStrictDomainData
      (stoppedSourcePrime (sixReferenceHistory sixConeRevealed)) oldSuccess C₀ r
      (sixReferenceHistory sixConeRevealed).length := by
  exact stoppedSource_strictTerminal_laterDomainBridge (K := 0) (a := 1) (s := 1)
    (sixReferenceHistory sixConeRevealed) sixSecondObservation
    sixSecondObservation.advance.γ sixSecondStrictLoss sixSecondStrict_oldExponent
    (by omega) (by omega) (by omega) oldSuccess C₀ r

end
end SquareIce.RaySpinka.ProtectedIteration.SourceStrictTerminalBridge.Client
