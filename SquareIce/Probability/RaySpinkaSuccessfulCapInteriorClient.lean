import SquareIce.Probability.RaySpinkaSuccessfulCapInterior

set_option warningAsError true

/-!
# Checked client for the successful-cap joint interior realization

This is a bounded finite Ray--Spinka Section 4.2 Step-3 construction on the
actual retained-two-search fibres.  It preserves the genuine history, padded
smaller and larger finite-volume laws, and the complete exterior-pair law.
It does not assert positive success probability, a later-history transition,
a protected infinite process, convergence, O1, QIP, or a main theorem.
-/

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SuccessfulCapInteriorClient

open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinka.ActualOrderedInitialState
open SquareIce.RaySpinka.SearchExteriorPosterior
open SquareIce.RaySpinka.SignedExteriorSplice
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.CoherentProtectedProcess
open SquareIce.RaySpinka.PositiveRetainedTwoSearch
open SquareIce.RaySpinka.SuccessfulCapInterior

noncomputable section
local instance successfulCapClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The finite Step-3 package on every actual retained-two-search realization. -/
theorem successful_cap_step3_package
    {D E : Finset Lattice} {M : ℕ}
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)]
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E)
    (a root : Lattice) (ha : a ∉ E) (k : Height01 E) (n i : ℕ) :
    (retainedTwoSearchCommonInterior hED hF a root ha hM hD hE k n).map
        (fun z => z.2.1) =
      (PMF.uniformOfFintype (PaddedHeight D E)).map (fun h => toAmbient hM h.1) ∧
    (retainedTwoSearchCommonInterior hED hF a root ha hM hD hE k n).map
        (fun z => z.2.2) =
      (PMF.uniformOfFintype (Height01 D)).map (toAmbient hM) ∧
    (retainedTwoSearchCommonInterior hED hF a root ha hM hD hE k n).map Prod.fst =
      (retainedTwoSearchChargedHistory hM hED hD hE k hED hF a root ha
        (fun _ => True) (fun z => z = 0) n).map Prod.fst ∧
    (retainedTwoSearchCommonInterior hED hF a root ha hM hD hE k n).map
        (historyExteriorPair (E := E)) =
      (retainedTwoSearchChargedHistory hM hED hD hE k hED hF a root ha
        (fun _ => True) (fun z => z = 0) n).map (historyExteriorPair (E := E)) ∧
    (retainedTwoSearchCommonInterior hED hF a root ha hM hD hE k n).toOuterMeasure
      {ω | twoSearchCommonCapSuccess hED hF a root ha i ω ∧
        ∃ v : E, ω.2.1.1.1 ⟨v.1, hED v.2⟩ ≠
          ω.2.2.1.1 ⟨v.1, hED v.2⟩} = 0 := by
  have hm := retainedTwoSearchCommonInterior_marginals hED hF a root ha hM hD hE k n
  refine ⟨hm.1, hm.2, ?_, ?_, ?_⟩
  · exact retainedTwoSearchCommonInterior_map_history hED hF a root ha hM hD hE k n
  · exact retainedTwoSearchCommonInterior_map_exterior hED hF a root ha hM hD hE k n
  · exact retainedTwoSearchCommonInterior_success_disagreement_eq_zero
      hED hF a root ha hM hD hE k n i

end
end SquareIce.RaySpinka.SuccessfulCapInteriorClient
