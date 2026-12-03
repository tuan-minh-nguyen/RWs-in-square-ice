import SquareIce.Probability.RaySpinkaCor43SourceGeometry

set_option warningAsError true

/-!
# Native observation-box consumer of the source-domain return estimate

The client applies the scale-protected global return estimate and feeds every
successful configuration to the actual common-zero height splice. Its event
is the existence of a native common circuit enclosing the whole observation
box and making both integer heights and proper three-colourings agree there.
No pointwise union bound or observation-cardinality factor occurs.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Cor43SourceGeometry.Client

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.Cor43GenuineProbability
open SquareIce.RaySpinka.Cor43SourceGeometry
open LoopGeometry

noncomputable section

local instance sourceClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Native whole-box successful common-zero-splice event. -/
def CommonZeroObservationAgreement (Q : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (n : ℕ)
    (h' : ℤ × ℤ → ℤ) : Set (SurvivingExtension γ a 0 h0 n) :=
  {h | ∃ new : AdaptiveLoopState v, Q ⊆ new.unprimed ∧
    CommonZeroHeightLoop new (extendedHeight γ h.1) h' ∧
    ∀ z ∈ Q,
      (commonZeroHeightPair new (extendedHeight γ h.1) h').1 z =
        (commonZeroHeightPair new (extendedHeight γ h.1) h').2 z ∧
      (((commonZeroHeightPair new (extendedHeight γ h.1) h').1 z : ℤ) : ZMod 3) =
        (((commonZeroHeightPair new (extendedHeight γ h.1) h').2 z : ℤ) : ZMod 3)}

/-- **Downstream native use of the established source constants.** The two
remaining inputs are exactly the global protected loop-count/final-scale mass
and Step-2 absolute domination. The conclusion is one whole-box event, not a
sum of per-vertex estimates. -/
theorem probability_sourceDomain_commonZeroObservationAgreement_uniform_lower
    (G : DomainData v K a s) (C r : ℕ)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    (hgate : observationConstant G * r ≤ 2 ^ s)
    (hgeom : StoppedHistoryGeometry G.current a0 ha 0 h0 (returnDepth G C))
    [Fintype (SurvivingExtension G.current a0 0 h0 (returnDepth G C))]
    [Nonempty (SurvivingExtension G.current a0 0 h0 (returnDepth G C))]
    (hprotected : 1 / 2 ≤ Coupling.probability
      (survivingUniformLaw G.current a0 0 h0 (returnDepth G C))
      {h | BoundedGoodDyadicScaleCor43History v (observationConstant G) r
        (loopCountBound G C)
        (stageHistory (testBox G) G.current a0 0 h0 (returnDepth G C) h.1)})
    (h' : ℤ × ℤ → ℤ)
    (hdom : ∀ h : SurvivingExtension G.current a0 0 h0 (returnDepth G C),
      ∀ z ∈ G.current.enclosed, |h' z| ≤ |extendedHeight G.current h.1 z|) :
    1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
      Coupling.probability (survivingUniformLaw G.current a0 0 h0 (returnDepth G C))
        (CommonZeroObservationAgreement (observationBox v r) G.current a0 h0
          (returnDepth G C) h') := by
  have hbase := probability_sourceDomain_observationBox_firstInsideEnclosing_uniform_lower
    G C r a0 ha h0 hgate hgeom hprotected
  apply hbase.trans
  apply Coupling.probability_mono
  intro h hh
  exact exists_commonZeroHeightPair_observation_of_exactZeroFirstInsideEnclosing
    (observationBox v r) (testBox G) G.current a0 h0 (returnDepth G C)
    h hh.2 h' (hdom h)

/-- Deterministic projection for a downstream proper-colouring consumer: the
successful native event already includes agreement at every observation
vertex and does not need a target-point theorem. -/
theorem eq_of_mem_commonZeroObservationAgreement
    (Q : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (n : ℕ)
    (h' : ℤ × ℤ → ℤ) {h : SurvivingExtension γ a 0 h0 n}
    (hh : h ∈ CommonZeroObservationAgreement Q γ a h0 n h') {z : ℤ × ℤ}
    (hz : z ∈ Q) :
    ∃ new : AdaptiveLoopState v, Q ⊆ new.unprimed ∧
      CommonZeroHeightLoop new (extendedHeight γ h.1) h' ∧
      (commonZeroHeightPair new (extendedHeight γ h.1) h').1 z =
        (commonZeroHeightPair new (extendedHeight γ h.1) h').2 z ∧
      (((commonZeroHeightPair new (extendedHeight γ h.1) h').1 z : ℤ) : ZMod 3) =
        (((commonZeroHeightPair new (extendedHeight γ h.1) h').2 z : ℤ) : ZMod 3) := by
  obtain ⟨new, hQ, hcommon, hagree⟩ := hh
  exact ⟨new, hQ, hcommon, (hagree z hz).1, (hagree z hz).2⟩

end
end SquareIce.RaySpinka.Cor43SourceGeometry.Client
