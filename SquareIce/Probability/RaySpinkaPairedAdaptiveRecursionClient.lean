import SquareIce.Probability.RaySpinkaPairedAdaptiveRecursion
import SquareIce.Probability.RaySpinkaSourceSimpleNextLawClient

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Literal radius-six/radius-four client of paired adaptive recursion

The base histories are exactly the stopped next states produced by the actual
source selector in `sixStoppedNextStateLaw`.  Their zero-normalized child is the
radius-four domain.  The ordered kernel is applied on the equivalent literal
planar signed-height carrier.  Recursion is then continued by the stopped paired
source selector at arbitrary fuel, with the retained high exterior sampled
separately from the whole low output.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.PairedAdaptiveRecursion.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.AdaptiveAbsoluteOrdered
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw.Client
open SquareIce.RaySpinka.PairedAdaptiveRecursion

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Nearest-neighbour vertex connectivity in the finite alternating source
model is exactly preconnectedness of the induced general-height graph. -/
theorem preconnected_of_vertexConnected {D : Set (ℤ × ℤ)}
    (h : VertexConnected D) : (latticeGraph.induce D).Preconnected := by
  intro u v
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  rw [SimpleGraph.reachable_iff_reflTransGen]
  induction h.2 u hu v hv with
  | refl => exact .refl
  | tail hrel huv ih => exact (ih huv.2.1).tail huv.1

/-- The actual radius-four child is connected, as required by the parity
bridge from interior extensions to planar signed heights. -/
theorem closedFour_preconnected :
    (latticeGraph.induce (closedFourGeometry.enclosed : Set (ℤ × ℤ))).Preconnected := by
  exact preconnected_of_vertexConnected (diamond_vertexConnected 4)

/-- Finite radius-four zero-boundary interior carrier, using exactly the
original stopped-next-state client's transported witness so that its literal
uniform-law theorem applies without changing normalization data. -/
local instance fourZeroInteriorFintype :
    Fintype (InteriorExtension closedFourGeometry closedFourAnchor 0) := by
  classical
  exact Fintype.ofEquiv SixChildInterior (interiorNormalizeEquiv closedFourGeometry
    closedFourAnchor (childLevel closedSixGeometry closedFourGeometry zero_even
      (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight) closedFour_child_initial))

/-- Nonempty radius-four zero-boundary interior carrier, with the same literal
transport as the source-next client. -/
local instance fourZeroInteriorNonempty :
    Nonempty (InteriorExtension closedFourGeometry closedFourAnchor 0) := by
  classical
  exact Nonempty.map (interiorNormalizeEquiv closedFourGeometry closedFourAnchor
    (childLevel closedSixGeometry closedFourGeometry zero_even
      (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight) closedFour_child_initial))
    inferInstance

/-- Admissibility of the actual planar zero-boundary data, transported from
the genuine radius-four interior rather than assumed. -/
local instance fourZeroCircuitAdmissible :
    Admissible (zeroCircuitBoundaryData closedFourGeometry) :=
  zeroCircuitAdmissible closedFourGeometry closedFourAnchor closedFourAnchor_circuit
    closedFourAnchor_even closedFour_preconnected

/-- The concrete planar signed-height carrier used below. -/
abbrev FourZeroSigned := SignedHom (zeroCircuitBoundaryData closedFourGeometry)

/-- Exact signed transport of the literal stopped-next-state interior marginal. -/
theorem sixStoppedNextStateLaw_map_zeroSignedInterior :
    sixStoppedNextStateLaw.map (fun s => interiorZeroSignedEquiv closedFourGeometry
        closedFourAnchor closedFourAnchor_circuit closedFourAnchor_even
        closedFour_preconnected s.interior) =
      PMF.uniformOfFintype FourZeroSigned := by
  calc
    _ = (sixStoppedNextStateLaw.map ShiftedCurrentWithInterior.interior).map
        (interiorZeroSignedEquiv closedFourGeometry closedFourAnchor
          closedFourAnchor_circuit closedFourAnchor_even closedFour_preconnected) := by
      rw [PMF.map_comp]
      rfl
    _ = (interiorUniformLaw closedFourGeometry closedFourAnchor 0).map
        (interiorZeroSignedEquiv closedFourGeometry closedFourAnchor
          closedFourAnchor_circuit closedFourAnchor_even closedFour_preconnected) := by
      rw [sixStoppedNextStateLaw_interior_eq_uniform]
    _ = _ := interiorUniformLaw_map_zeroSignedEquiv closedFourGeometry
      closedFourAnchor closedFourAnchor_circuit closedFourAnchor_even closedFour_preconnected

/-- The canonical current built from an actual stopped next state has exactly
that state's full ambient height. -/
theorem currentOfInterior_stoppedNextState_currentHeight
    (s : ShiftedCurrentWithInterior closedFourGeometry closedFourAnchor) :
    (currentOfInterior closedFourGeometry closedFourAnchor s.current.currentHeight
      s.interior).currentHeight = s.current.currentHeight := by
  funext z
  by_cases hz : z ∈ closedFourGeometry.enclosed
  · rw [currentOfInterior_apply_of_mem closedFourGeometry closedFourAnchor
      s.current.currentHeight s.interior hz]
    exact (s.values ⟨z, hz⟩).symm
  · exact currentOfInterior_apply_of_not_mem closedFourGeometry closedFourAnchor
      s.current.currentHeight s.interior hz

/-- Its root encloses exactly the selected current domain; no unsupported
circuit-representative equality is asserted. -/
theorem currentOfInterior_stoppedNextState_enclosed
    (s : ShiftedCurrentWithInterior closedFourGeometry closedFourAnchor) :
    (currentOfInterior closedFourGeometry closedFourAnchor s.current.currentHeight
      s.interior).root.certificate.enclosed = s.current.root.certificate.enclosed :=
  s.domain.symm

/-- On the actual stopped fibre, every point outside the original radius-six
domain has normalized height `-2`. -/
theorem sixStoppedNextState_retained_outerExterior (h : SixRevealedFiber)
    {z : ℤ × ℤ} (hz : z ∉ closedSixGeometry.enclosed) :
    (stoppedNextStateOnRevealedFiber closedSixGeometry closedFourGeometry
      outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
      sixConeInitialHeight closedFour_child_initial closedFourAnchor
      closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
      outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h).current.currentHeight z = -2 := by
  change (shiftedCurrentOfSelection
    (initialSourceCurrent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
      outerSix_initialBoundaryCircuit h.1)
    (selectedOnRevealedFiber closedSixGeometry closedFourGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
      closedFour_child_initial closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h)).currentHeight z = -2
  rw [shiftedCurrentOfSelection_apply]
  have hlevel : (selectedChild
      (initialSourceCurrent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit h.1)
      (selectedOnRevealedFiber closedSixGeometry closedFourGeometry outerSixAnchor
        outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
        closedFour_child_initial closedFour_revealedFiberStable
        closedFour_simpleDiagonalLoop h)).height = 2 := by
    rw [selectedChild_height]
    rw [(selectedOnRevealedFiber_spec closedSixGeometry closedFourGeometry
      outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
      sixConeInitialHeight closedFour_child_initial closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h).2.2, closedFour_childLevel_reference]
  rw [hlevel]
  have hzero : (initialSourceCurrent closedSixGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit h.1).currentHeight z = 0 := by
    simp [initialSourceCurrent, extendedHeight, extendInterior, hz]
  rw [hzero]
  norm_num

/-- The exact deterministic exterior retained by every actual stopped next
state. -/
noncomputable def sixRetainedExteriorReference :
    {z : ℤ × ℤ // z ∉ closedFourGeometry.enclosed} → ℤ :=
  fun z => if hz : z.1 ∈ closedSixGeometry.enclosed then
    sixConeInitialHeight.1 ⟨z.1, hz⟩ - 2 else -2

/-- The actual stopped next-state exterior is the reference exterior at every
point of the radius-four complement. -/
theorem sixStoppedNextState_retainedExterior_eq_reference (h : SixRevealedFiber) :
    retainedExterior closedFourGeometry closedFourAnchor
      (stoppedNextStateOnRevealedFiber closedSixGeometry closedFourGeometry
        outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
        sixConeInitialHeight closedFour_child_initial closedFourAnchor
        closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
        outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
        closedFour_simpleDiagonalLoop h) = sixRetainedExteriorReference := by
  funext z
  rcases z with ⟨z, hzδ⟩
  by_cases hzγ : z ∈ closedSixGeometry.enclosed
  · change (stoppedNextStateOnRevealedFiber closedSixGeometry closedFourGeometry
      outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
      sixConeInitialHeight closedFour_child_initial closedFourAnchor
      closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
      outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h).current.currentHeight z = _
    rw [sixRetainedExteriorReference, dif_pos hzγ]
    rw [stoppedNextState_retained_exterior closedSixGeometry closedFourGeometry
      outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
      sixConeInitialHeight closedFour_child_initial closedFourAnchor
      closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
      outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h hzγ hzδ, closedFour_childLevel_reference]
    rfl
  · change (stoppedNextStateOnRevealedFiber closedSixGeometry closedFourGeometry
      outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
      sixConeInitialHeight closedFour_child_initial closedFourAnchor
      closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
      outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h).current.currentHeight z = _
    rw [sixRetainedExteriorReference, dif_neg hzγ]
    exact sixStoppedNextState_retained_outerExterior h hzγ

/-- Ambient extension of the deterministic retained exterior.  Its values
inside the current domain are irrelevant and are set to zero. -/
noncomputable def sixAmbientExteriorReference : ℤ × ℤ → ℤ :=
  fun z => if hz : z ∉ closedFourGeometry.enclosed then
    sixRetainedExteriorReference ⟨z, hz⟩ else 0

@[simp] lemma sixAmbientExteriorReference_of_not_mem {z : ℤ × ℤ}
    (hz : z ∉ closedFourGeometry.enclosed) :
    sixAmbientExteriorReference z = sixRetainedExteriorReference ⟨z, hz⟩ := by
  simp [sixAmbientExteriorReference, hz]

/-- Consequently the high retained-exterior marginal is exactly the point mass
on the deterministic source reference exterior. -/
theorem sixStoppedNextStateLaw_retainedExterior_eq_pure :
    sixStoppedNextStateLaw.map
      (retainedExterior closedFourGeometry closedFourAnchor) =
      PMF.pure sixRetainedExteriorReference := by
  calc
    _ = sixStoppedNextStateLaw.map (fun _ => sixRetainedExteriorReference) := by
      apply PMF.map_congr_support
      intro s hs
      unfold sixStoppedNextStateLaw stoppedNextStateLaw at hs
      rw [PMF.mem_support_map_iff] at hs
      obtain ⟨h, hh, heq⟩ := hs
      cases heq
      exact sixStoppedNextState_retainedExterior_eq_reference h
    _ = _ := PMF.map_const sixStoppedNextStateLaw sixRetainedExteriorReference

/-- Ambient-height form of the deterministic-exterior identification for an
actual stopped next-state sample. -/
theorem currentOfInterior_ambientReference_stoppedNextState_currentHeight
    (h : SixRevealedFiber) :
    let s := stoppedNextStateOnRevealedFiber closedSixGeometry closedFourGeometry
      outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
      sixConeInitialHeight closedFour_child_initial closedFourAnchor
      closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
      outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h
    (currentOfInterior closedFourGeometry closedFourAnchor sixAmbientExteriorReference
      s.interior).currentHeight = s.current.currentHeight := by
  dsimp only
  funext z
  by_cases hz : z ∈ closedFourGeometry.enclosed
  · rw [currentOfInterior_apply_of_mem closedFourGeometry closedFourAnchor
      sixAmbientExteriorReference _ hz]
    exact ((stoppedNextStateOnRevealedFiber closedSixGeometry closedFourGeometry
      outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
      sixConeInitialHeight closedFour_child_initial closedFourAnchor
      closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
      outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h).values ⟨z, hz⟩).symm
  · rw [currentOfInterior_apply_of_not_mem closedFourGeometry closedFourAnchor
      sixAmbientExteriorReference _ hz, sixAmbientExteriorReference_of_not_mem hz]
    have hr := congrFun (sixStoppedNextState_retainedExterior_eq_reference h) ⟨z, hz⟩
    exact hr.symm

/-- The same height identification after transporting through the signed
carrier, proved valuewise without relying on reduction of the inverse
equivalence under dependent source instances. -/
theorem currentOfInterior_zeroSigned_stoppedNextState_currentHeight
    (h : SixRevealedFiber) :
    let s := stoppedNextStateOnRevealedFiber closedSixGeometry closedFourGeometry
      outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
      sixConeInitialHeight closedFour_child_initial closedFourAnchor
      closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
      outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h
    (currentOfInterior closedFourGeometry closedFourAnchor sixAmbientExteriorReference
      (zeroSignedToInterior closedFourGeometry closedFourAnchor
        closedFourAnchor_circuit
        (interiorZeroSignedEquiv closedFourGeometry closedFourAnchor
          closedFourAnchor_circuit closedFourAnchor_even closedFour_preconnected
          s.interior))).currentHeight = s.current.currentHeight := by
  dsimp only
  funext z
  by_cases hz : z ∈ closedFourGeometry.enclosed
  · rw [currentOfInterior_apply_of_mem closedFourGeometry closedFourAnchor
      sixAmbientExteriorReference _ hz, interiorZeroSignedEquiv_symm_apply_values,
      interiorZeroSignedEquiv_apply_values]
    exact ((stoppedNextStateOnRevealedFiber closedSixGeometry closedFourGeometry
      outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
      sixConeInitialHeight closedFour_child_initial closedFourAnchor
      closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
      outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h).values ⟨z, hz⟩).symm
  · rw [currentOfInterior_apply_of_not_mem closedFourGeometry closedFourAnchor
      sixAmbientExteriorReference _ hz, sixAmbientExteriorReference_of_not_mem hz]
    have hr := congrFun (sixStoppedNextState_retainedExterior_eq_reference h) ⟨z, hz⟩
    exact hr.symm

/-- Actual full current-height marginal at depth zero of the ordered high
source current with the deterministic retained exterior. -/
noncomputable def sixOrderedHighCurrentHeightLawAtZero : PMF (ℤ × ℤ → ℤ) :=
  (zeroOrderedSignedPMF closedFourGeometry).map fun p =>
    (orderedCurrentPairOfSignedPair closedFourGeometry closedFourAnchor
      closedFourAnchor_circuit sixAmbientExteriorReference sixAmbientExteriorReference
      p).high.currentHeight

/-- The actual stopped next state's full current-height law is exactly the
ordered high current-height law, not merely its interior marginal. -/
theorem sixStoppedNextStateLaw_map_currentHeight_eq_orderedHigh :
    sixStoppedNextStateLaw.map (fun s => s.current.currentHeight) =
      sixOrderedHighCurrentHeightLawAtZero := by
  calc
    _ = sixStoppedNextStateLaw.map (fun s =>
        (currentOfInterior closedFourGeometry closedFourAnchor sixAmbientExteriorReference
          (zeroSignedToInterior closedFourGeometry closedFourAnchor
            closedFourAnchor_circuit
            (interiorZeroSignedEquiv closedFourGeometry closedFourAnchor
              closedFourAnchor_circuit closedFourAnchor_even closedFour_preconnected
              s.interior))).currentHeight) := by
      apply PMF.map_congr_support
      intro s hs
      unfold sixStoppedNextStateLaw stoppedNextStateLaw at hs
      rw [PMF.mem_support_map_iff] at hs
      obtain ⟨h, hh, heq⟩ := hs
      cases heq
      exact (currentOfInterior_zeroSigned_stoppedNextState_currentHeight h).symm
    _ = (sixStoppedNextStateLaw.map (fun s => interiorZeroSignedEquiv
          closedFourGeometry closedFourAnchor closedFourAnchor_circuit
          closedFourAnchor_even closedFour_preconnected s.interior)).map
        (fun h => (currentOfInterior closedFourGeometry closedFourAnchor
          sixAmbientExteriorReference
          (zeroSignedToInterior closedFourGeometry closedFourAnchor
            closedFourAnchor_circuit h)).currentHeight) := by
      rw [PMF.map_comp]
      rfl
    _ = (PMF.uniformOfFintype FourZeroSigned).map
        (fun h => (currentOfInterior closedFourGeometry closedFourAnchor
          sixAmbientExteriorReference
          (zeroSignedToInterior closedFourGeometry closedFourAnchor
            closedFourAnchor_circuit h)).currentHeight) := by
      rw [sixStoppedNextStateLaw_map_zeroSignedInterior]
    _ = sixOrderedHighCurrentHeightLawAtZero := by
      have hm := congrArg (PMF.map (fun s : ShiftedCurrent 0 => s.currentHeight))
        (zeroOrderedSignedPMF_map_high closedFourGeometry closedFourAnchor
          closedFourAnchor_circuit sixAmbientExteriorReference sixAmbientExteriorReference)
      simpa only [sixOrderedHighCurrentHeightLawAtZero, PMF.map_comp,
        Function.comp_def] using hm.symm

/-- The concrete stopped paired law at arbitrary depth, with independent
exterior parameters allowed to differ on the two actual current marginals. -/
noncomputable def fourPairedDepthLaw (highExterior lowExterior : ℤ × ℤ → ℤ) (n : ℕ) :
    PMF (Option (OrderedCurrentPair 0)) :=
  pairedOrderedDepthLaw closedFourGeometry closedFourAnchor closedFourAnchor_circuit
    highExterior lowExterior n

/-- Concrete exact first-current marginal at depth zero. -/
theorem fourPairedDepthLaw_zero_map_high (highExterior lowExterior : ℤ × ℤ → ℤ) :
    (fourPairedDepthLaw highExterior lowExterior 0).map
        (Option.map OrderedCurrentPair.high) =
      (PMF.uniformOfFintype FourZeroSigned).map
        (fun h => some (currentOfInterior closedFourGeometry closedFourAnchor
          highExterior (zeroSignedToInterior closedFourGeometry closedFourAnchor
            closedFourAnchor_circuit h))) := by
  exact pairedOrderedDepthLaw_zero_map_high closedFourGeometry closedFourAnchor
    closedFourAnchor_circuit highExterior lowExterior

/-- Concrete exact second-current marginal at depth zero. -/
theorem fourPairedDepthLaw_zero_map_low (highExterior lowExterior : ℤ × ℤ → ℤ) :
    (fourPairedDepthLaw highExterior lowExterior 0).map
        (Option.map OrderedCurrentPair.low) =
      (PMF.uniformOfFintype FourZeroSigned).map
        (fun h => some (currentOfInterior closedFourGeometry closedFourAnchor
          lowExterior (zeroSignedToInterior closedFourGeometry closedFourAnchor
            closedFourAnchor_circuit h))) := by
  exact pairedOrderedDepthLaw_zero_map_low closedFourGeometry closedFourAnchor
    closedFourAnchor_circuit highExterior lowExterior

/-- Full high current-height output at arbitrary paired recursion depth,
using exactly the deterministic retained-exterior parameter of the client
second law below. -/
noncomputable def sixOrderedHighCurrentHeightLawAtDepth (n : ℕ) :
    PMF (Option (ℤ × ℤ → ℤ)) :=
  (fourPairedDepthLaw sixAmbientExteriorReference sixAmbientExteriorReference n).map
    (Option.map fun q : OrderedCurrentPair 0 => q.high.currentHeight)

/-- The arbitrary-depth output coheres at depth zero with the full high
current-height law just identified with the actual stopped next state. -/
theorem sixOrderedHighCurrentHeightLawAtDepth_zero :
    sixOrderedHighCurrentHeightLawAtDepth 0 =
      sixOrderedHighCurrentHeightLawAtZero.map (fun h => some h) := by
  rw [sixOrderedHighCurrentHeightLawAtDepth, sixOrderedHighCurrentHeightLawAtZero,
    fourPairedDepthLaw, pairedOrderedDepthLaw, PMF.map_comp, PMF.map_comp]
  rfl

/-- Exact depth-zero full-height marginal of the actual stopped next state in
the arbitrary-depth high output. -/
theorem sixStoppedNextStateLaw_map_some_currentHeight_eq_depthZero :
    sixStoppedNextStateLaw.map (fun s => some s.current.currentHeight) =
      sixOrderedHighCurrentHeightLawAtDepth 0 := by
  rw [sixOrderedHighCurrentHeightLawAtDepth_zero,
    ← sixStoppedNextStateLaw_map_currentHeight_eq_orderedHigh, PMF.map_comp]
  rfl

/-- The client whole-second law uses the actual stopped-next-state law as its
low base, not an independently invented envelope or product predecessor. -/
noncomputable def sixPairedDepthSecondLaw (n : ℕ) :
    PMF (ShiftedCurrentWithInterior closedFourGeometry closedFourAnchor ×
      Option (ShiftedCurrent 0)) :=
  pairedDepthSecondLaw closedFourGeometry closedFourAnchor closedFourAnchor_circuit
    sixAmbientExteriorReference sixStoppedNextStateLaw n

/-- Joint law of the retained high exterior and whole second output from two
actual stopped-next-state base laws. -/
noncomputable def sixPairedDepthExteriorSecondLaw (n : ℕ) :
    PMF (({z : ℤ × ℤ // z ∉ closedFourGeometry.enclosed} → ℤ) ×
      (ShiftedCurrentWithInterior closedFourGeometry closedFourAnchor ×
        Option (ShiftedCurrent 0))) :=
  pairedDepthExteriorSecondLaw closedFourGeometry closedFourAnchor
    closedFourAnchor_circuit sixAmbientExteriorReference
    sixStoppedNextStateLaw sixStoppedNextStateLaw n

/-- Literal retained-exterior/whole-second independence for every recursion
depth.  This is an exact PMF product, not an expectation-only factorization. -/
theorem sixPairedDepthExteriorSecondLaw_eq_product (n : ℕ) :
    sixPairedDepthExteriorSecondLaw n =
      pmfProduct
        (sixStoppedNextStateLaw.map
          (retainedExterior closedFourGeometry closedFourAnchor))
        (sixPairedDepthSecondLaw n) := rfl

@[simp] theorem sixPairedDepthExteriorSecondLaw_map_exterior (n : ℕ) :
    (sixPairedDepthExteriorSecondLaw n).map Prod.fst =
      sixStoppedNextStateLaw.map
        (retainedExterior closedFourGeometry closedFourAnchor) := by
  exact pairedDepthExteriorSecondLaw_map_exterior closedFourGeometry closedFourAnchor
    closedFourAnchor_circuit sixAmbientExteriorReference
    sixStoppedNextStateLaw sixStoppedNextStateLaw n

@[simp] theorem sixPairedDepthExteriorSecondLaw_map_second (n : ℕ) :
    (sixPairedDepthExteriorSecondLaw n).map Prod.snd = sixPairedDepthSecondLaw n := by
  exact pairedDepthExteriorSecondLaw_map_second closedFourGeometry closedFourAnchor
    closedFourAnchor_circuit sixAmbientExteriorReference
    sixStoppedNextStateLaw sixStoppedNextStateLaw n

/-- A charged surviving sample of the literal radius-four depth law has an
ordered-kernel representative, both actual source next-stable observations,
and the whole-region common-zero height/color agreement. -/
theorem fourPairedDepthLaw_mem_support_nextStable_and_commonZero
    (highExterior lowExterior : ℤ × ℤ → ℤ) {n : ℕ} {q : OrderedCurrentPair 0}
    (hq : some q ∈ (fourPairedDepthLaw highExterior lowExterior n).support)
    {z : ℤ × ℤ} (hz : z ∈ q.high.root.certificate.enclosed) :
    ∃ p ∈ (zeroOrderedSignedPMF closedFourGeometry).support,
      sourceSimpleStoppedIterate n
        (currentOfInterior closedFourGeometry closedFourAnchor highExterior
          (zeroSignedToInterior closedFourGeometry closedFourAnchor
            closedFourAnchor_circuit p.1)) = some q.high ∧
      sourceSimpleStoppedIterate n
        (currentOfInterior closedFourGeometry closedFourAnchor lowExterior
          (zeroSignedToInterior closedFourGeometry closedFourAnchor
            closedFourAnchor_circuit p.2)) = some q.low ∧
      CommonZeroHeightLoop (orderedPairLoopState q)
        q.high.currentHeight q.low.currentHeight ∧
      (commonZeroHeightPair (orderedPairLoopState q)
        q.high.currentHeight q.low.currentHeight).1 z =
      (commonZeroHeightPair (orderedPairLoopState q)
        q.high.currentHeight q.low.currentHeight).2 z ∧
      (((commonZeroHeightPair (orderedPairLoopState q)
        q.high.currentHeight q.low.currentHeight).1 z : ℤ) : ZMod 3) =
      (((commonZeroHeightPair (orderedPairLoopState q)
        q.high.currentHeight q.low.currentHeight).2 z : ℤ) : ZMod 3) := by
  rw [fourPairedDepthLaw, pairedOrderedDepthLaw, PMF.mem_support_map_iff] at hq
  obtain ⟨p, hp, heq⟩ := hq
  have hrec : pairedSourceSimpleStoppedIterate n
      (orderedCurrentPairOfSignedPair closedFourGeometry closedFourAnchor
        closedFourAnchor_circuit highExterior lowExterior p) = some q := heq
  exact ⟨p, hp,
    sourceSimpleStoppedIterate_high_of_paired_depth closedFourGeometry closedFourAnchor
      closedFourAnchor_circuit highExterior lowExterior hp hrec,
    sourceSimpleStoppedIterate_low_of_paired_depth closedFourGeometry closedFourAnchor
      closedFourAnchor_circuit highExterior lowExterior hp hrec,
    orderedPair_commonZeroHeightLoop q, orderedPair_commonZeroPair_agree q hz,
    orderedPair_commonZeroPair_color_agree q hz⟩

/-- Every surviving paired iterate has both actual single-source next-stable
observations and the literal whole-region common-zero agreement clients. -/
theorem nextStableObservation_and_commonZero_agreement_at_arbitrary_depth {n : ℕ}
    {p q : OrderedCurrentPair 0}
    (hq : pairedSourceSimpleStoppedIterate n p = some q) {z : ℤ × ℤ}
    (hz : z ∈ q.high.root.certificate.enclosed) :
    sourceSimpleStoppedIterate n p.high = some q.high ∧
    sourceSimpleStoppedIterate n p.low = some q.low ∧
    CommonZeroHeightLoop (orderedPairLoopState q)
      q.high.currentHeight q.low.currentHeight ∧
    (commonZeroHeightPair (orderedPairLoopState q)
      q.high.currentHeight q.low.currentHeight).1 z =
    (commonZeroHeightPair (orderedPairLoopState q)
      q.high.currentHeight q.low.currentHeight).2 z ∧
    (((commonZeroHeightPair (orderedPairLoopState q)
      q.high.currentHeight q.low.currentHeight).1 z : ℤ) : ZMod 3) =
    (((commonZeroHeightPair (orderedPairLoopState q)
      q.high.currentHeight q.low.currentHeight).2 z : ℤ) : ZMod 3) := by
  exact ⟨pairedSourceSimpleStoppedIterate_high hq,
    pairedSourceSimpleStoppedIterate_low hq, orderedPair_commonZeroHeightLoop q,
    orderedPair_commonZeroPair_agree q hz, orderedPair_commonZeroPair_color_agree q hz⟩

end
end SquareIce.RaySpinka.PairedAdaptiveRecursion.Client
