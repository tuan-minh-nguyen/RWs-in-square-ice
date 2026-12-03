import SquareIce.Probability.RaySpinkaAdaptiveAbsoluteOrderedKernel
import SquareIce.Probability.RaySpinkaNestedLoopSplice

set_option warningAsError true

/-!
# Support-aware common-zero client of the adaptive ordered kernel

The old common-zero implication required domination of one second height
against every first height.  This client instead evaluates it on one ordered
joint sample, which is the statement valid for the adaptive Step-2 law.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.AdaptiveAbsoluteOrdered.Client

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open Environment InfiniteVolume
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.AdaptiveAbsoluteOrdered

noncomputable section

variable {D : Set Lattice} [Fintype D]

/-- On an ordered joint sample, a zero outermost first-height circuit gives a
common-zero splice and simultaneous height/height-mod-three agreement on every
observation vertex contained in that circuit's current interior. -/
theorem exists_commonZeroHeightPair_of_mem_support
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') {p : SignedHom C' × SignedHom C}
    (hp : p ∈ (planarSignedAbsoluteOrderedPMF C C' hCC').support)
    {v : InfiniteVolume.Lattice} {new : AdaptiveLoopState v}
    (loops : Finset (CertifiedLevelLoop (ambientSignedHeight p.1) v 6))
    (hloops : loops.Nonempty)
    (hstate :
      let γ := outermostEnclosedLoop loops hloops
      new.prime = some γ.enclosed ∧ new.unprimed = γ.enclosed ∧
        new.succeeded = true)
    (hzero : ∀ z ∈ (outermostEnclosedLoop loops hloops).circuit,
      ambientSignedHeight p.1 z = 0)
    (Q : Finset InfiniteVolume.Lattice) (hQ : Q ⊆ new.unprimed) :
    ∃ new' : AdaptiveLoopState v, Q ⊆ new'.unprimed ∧
      CommonZeroHeightLoop new' (ambientSignedHeight p.1) (ambientSignedHeight p.2) ∧
      ∀ z ∈ Q,
        (commonZeroHeightPair new' (ambientSignedHeight p.1) (ambientSignedHeight p.2)).1 z =
          (commonZeroHeightPair new' (ambientSignedHeight p.1) (ambientSignedHeight p.2)).2 z ∧
        (((commonZeroHeightPair new' (ambientSignedHeight p.1)
          (ambientSignedHeight p.2)).1 z : ℤ) : ZMod 3) =
        (((commonZeroHeightPair new' (ambientSignedHeight p.1)
          (ambientSignedHeight p.2)).2 z : ℤ) : ZMod 3) := by
  have hcommon := commonZeroHeightLoop_of_mem_planarSignedAbsoluteOrderedPMF_support
    C C' hCC' hp loops hloops hstate hzero
  refine ⟨new, hQ, hcommon, ?_⟩
  intro z hz
  exact ⟨commonZeroHeightPair_agree_of_mem hcommon (hQ hz),
    commonZeroHeightPair_color_agree_of_mem hcommon (hQ hz)⟩

end

end SquareIce.RaySpinka.AdaptiveAbsoluteOrdered.Client
