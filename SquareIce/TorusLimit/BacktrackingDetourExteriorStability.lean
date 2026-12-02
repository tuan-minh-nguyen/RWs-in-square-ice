import SquareIce.TorusLimit.AdaptiveOrderedPairDecrement
import SquareIce.TorusLimit.BacktrackingUpperDetourSurgery

set_option warningAsError true

/-!
# Exterior stability of arbitrary-backtracking upper-contact replacements

A separated `UpperContactDetour.replacement` contains no vertex of the removed
lower arc. Consequently, after an arbitrary height change on that entire arc
which leaves every other vertex fixed, the *same list* remains signed,
self-avoiding, and a fixed-start crossing. It is not necessary for the original
lower path to remain signed after the change.

The result is transported to every support point of the actual fixed and
stable-adaptive zero-winding exterior kernels whose explored region is the
removed arc. This is a rank-free geometric protection step for arbitrary
backtracking paths. It does not assert global planar domination or select a
DKKLM-highest crossing.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit
open UpperContactDetour

noncomputable section

/-- The complete removed lower arc, regarded as an unexplored region. -/
def lowerArcRegion {upper lower : List Lattice} (d : UpperContactDetour upper lower) :
    Set Lattice := {v | v ∈ d.lowerPrefix}

/-- Exterior agreement off the removed arc gives agreement on every retained
replacement vertex. -/
theorem eqOn_replacement_of_sameLowerArcExterior
    {upper lower : List Lattice} (d : UpperContactDetour upper lower)
    {h g : Lattice → ℤ} {y : ℤ} (hs : d.SeparatedBelow y) (hlower : lower.Nodup)
    (heq : ∀ v ∉ lowerArcRegion d, h v = g v) :
    ∀ v ∈ d.replacement, h v = g v := by
  intro v hv
  apply heq v
  intro hvlower
  exact d.not_mem_replacement_of_mem_lowerPrefix hs hlower hvlower hv

/-- Signedness and self-avoidance of the literal replacement survive an
arbitrary change of the removed lower arc. -/
theorem signed_nodup_replacement_of_sameLowerArcExterior
    {upper lower : List Lattice} (d : UpperContactDetour upper lower)
    {h g : Lattice → ℤ} {sign : ℤ} {y : ℤ}
    (hp : SignedAgreementPath h sign upper) (hq : SignedAgreementPath h sign lower)
    (hpnodup : upper.Nodup) (hqnodup : lower.Nodup)
    (hs : d.SeparatedBelow y)
    (heq : ∀ v ∉ lowerArcRegion d, h v = g v) :
    SignedAgreementPath g sign d.replacement ∧ d.replacement.Nodup := by
  have hr := d.signed_nodup_replacement hp hq hpnodup hqnodup
  exact ⟨highestStart_signedAgreementPath_congr
    (eqOn_replacement_of_sameLowerArcExterior d hs hqnodup heq) hr.1, hr.2⟩

/-- The unchanged replacement list retains its actual fixed-start,
self-avoiding crossing after the removed lower arc is changed. -/
theorem selfAvoidingPathCrossingAtStartIndex_replacement_of_sameLowerArcExterior
    {upper lower : List Lattice} (d : UpperContactDetour upper lower)
    {h g : Lattice → ℤ} {x : Lattice} {n : ℕ} {dir : Fin 4} {sign : ℤ} {i : ℕ} {y : ℤ}
    (hp : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i upper)
    (hq : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i lower)
    (hs : d.SeparatedBelow y)
    (heq : ∀ v ∉ lowerArcRegion d, h v = g v) :
    SelfAvoidingPathCrossingAtStartIndex g x n dir sign i d.replacement := by
  apply (DKKLMPolarExplored.selfAvoidingPathCrossingAtStartIndex_congr_on_path
    (path := d.replacement)
    (eqOn_replacement_of_sameLowerArcExterior d hs hq.2 heq)).mp
  exact d.selfAvoidingPathCrossingAtStartIndex_replacement hp hq

/-- Actual fixed-exterior support: every charged zero-winding environment in
the removed-arc fibre realizes the same replacement crossing. -/
theorem zeroWindingExteriorConditionalLaw_replacement_of_mem_support
    {L : ℕ} [NeZero L] {upper lower : List Lattice}
    (d : UpperContactDetour upper lower) {x : Lattice} {n : ℕ}
    {dir : Fin 4} {sign : ℤ} {i : ℕ} {y : ℤ} {ω η : ZeroWindingEnvironment L}
    (hp : SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight ω).1.1
      x n dir sign i upper)
    (hq : SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight ω).1.1
      x n dir sign i lower)
    (hs : d.SeparatedBelow y)
    (hη : η ∈ (zeroWindingExteriorConditionalLaw L (lowerArcRegion d) ω).support) :
    SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight η).1.1
      x n dir sign i d.replacement := by
  have hrel := sameZeroWindingExterior_of_mem_support_conditionalLaw
    L (lowerArcRegion d) ω η hη
  apply selfAvoidingPathCrossingAtStartIndex_replacement_of_sameLowerArcExterior
    d hp hq hs
  intro v hv
  exact (hrel v hv).symm

/-- Actual adaptive-exterior support: the same protection holds on every
charged adaptive fibre with the removed arc as its explored domain. The
summary is arbitrary; no frozen path history or raw auxiliary lift is used. -/
theorem adaptiveZeroWindingExteriorConditionalLaw_replacement_of_mem_support
    {L : ℕ} [NeZero L] {ι : Type*} {upper lower : List Lattice}
    (d : UpperContactDetour upper lower)
    (summary : ZeroWindingEnvironment L → ι) {x : Lattice} {n : ℕ}
    {dir : Fin 4} {sign : ℤ} {i : ℕ} {y : ℤ} {ω η : ZeroWindingEnvironment L}
    (hp : SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight ω).1.1
      x n dir sign i upper)
    (hq : SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight ω).1.1
      x n dir sign i lower)
    (hs : d.SeparatedBelow y)
    (hη : η ∈ (adaptiveZeroWindingExteriorConditionalLaw
      summary (fun _ => lowerArcRegion d) ω).support) :
    SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight η).1.1
      x n dir sign i d.replacement := by
  have hrel := sameAdaptiveZeroWindingExterior_of_mem_support hη
  apply selfAvoidingPathCrossingAtStartIndex_replacement_of_sameLowerArcExterior
    d hp hq hs
  intro v hv
  exact (hrel.2 v hv).symm

end

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior
