import SquareIce.TorusLimit.PlanarRegionDetourStability

set_option warningAsError true

/-!
# Canonical first-contact noncrossing and exterior stability

The first-contact constructor gives more than freshness against the donor
suffix. The retained upper interior is fresh for the entire lower tail. We
retain that certificate explicitly and call it `FirstLaterContact`. Together
with self-avoidance of the lower path it excludes both contact vertices from
the removed lower interior, so the retained arc itself is a literal
`RegionSeparatedAbove` witness.

This repairs the geometric issue exposed by the earlier-contact example: that
example deliberately skips an earlier shared vertex and therefore is not a
first-later-contact detour. Taking the actual first hit gives a noncrossing
arc decomposition and conditional measure one for its replacement on every
charged adaptive exterior fibre. This is not a highest-path selector or a
positive start-side blocking estimate.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.PlanarRegion.FirstContact

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope
open UpperContactDetour

noncomputable section

/-- First contact along the upper path: its retained interior is disjoint
from the complete lower tail, not merely from the suffix after the contact. -/
def FirstLaterContact {upper lower : List Lattice}
    (d : UpperContactDetour upper lower) : Prop :=
  d.upperPrefix.Disjoint (d.lowerPrefix ++ d.right :: d.lowerSuffix)

/-- The original shared-prefix constructor supplies the stronger whole-tail
freshness certificate defining `FirstLaterContact`. -/
theorem exists_firstLaterContactDetour_of_sharedPrefix
    {upper lower common : List Lattice} {sharedLeft : Lattice}
    {upperTail lowerTail : List Lattice}
    (hu : upper = common ++ sharedLeft :: upperTail)
    (hl : lower = common ++ sharedLeft :: lowerTail)
    (hcontact : ∃ a, a ∈ upperTail ∧ a ∈ lowerTail) :
    ∃ d : UpperContactDetour upper lower, FirstLaterContact d := by
  classical
  obtain ⟨upperPrefix, right, upperSuffix, huTail, hfresh, hright⟩ :=
    exists_firstSharedSplit (p := upperTail) (q := lowerTail) hcontact
  obtain ⟨lowerPrefix, lowerSuffix, hlTail⟩ := List.append_of_mem hright
  let d : UpperContactDetour upper lower := {
    commonPrefix := common
    left := sharedLeft
    right := right
    upperPrefix := upperPrefix
    lowerPrefix := lowerPrefix
    upperSuffix := upperSuffix
    lowerSuffix := lowerSuffix
    upper_eq := by
      calc
        upper = common ++ sharedLeft :: upperTail := hu
        _ = common ++ sharedLeft :: (upperPrefix ++ right :: upperSuffix) := by
          rw [huTail]
    lower_eq := by
      calc
        lower = common ++ sharedLeft :: lowerTail := hl
        _ = common ++ sharedLeft :: (lowerPrefix ++ right :: lowerSuffix) := by
          rw [hlTail]
    fresh := by
      rw [List.disjoint_left]
      intro v hvupper hvback
      have hvlower : v ∈ lowerTail := by
        rw [hlTail]
        exact List.mem_append_right lowerPrefix hvback
      exact List.disjoint_left.mp hfresh hvupper hvlower }
  refine ⟨d, ?_⟩
  change upperPrefix.Disjoint (lowerPrefix ++ right :: lowerSuffix)
  rw [← hlTail]
  exact hfresh

/-- Self-avoidance excludes the left contact from the lower interior. -/
lemma not_mem_lowerPrefix_left {upper lower : List Lattice}
    (d : UpperContactDetour upper lower) (hlower : lower.Nodup) :
    d.left ∉ d.lowerPrefix := by
  have hform : ((d.commonPrefix ++ [d.left]) ++
      (d.lowerPrefix ++ d.right :: d.lowerSuffix)).Nodup := by
    rwa [d.lower_prefixSuffix_eq]
  intro hv
  have hvfront : d.left ∈ d.commonPrefix ++ [d.left] := by simp
  have hvback : d.left ∈ d.lowerPrefix ++ d.right :: d.lowerSuffix :=
    List.mem_append_left (d.right :: d.lowerSuffix) hv
  exact (List.nodup_append.mp hform).2.2 d.left hvfront d.left hvback rfl

/-- Self-avoidance excludes the right contact from the lower interior. -/
lemma not_mem_lowerPrefix_right {upper lower : List Lattice}
    (d : UpperContactDetour upper lower) (hlower : lower.Nodup) :
    d.right ∉ d.lowerPrefix := by
  have hform : ((d.commonPrefix ++ [d.left]) ++
      (d.lowerPrefix ++ d.right :: d.lowerSuffix)).Nodup := by
    rwa [d.lower_prefixSuffix_eq]
  have hback : (d.lowerPrefix ++ d.right :: d.lowerSuffix).Nodup :=
    (List.nodup_append.mp hform).2.1
  intro hv
  have hvback : d.right ∈ d.right :: d.lowerSuffix := by simp
  exact (List.nodup_append.mp hback).2.2 d.right hv d.right hvback rfl

/-- A canonical first-later-contact decomposition is noncrossing throughout
its two arc interiors. -/
theorem lowerPrefix_disjoint_retainedUpperArc_of_firstLaterContact
    {upper lower : List Lattice} (d : UpperContactDetour upper lower)
    (hf : FirstLaterContact d) (hlower : lower.Nodup) :
    d.lowerPrefix.Disjoint (retainedUpperArc d) := by
  rw [List.disjoint_left]
  intro v hvlower hvretained
  have hv' : v = d.left ∨ v ∈ d.upperPrefix ∨ v = d.right := by
    simpa only [retainedUpperArc, List.mem_cons, List.mem_append,
      List.mem_singleton, List.not_mem_nil, or_false, or_assoc] using hvretained
  rcases hv' with rfl | hvupper | rfl
  · exact not_mem_lowerPrefix_left d hlower hvlower
  · exact List.disjoint_left.mp hf hvupper
      (List.mem_append_left (d.right :: d.lowerSuffix) hvlower)
  · exact not_mem_lowerPrefix_right d hlower hvlower

/-- No vertical order is needed for the literal region predicate: the retained
arc itself is a separating region once first-contact noncrossing is known. -/
theorem regionSeparatedAbove_retainedArc_of_firstLaterContact
    {upper lower : List Lattice} (d : UpperContactDetour upper lower)
    (hf : FirstLaterContact d) (hlower : lower.Nodup) :
    RegionSeparatedAbove d {u | u ∈ retainedUpperArc d} := by
  refine ⟨fun _ hu => hu, ?_⟩
  intro v hvlower hvretained
  exact List.disjoint_left.mp
    (lowerPrefix_disjoint_retainedUpperArc_of_firstLaterContact d hf hlower)
    hvlower hvretained

/-- Shared-prefix data produce a genuine above-separated path decomposition,
not an arbitrary late-contact detour. -/
theorem exists_regionSeparatedAbove_of_sharedPrefix
    {upper lower common : List Lattice} {sharedLeft : Lattice}
    {upperTail lowerTail : List Lattice}
    (hu : upper = common ++ sharedLeft :: upperTail)
    (hl : lower = common ++ sharedLeft :: lowerTail)
    (hcontact : ∃ a, a ∈ upperTail ∧ a ∈ lowerTail)
    (hlower : lower.Nodup) :
    ∃ d : UpperContactDetour upper lower, FirstLaterContact d ∧
      RegionSeparatedAbove d {u | u ∈ retainedUpperArc d} := by
  obtain ⟨d, hf⟩ := exists_firstLaterContactDetour_of_sharedPrefix hu hl hcontact
  exact ⟨d, hf, regionSeparatedAbove_retainedArc_of_firstLaterContact d hf hlower⟩

/-- The replacement crossing survives every height change fixed off the
removed first-contact lower arc. -/
theorem selfAvoidingPathCrossingAtStartIndex_replacement_of_firstLaterContact
    {upper lower : List Lattice} (d : UpperContactDetour upper lower)
    (hf : FirstLaterContact d) {h g : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {dir : Fin 4} {sign : ℤ} {i : ℕ}
    (hp : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i upper)
    (hq : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i lower)
    (heq : ∀ v ∉ lowerArcRegion d, h v = g v) :
    SelfAvoidingPathCrossingAtStartIndex g x n dir sign i d.replacement :=
  selfAvoidingPathCrossingAtStartIndex_replacement_of_regionSeparatedAbove
    d (regionSeparatedAbove_retainedArc_of_firstLaterContact d hf hq.2) hp hq heq

/-- On every charged adaptive fibre rooted at two actual input paths, canonical
first-contact replacement has conditional measure one. -/
theorem adaptiveZeroWindingExteriorConditionalLaw_replacement_eq_one_of_firstLaterContact
    {L : ℕ} [NeZero L] {ι : Type*} {upper lower : List Lattice}
    (d : UpperContactDetour upper lower) (hf : FirstLaterContact d)
    (summary : ZeroWindingEnvironment L → ι) {x : Lattice} {n : ℕ}
    {dir : Fin 4} {sign : ℤ} {i : ℕ} {ω : ZeroWindingEnvironment L}
    (hp : SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight ω).1.1
      x n dir sign i upper)
    (hq : SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight ω).1.1
      x n dir sign i lower) :
    (adaptiveZeroWindingExteriorConditionalLaw
      summary (fun _ => lowerArcRegion d) ω).toMeasure
        (detourReplacementCrossingEvent d x n dir sign i) = 1 :=
  adaptiveZeroWindingExteriorConditionalLaw_replacement_eq_one
    d (regionSeparatedAbove_retainedArc_of_firstLaterContact d hf hq.2)
    summary hp hq

/-- Direct shared-prefix packaging: it returns the detour, its noncrossing
certificate and the exact adaptive certainty conclusion. -/
theorem exists_adaptive_replacement_eq_one_of_sharedPrefix
    {L : ℕ} [NeZero L] {ι : Type*} {upper lower common : List Lattice}
    {sharedLeft : Lattice} {upperTail lowerTail : List Lattice}
    (summary : ZeroWindingEnvironment L → ι) {x : Lattice} {n : ℕ}
    {dir : Fin 4} {sign : ℤ} {i : ℕ} {ω : ZeroWindingEnvironment L}
    (hu : upper = common ++ sharedLeft :: upperTail)
    (hl : lower = common ++ sharedLeft :: lowerTail)
    (hcontact : ∃ a, a ∈ upperTail ∧ a ∈ lowerTail)
    (hp : SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight ω).1.1
      x n dir sign i upper)
    (hq : SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight ω).1.1
      x n dir sign i lower) :
    ∃ d : UpperContactDetour upper lower, FirstLaterContact d ∧
      RegionSeparatedAbove d {u | u ∈ retainedUpperArc d} ∧
      (adaptiveZeroWindingExteriorConditionalLaw
        summary (fun _ => lowerArcRegion d) ω).toMeasure
          (detourReplacementCrossingEvent d x n dir sign i) = 1 := by
  obtain ⟨d, hf, hA⟩ := exists_regionSeparatedAbove_of_sharedPrefix hu hl hcontact hq.2
  exact ⟨d, hf, hA,
    adaptiveZeroWindingExteriorConditionalLaw_replacement_eq_one_of_firstLaterContact
      d hf summary hp hq⟩

end

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.PlanarRegion.FirstContact
