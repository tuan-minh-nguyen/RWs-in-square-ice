import SquareIce.TorusLimit.DiagonalFirstContactSplice
import SquareIce.TorusLimit.FiniteGeometricHighestPathCounterexample

set_option warningAsError true

/-!
# Upper-contact detour surgery for arbitrary backtracking paths

The first-contact splice starts at the common head of two paths.  Thus, when
both paths share a long commonPrefix, its first contact can be the second vertex and
the output can be the unchanged lower path.  This file isolates the additional
geometric input needed for upper-envelope surgery: a nonempty shared commonPrefix,
two subsequent contact vertices, and an upper arc which is fresh for the lower
path's final suffix.  The construction permits arbitrary backtracking.

The resulting path is again a literal self-avoiding signed crossing.  Under a
horizontal separation hypothesis, the whole strictly lower arc is removed.
This is a local envelope mechanism, not a global highest-path theorem: a global
planar detour decomposition and termination argument remain separate work.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope

open Components InfiniteVolume OrderedRectangleCrossings

/-- Two paths with a common nonempty initial segment and two later contacts.
The retained upper arc is `left :: upperPrefix ++ [right]`; the removed lower
arc is `lowerPrefix`.  Freshness is required only against the retained final
suffix, which is the nonvacuous condition supplied by first-contact data. -/
structure UpperContactDetour (upper lower : List Lattice) where
  commonPrefix : List Lattice
  left : Lattice
  right : Lattice
  upperPrefix : List Lattice
  lowerPrefix : List Lattice
  upperSuffix : List Lattice
  lowerSuffix : List Lattice
  upper_eq : upper = commonPrefix ++ left :: (upperPrefix ++ right :: upperSuffix)
  lower_eq : lower = commonPrefix ++ left :: (lowerPrefix ++ right :: lowerSuffix)
  fresh : upperPrefix.Disjoint (right :: lowerSuffix)

/-- First later-contact data constructs the freshness certificate.  Only a
shared nonempty initial segment and one later contact are required; there is
no separate geometric freshness premise. -/
theorem exists_upperContactDetour_of_sharedPrefix
    {upper lower common : List Lattice} {sharedLeft : Lattice}
    {upperTail lowerTail : List Lattice}
    (hu : upper = common ++ sharedLeft :: upperTail)
    (hl : lower = common ++ sharedLeft :: lowerTail)
    (hcontact : ∃ a, a ∈ upperTail ∧ a ∈ lowerTail) :
    Nonempty (UpperContactDetour upper lower) := by
  classical
  obtain ⟨upperPrefix, right, upperSuffix, huTail, hfresh, hright⟩ :=
    exists_firstSharedSplit (p := upperTail) (q := lowerTail) hcontact
  obtain ⟨lowerPrefix, lowerSuffix, hlTail⟩ := List.append_of_mem hright
  refine ⟨{
    commonPrefix := common
    left := sharedLeft
    right := right
    upperPrefix := upperPrefix
    lowerPrefix := lowerPrefix
    upperSuffix := upperSuffix
    lowerSuffix := lowerSuffix
    upper_eq := ?_
    lower_eq := ?_
    fresh := ?_ }⟩
  · calc
      upper = common ++ sharedLeft :: upperTail := hu
      _ = common ++ sharedLeft :: (upperPrefix ++ right :: upperSuffix) := by rw [huTail]
  · calc
      lower = common ++ sharedLeft :: lowerTail := hl
      _ = common ++ sharedLeft :: (lowerPrefix ++ right :: lowerSuffix) := by rw [hlTail]
  · rw [List.disjoint_left]
    intro v hvupper hvback
    have hvlower : v ∈ lowerTail := by
      rw [hlTail]
      exact List.mem_append_right _ hvback
    exact List.disjoint_left.mp hfresh hvupper hvlower

namespace UpperContactDetour

variable {upper lower : List Lattice}

/-- Replace the lower arc by the upper arc and retain the lower final suffix. -/
def replacement (d : UpperContactDetour upper lower) : List Lattice :=
  d.commonPrefix ++ d.left :: (d.upperPrefix ++ d.right :: d.lowerSuffix)

/-- The interiors of the arcs are disjoint, the upper arc is on or above a
horizontal line, the lower arc is on or below it, and some lower vertex is
strictly below.  The common prefix and final suffix are unconstrained. -/
def SeparatedBelow (d : UpperContactDetour upper lower) (y : ℤ) : Prop :=
  (d.left :: (d.upperPrefix ++ [d.right])).Forall (fun v => y ≤ v.2) ∧
    d.lowerPrefix.Forall (fun v => v.2 ≤ y) ∧
    (∃ v ∈ d.lowerPrefix, v.2 < y) ∧
    d.lowerPrefix.Disjoint (d.left :: (d.upperPrefix ++ [d.right]))

lemma upper_splice_eq (d : UpperContactDetour upper lower) :
    (d.commonPrefix ++ d.left :: d.upperPrefix) ++ d.right :: d.upperSuffix = upper := by
  symm
  calc
    upper = d.commonPrefix ++ d.left :: (d.upperPrefix ++ d.right :: d.upperSuffix) :=
      d.upper_eq
    _ = (d.commonPrefix ++ d.left :: d.upperPrefix) ++ d.right :: d.upperSuffix := by
      simp only [List.append_assoc, List.cons_append]

lemma lower_splice_eq (d : UpperContactDetour upper lower) :
    (d.commonPrefix ++ d.left :: d.lowerPrefix) ++ d.right :: d.lowerSuffix = lower := by
  symm
  calc
    lower = d.commonPrefix ++ d.left :: (d.lowerPrefix ++ d.right :: d.lowerSuffix) :=
      d.lower_eq
    _ = (d.commonPrefix ++ d.left :: d.lowerPrefix) ++ d.right :: d.lowerSuffix := by
      simp only [List.append_assoc, List.cons_append]

lemma lower_prefixSuffix_eq (d : UpperContactDetour upper lower) :
    (d.commonPrefix ++ [d.left]) ++ (d.lowerPrefix ++ d.right :: d.lowerSuffix) = lower := by
  symm
  calc
    lower = d.commonPrefix ++ d.left :: (d.lowerPrefix ++ d.right :: d.lowerSuffix) :=
      d.lower_eq
    _ = (d.commonPrefix ++ [d.left]) ++ (d.lowerPrefix ++ d.right :: d.lowerSuffix) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]

lemma sharedVertexSplice_eq_replacement (d : UpperContactDetour upper lower) :
    sharedVertexSplice (d.commonPrefix ++ d.left :: d.upperPrefix) d.right d.lowerSuffix =
      d.replacement := by
  simp only [sharedVertexSplice, replacement, List.append_assoc, List.cons_append]

/-- The replacement and both inputs have the same initial vertex. -/
theorem head?_replacement (d : UpperContactDetour upper lower) :
    d.replacement.head? = upper.head? ∧ upper.head? = lower.head? := by
  have hu : upper.head? =
      (d.commonPrefix ++ d.left :: (d.upperPrefix ++ d.right :: d.upperSuffix)).head? :=
    congrArg List.head? d.upper_eq
  have hl : lower.head? =
      (d.commonPrefix ++ d.left :: (d.lowerPrefix ++ d.right :: d.lowerSuffix)).head? :=
    congrArg List.head? d.lower_eq
  constructor
  · calc
      d.replacement.head? =
          (d.commonPrefix ++ d.left :: (d.upperPrefix ++ d.right :: d.upperSuffix)).head? := by
        cases hp : d.commonPrefix <;> simp [replacement, hp]
      _ = upper.head? := hu.symm
  · calc
      upper.head? =
          (d.commonPrefix ++ d.left :: (d.upperPrefix ++ d.right :: d.upperSuffix)).head? := hu
      _ = (d.commonPrefix ++ d.left ::
          (d.lowerPrefix ++ d.right :: d.lowerSuffix)).head? := by
        cases hp : d.commonPrefix <;> simp
      _ = lower.head? := hl.symm

/-- The replacement has exactly the lower path's final vertex. -/
theorem getLast?_replacement (d : UpperContactDetour upper lower) :
    d.replacement.getLast? = lower.getLast? := by
  have hne : d.right :: d.lowerSuffix ≠ [] := by simp
  calc
    d.replacement.getLast? =
        ((d.commonPrefix ++ d.left :: d.upperPrefix) ++ d.right :: d.lowerSuffix).getLast? := by
      simp only [replacement, List.append_assoc, List.cons_append]
    _ = (d.right :: d.lowerSuffix).getLast? :=
      List.getLast?_append_of_ne_nil _ hne
    _ = ((d.commonPrefix ++ d.left :: d.lowerPrefix) ++
        d.right :: d.lowerSuffix).getLast? :=
      (List.getLast?_append_of_ne_nil _ hne).symm
    _ = lower.getLast? := congrArg List.getLast? d.lower_splice_eq

/-- Every replacement vertex comes from one of the two actual inputs. -/
theorem mem_replacement (d : UpperContactDetour upper lower) {v : Lattice}
    (hv : v ∈ d.replacement) : v ∈ upper ∨ v ∈ lower := by
  have hform : d.replacement =
      (d.commonPrefix ++ d.left :: d.upperPrefix) ++ d.right :: d.lowerSuffix := by
    simp only [replacement, List.append_assoc, List.cons_append]
  rw [hform, List.mem_append] at hv
  rcases hv with hv | hv
  · left
    rw [← d.upper_splice_eq, List.mem_append]
    exact Or.inl hv
  · right
    rw [← d.lower_splice_eq, List.mem_append]
    exact Or.inr hv

private lemma retainedPrefix_fresh (d : UpperContactDetour upper lower)
    (hlower : lower.Nodup) :
    (d.commonPrefix ++ d.left :: d.upperPrefix).Disjoint (d.right :: d.lowerSuffix) := by
  rw [List.disjoint_left]
  intro v hv
  have hv' : v ∈ d.commonPrefix ∨ v = d.left ∨ v ∈ d.upperPrefix := by
    simpa only [List.mem_append, List.mem_cons] using hv
  have hform : ((d.commonPrefix ++ d.left :: d.lowerPrefix) ++
      d.right :: d.lowerSuffix).Nodup := by
    rwa [d.lower_splice_eq]
  rcases hv' with hvpre | rfl | hvup
  · intro hvback
    have hvleft : v ∈ d.commonPrefix ++ d.left :: d.lowerPrefix :=
      List.mem_append_left _ hvpre
    exact (List.nodup_append.mp hform).2.2 v hvleft v hvback rfl
  · intro hvback
    have hvleft : d.left ∈ d.commonPrefix ++ d.left :: d.lowerPrefix := by simp
    exact (List.nodup_append.mp hform).2.2 d.left hvleft d.left hvback rfl
  · exact List.disjoint_left.mp d.fresh hvup

/-- Signedness and self-avoidance of upper-contact replacement. -/
theorem signed_nodup_replacement (d : UpperContactDetour upper lower)
    {h : Lattice → ℤ} {sign : ℤ}
    (hp : SignedAgreementPath h sign upper) (hq : SignedAgreementPath h sign lower)
    (hpnodup : upper.Nodup) (hqnodup : lower.Nodup) :
    SignedAgreementPath h sign d.replacement ∧ d.replacement.Nodup := by
  have hs := signed_nodup_sharedVertexSplice
    (pre := d.commonPrefix ++ d.left :: d.upperPrefix)
    (qpre := d.commonPrefix ++ d.left :: d.lowerPrefix)
    (psuf := d.upperSuffix) (qsuf := d.lowerSuffix) (a := d.right)
    (by rwa [d.upper_splice_eq]) (by rwa [d.lower_splice_eq])
    (by rwa [d.upper_splice_eq]) (by rwa [d.lower_splice_eq])
    (retainedPrefix_fresh d hqnodup)
  rwa [d.sharedVertexSplice_eq_replacement] at hs

/-- Replacement of actual crossings with a fixed initial vertex. -/
theorem crossesFromOnPath_replacement (d : UpperContactDetour upper lower)
    {h : Lattice → ℤ} {x z : Lattice} {n : ℕ} {dir : Fin 4} {sign : ℤ}
    (hp : CrossesFromOnPath h x n dir sign z upper)
    (hq : CrossesFromOnPath h x n dir sign z lower)
    (hpnodup : upper.Nodup) (hqnodup : lower.Nodup) :
    CrossesFromOnPath h x n dir sign z d.replacement ∧ d.replacement.Nodup ∧
      d.replacement.getLast? = lower.getLast? := by
  obtain ⟨wu, huhead, hulast, hustart, huend, husupp, husigned⟩ := hp
  obtain ⟨wl, hlhead, hllast, hlstart, hlend, hlsupp, hlsigned⟩ := hq
  have hs := signed_nodup_replacement d husigned hlsigned hpnodup hqnodup
  refine ⟨⟨wl, ?_, d.getLast?_replacement.trans hllast, hustart, hlend, ?_, hs.1⟩,
    hs.2, d.getLast?_replacement⟩
  · exact d.head?_replacement.1.trans huhead
  · intro v hv
    rcases d.mem_replacement hv with hvu | hvl
    · exact husupp v hvu
    · exact hlsupp v hvl

/-- The same replacement at the literal self-avoiding fixed-start crossing
predicate used by the ordered-crossing development. -/
theorem selfAvoidingPathCrossingAtStartIndex_replacement
    (d : UpperContactDetour upper lower)
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {dir : Fin 4} {sign : ℤ} {i : ℕ}
    (hp : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i upper)
    (hq : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i lower) :
    SelfAvoidingPathCrossingAtStartIndex h x n dir sign i d.replacement := by
  obtain ⟨zp, hpCross, hi⟩ := hp.1
  obtain ⟨zq, hqCross, _⟩ := hq.1
  obtain ⟨wp, hphead, hplast, hpstart, hpend, hpsupp, hpsigned⟩ := hpCross
  obtain ⟨wq, hqhead, hqlast, hqstart, hqend, hqsupp, hqsigned⟩ := hqCross
  have hz : zq = zp := by
    apply Option.some.inj
    calc
      some zq = lower.head? := hqhead.symm
      _ = upper.head? := d.head?_replacement.2.symm
      _ = some zp := hphead
  subst zq
  let hp' : CrossesFromOnPath h x n dir sign zp upper :=
    ⟨wp, hphead, hplast, hpstart, hpend, hpsupp, hpsigned⟩
  let hq' : CrossesFromOnPath h x n dir sign zp lower :=
    ⟨wq, hqhead, hqlast, hqstart, hqend, hqsupp, hqsigned⟩
  obtain ⟨hr, hrnodup, _⟩ := crossesFromOnPath_replacement d hp' hq' hp.2 hq.2
  exact ⟨⟨zp, hr, hi⟩, hrnodup⟩

/-- Shared-prefix later-contact data suffices to produce a replacement which
is again an actual self-avoiding crossing, with the lower endpoint and only
vertices from the two original paths. -/
theorem exists_selfAvoidingPathCrossingAtStartIndex_replacement_of_sharedPrefix
    {upper lower common : List Lattice} {sharedLeft : Lattice}
    {upperTail lowerTail : List Lattice}
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {dir : Fin 4} {sign : ℤ} {i : ℕ}
    (hu : upper = common ++ sharedLeft :: upperTail)
    (hl : lower = common ++ sharedLeft :: lowerTail)
    (hcontact : ∃ a, a ∈ upperTail ∧ a ∈ lowerTail)
    (hp : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i upper)
    (hq : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i lower) :
    ∃ r : List Lattice, SelfAvoidingPathCrossingAtStartIndex h x n dir sign i r ∧
      r.getLast? = lower.getLast? ∧ ∀ v ∈ r, v ∈ upper ∨ v ∈ lower := by
  obtain ⟨d⟩ := exists_upperContactDetour_of_sharedPrefix hu hl hcontact
  exact ⟨d.replacement, selfAvoidingPathCrossingAtStartIndex_replacement d hp hq,
    d.getLast?_replacement, fun _ hv => d.mem_replacement hv⟩

/-- Under horizontal separation, no vertex of the lower arc survives
in the replacement. -/
theorem lowerPrefix_disjoint_replacement (d : UpperContactDetour upper lower)
    {y : ℤ} (hs : d.SeparatedBelow y) (hlower : lower.Nodup) :
    d.lowerPrefix.Disjoint d.replacement := by
  rw [List.disjoint_left]
  intro v hvlower hvresult
  have hv' : v ∈ d.commonPrefix ∨ v = d.left ∨ v ∈ d.upperPrefix ∨
      v = d.right ∨ v ∈ d.lowerSuffix := by
    simpa only [replacement, List.mem_append, List.mem_cons, List.mem_singleton,
      or_assoc] using hvresult
  rcases hv' with hvpre | rfl | hvup | rfl | hvsuf
  · have hform : ((d.commonPrefix ++ [d.left]) ++
        (d.lowerPrefix ++ d.right :: d.lowerSuffix)).Nodup := by
      rwa [d.lower_prefixSuffix_eq]
    have hvback : v ∈ d.lowerPrefix ++ d.right :: d.lowerSuffix :=
      List.mem_append_left _ hvlower
    have hvfront : v ∈ d.commonPrefix ++ [d.left] :=
      List.mem_append_left _ hvpre
    exact (List.nodup_append.mp hform).2.2 v hvfront v hvback rfl
  · have hu : d.left ∈ d.left :: (d.upperPrefix ++ [d.right]) := by simp
    exact List.disjoint_left.mp hs.2.2.2 hvlower hu
  · have hu : v ∈ d.left :: (d.upperPrefix ++ [d.right]) := by
      simp only [List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl hvup)
    exact List.disjoint_left.mp hs.2.2.2 hvlower hu
  · have hu : d.right ∈ d.left :: (d.upperPrefix ++ [d.right]) := by simp
    exact List.disjoint_left.mp hs.2.2.2 hvlower hu
  · have hform : ((d.commonPrefix ++ d.left :: d.lowerPrefix) ++
        d.right :: d.lowerSuffix).Nodup := by
      rwa [d.lower_splice_eq]
    have hvfront : v ∈ d.commonPrefix ++ d.left :: d.lowerPrefix := by
      simp only [List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr hvlower)
    have hvback : v ∈ d.right :: d.lowerSuffix := List.mem_cons_of_mem _ hvsuf
    exact (List.nodup_append.mp hform).2.2 v hvfront v hvback rfl

/-- None of the strictly lower detour vertices belongs to the new crossing. -/
theorem not_mem_replacement_of_mem_lowerPrefix (d : UpperContactDetour upper lower)
    {y : ℤ} (hs : d.SeparatedBelow y) (hlower : lower.Nodup)
    {v : Lattice} (hv : v ∈ d.lowerPrefix) : v ∉ d.replacement :=
  List.disjoint_left.mp (lowerPrefix_disjoint_replacement d hs hlower) hv

end UpperContactDetour

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope
