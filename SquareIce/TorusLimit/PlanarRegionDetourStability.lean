import SquareIce.TorusLimit.BacktrackingDetourExteriorStability

set_option warningAsError true

/-!
# Planar-region domination for backtracking upper-contact detours

Whole-lower-arc exterior stability does not need a horizontal separating line
or a vertical/path-code rank. It needs an actual planar region containing the
retained upper arc and avoiding every removed lower-arc vertex. A columnwise
strict above/below certificate supplies that region also when vertical ranges
interlace and horizontal backtracking occurs.

On a charged adaptive fibre rooted at a state containing both original arcs,
the replacement crossing consequently has conditional measure one. This is a
path-stability statement only: it does not identify a highest crossing and is
not the start-side blocking estimate in `AdaptiveOrderedPairDecrement`.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.PlanarRegion

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit
open UpperContactDetour

noncomputable section

/-- The arc retained from the upper input in an upper-contact replacement. -/
def retainedUpperArc {upper lower : List Lattice}
    (d : UpperContactDetour upper lower) : List Lattice :=
  d.left :: (d.upperPrefix ++ [d.right])

/-- A genuine set-theoretic planar above-region: it contains every retained
upper vertex and no vertex of the removed lower arc. Common endpoints cause
no problem because `lowerPrefix` excludes them. -/
def RegionSeparatedAbove {upper lower : List Lattice}
    (d : UpperContactDetour upper lower) (A : Set Lattice) : Prop :=
  (∀ u ∈ retainedUpperArc d, u ∈ A) ∧ ∀ v ∈ d.lowerPrefix, v ∉ A

/-- Finite columnwise planar domination. Horizontal backtracking is allowed:
there may be several retained vertices in one column, and each must lie
strictly above every removed lower vertex in that same column. -/
def ColumnwiseAbove {upper lower : List Lattice}
    (d : UpperContactDetour upper lower) : Prop :=
  (retainedUpperArc d).Forall fun u => d.lowerPrefix.Forall fun v =>
    u.1 = v.1 → v.2 < u.2

/-- The strict epigraph of the removed lower arc, read column by column. -/
def lowerArcEpigraph {upper lower : List Lattice}
    (d : UpperContactDetour upper lower) : Set Lattice :=
  {u | ∀ v ∈ d.lowerPrefix, u.1 = v.1 → v.2 < u.2}

/-- Columnwise domination supplies a genuine planar separating region. -/
theorem regionSeparatedAbove_of_columnwiseAbove
    {upper lower : List Lattice} (d : UpperContactDetour upper lower)
    (hc : ColumnwiseAbove d) : RegionSeparatedAbove d (lowerArcEpigraph d) := by
  constructor
  · intro u hu
    exact List.forall_iff_forall_mem.mp
      (List.forall_iff_forall_mem.mp hc u hu)
  · intro v hv hA
    exact (lt_irrefl v.2 (hA v hv rfl)).elim

/-- The old horizontal-line certificate is a special planar region argument.
Upper vertices on the separating line are adjoined to the strict upper
half-plane; the old arc-disjointness clause handles precisely those vertices. -/
theorem regionSeparatedAbove_of_separatedBelow
    {upper lower : List Lattice} (d : UpperContactDetour upper lower) {y : ℤ}
    (hs : d.SeparatedBelow y) :
    RegionSeparatedAbove d {u | y < u.2 ∨ u ∈ retainedUpperArc d} := by
  constructor
  · exact fun u hu => Or.inr hu
  · intro v hv hA
    have hvle : v.2 ≤ y := List.forall_iff_forall_mem.mp hs.2.1 v hv
    rcases hA with hlt | hu
    · omega
    · exact List.disjoint_left.mp hs.2.2.2 hv hu

/-- An earlier contact shared by the two arc interiors makes planar region
separation impossible. This is the geometric defect that a first-contact
construction must exclude. -/
theorem not_regionSeparatedAbove_of_mem_arc_intersection
    {upper lower : List Lattice} {d : UpperContactDetour upper lower} {v : Lattice}
    (hvlower : v ∈ d.lowerPrefix) (hvupper : v ∈ retainedUpperArc d)
    (A : Set Lattice) : ¬ RegionSeparatedAbove d A := by
  intro hA
  exact hA.2 v hvlower (hA.1 v hvupper)

/-- Region domination removes the whole lower arc, with no vertical-rank or
horizontal-separation premise. -/
theorem lowerPrefix_disjoint_replacement_of_regionSeparatedAbove
    {upper lower : List Lattice} (d : UpperContactDetour upper lower)
    {A : Set Lattice} (hA : RegionSeparatedAbove d A) (hlower : lower.Nodup) :
    d.lowerPrefix.Disjoint d.replacement := by
  rw [List.disjoint_left]
  intro v hvlower hvresult
  have hv' : v ∈ d.commonPrefix ∨ v = d.left ∨ v ∈ d.upperPrefix ∨
      v = d.right ∨ v ∈ d.lowerSuffix := by
    simpa only [UpperContactDetour.replacement, List.mem_append, List.mem_cons,
      List.mem_singleton, or_assoc] using hvresult
  rcases hv' with hvpre | rfl | hvup | rfl | hvsuf
  · have hform : ((d.commonPrefix ++ [d.left]) ++
        (d.lowerPrefix ++ d.right :: d.lowerSuffix)).Nodup := by
      rwa [d.lower_prefixSuffix_eq]
    have hvback : v ∈ d.lowerPrefix ++ d.right :: d.lowerSuffix :=
      List.mem_append_left _ hvlower
    have hvfront : v ∈ d.commonPrefix ++ [d.left] :=
      List.mem_append_left _ hvpre
    exact (List.nodup_append.mp hform).2.2 v hvfront v hvback rfl
  · exact hA.2 d.left hvlower (hA.1 d.left (by simp [retainedUpperArc]))
  · exact hA.2 v hvlower (hA.1 v (by simp [retainedUpperArc, hvup]))
  · exact hA.2 d.right hvlower (hA.1 d.right (by simp [retainedUpperArc]))
  · have hform : ((d.commonPrefix ++ d.left :: d.lowerPrefix) ++
        d.right :: d.lowerSuffix).Nodup := by
      rwa [d.lower_splice_eq]
    have hvfront : v ∈ d.commonPrefix ++ d.left :: d.lowerPrefix := by
      simp only [List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr hvlower)
    have hvback : v ∈ d.right :: d.lowerSuffix := List.mem_cons_of_mem _ hvsuf
    exact (List.nodup_append.mp hform).2.2 v hvfront v hvback rfl

/-- Every replacement vertex is fixed by equality off the removed lower arc. -/
theorem eqOn_replacement_of_regionSeparatedAbove
    {upper lower : List Lattice} (d : UpperContactDetour upper lower)
    {A : Set Lattice} (hA : RegionSeparatedAbove d A)
    {h g : Lattice → ℤ} (hlower : lower.Nodup)
    (heq : ∀ v ∉ lowerArcRegion d, h v = g v) :
    ∀ v ∈ d.replacement, h v = g v := by
  intro v hv
  apply heq v
  intro hvlower
  exact List.disjoint_left.mp
    (lowerPrefix_disjoint_replacement_of_regionSeparatedAbove d hA hlower)
    hvlower hv

/-- Region-dominated replacement survives an arbitrary change of the complete
removed lower arc, with no rank selector. -/
theorem selfAvoidingPathCrossingAtStartIndex_replacement_of_regionSeparatedAbove
    {upper lower : List Lattice} (d : UpperContactDetour upper lower)
    {A : Set Lattice} (hA : RegionSeparatedAbove d A)
    {h g : Lattice → ℤ} {x : Lattice} {n : ℕ} {dir : Fin 4} {sign : ℤ} {i : ℕ}
    (hp : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i upper)
    (hq : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i lower)
    (heq : ∀ v ∉ lowerArcRegion d, h v = g v) :
    SelfAvoidingPathCrossingAtStartIndex g x n dir sign i d.replacement := by
  apply (DKKLMPolarExplored.selfAvoidingPathCrossingAtStartIndex_congr_on_path
    (path := d.replacement)
    (eqOn_replacement_of_regionSeparatedAbove d hA hq.2 heq)).mp
  exact d.selfAvoidingPathCrossingAtStartIndex_replacement hp hq

/-- The exact event that an environment realizes one prescribed replacement
crossing on its original both-zero-winding height. -/
def detourReplacementCrossingEvent {L : ℕ} [NeZero L]
    {upper lower : List Lattice} (d : UpperContactDetour upper lower)
    (x : Lattice) (n : ℕ) (dir : Fin 4) (sign : ℤ) (i : ℕ) :
    Set (ZeroWindingEnvironment L) :=
  {ω | SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight ω).1.1
    x n dir sign i d.replacement}

/-- Supported adaptive-fibre transportation under genuine planar domination. -/
theorem adaptiveZeroWindingExteriorConditionalLaw_replacement_of_regionSeparatedAbove
    {L : ℕ} [NeZero L] {ι : Type*} {upper lower : List Lattice}
    (d : UpperContactDetour upper lower) {A : Set Lattice}
    (hA : RegionSeparatedAbove d A)
    (summary : ZeroWindingEnvironment L → ι) {x : Lattice} {n : ℕ}
    {dir : Fin 4} {sign : ℤ} {i : ℕ} {ω η : ZeroWindingEnvironment L}
    (hp : SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight ω).1.1
      x n dir sign i upper)
    (hq : SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight ω).1.1
      x n dir sign i lower)
    (hη : η ∈ (adaptiveZeroWindingExteriorConditionalLaw
      summary (fun _ => lowerArcRegion d) ω).support) :
    SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight η).1.1
      x n dir sign i d.replacement := by
  have hrel := sameAdaptiveZeroWindingExterior_of_mem_support hη
  apply selfAvoidingPathCrossingAtStartIndex_replacement_of_regionSeparatedAbove
    d hA hp hq
  intro v hv
  exact (hrel.2 v hv).symm

/-- On every charged adaptive fibre rooted at a state containing the two input
arcs, planar domination makes the replacement crossing certain. -/
theorem adaptiveZeroWindingExteriorConditionalLaw_replacement_eq_one
    {L : ℕ} [NeZero L] {ι : Type*} {upper lower : List Lattice}
    (d : UpperContactDetour upper lower) {A : Set Lattice}
    (hA : RegionSeparatedAbove d A)
    (summary : ZeroWindingEnvironment L → ι) {x : Lattice} {n : ℕ}
    {dir : Fin 4} {sign : ℤ} {i : ℕ} {ω : ZeroWindingEnvironment L}
    (hp : SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight ω).1.1
      x n dir sign i upper)
    (hq : SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight ω).1.1
      x n dir sign i lower) :
    (adaptiveZeroWindingExteriorConditionalLaw
      summary (fun _ => lowerArcRegion d) ω).toMeasure
        (detourReplacementCrossingEvent d x n dir sign i) = 1 := by
  apply (PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete).2
  intro η hη
  exact adaptiveZeroWindingExteriorConditionalLaw_replacement_of_regionSeparatedAbove
    d hA summary hp hq hη

end

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.PlanarRegion
