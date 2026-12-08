import SquareIce.Components.ConditionalOrderedNextPair
import SquareIce.TorusLimit.GeometricHighestPathObstruction

set_option autoImplicit false
set_option warningAsError true

/-!
# Canonical disjoint cells for a truncated ordered-prefix observation

The path observation in `ConditionalOrderedNextPair` does not choose between
multiple geometric representatives of the same crossing.  We select the
existing oriented-minimum self-avoiding representative independently at each
entry of a *fixed, truncated* highest-start prefix.  The terminal search is
not revealed.  Self-avoiding rectangle paths form a finite catalogue, so the
selected cells have exact finite measure-summation formulas, including after
intersection with an arbitrary measurable exterior event.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory Set Topology
open SquareIce Environment Environment.Torus
open scoped Classical

namespace SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit AdaptiveStartSideBlocking OrderedPairDecrement
open SquareIce.TorusLimit.DKKLMPolarExplored

noncomputable section

/-- The existing oriented-minimum path at every entry of a truncated
highest-start prefix.  Unlike the complete-observation selector, this takes
only `HighestStartPrefixFrom`, with no `NoStartAfterPrefix` condition. -/
noncomputable def canonicalPrefixPaths (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) {l : List ℕ}
    (hp : HighestStartPrefixFrom h x n d sign 0 l) : Fin l.length → List Lattice :=
  fun i => canonicalSelfAvoidingPathAtStartIndex h x n d
    (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i)
    (eligibleSelfAvoidingBoxPaths_nonempty_of_hasCrossingAtStartIndex
      (hasCrossingAtStartIndex_get_of_highestStartPrefixFrom hp i))

/-- Each selected path is an actual self-avoiding crossing at its prescribed
start and with the alternating sign required by the prefix. -/
theorem canonicalPrefixPaths_selfAvoiding (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) {l : List ℕ}
    (hp : HighestStartPrefixFrom h x n d sign 0 l) (i : Fin l.length) :
    SelfAvoidingPathCrossingAtStartIndex h x n d
      (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i)
      (canonicalPrefixPaths h x n d sign hp i) := by
  exact canonicalSelfAvoidingPathAtStartIndex_spec h x n d _ _
    (eligibleSelfAvoidingBoxPaths_nonempty_of_hasCrossingAtStartIndex
      (hasCrossingAtStartIndex_get_of_highestStartPrefixFrom hp i))

/-- The selected paths form genuine truncated path data; in particular no
maximal observation or information about the next crossing is included. -/
theorem canonicalPrefixPaths_spec (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) {l : List ℕ}
    (hp : HighestStartPrefixFrom h x n d sign 0 l) :
    HighestStartPrefixPathData h x n d sign l
      (canonicalPrefixPaths h x n d sign hp) := by
  exact ⟨hp, fun i => (canonicalPrefixPaths_selfAvoiding h x n d sign hp i).1⟩

/-- Equality to the selected path family for a truncated prefix.  The
 existential is over a proof of the fixed prefix, not over its length or its
 terminal search. -/
def IsCanonicalPrefixPathFamily (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) (l : List ℕ) (paths : Fin l.length → List Lattice) : Prop :=
  ∃ hp : HighestStartPrefixFrom h x n d sign 0 l,
    paths = canonicalPrefixPaths h x n d sign hp

/-- A canonical path family is unique for each height and fixed prefix. -/
theorem isCanonicalPrefixPathFamily_unique {h : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4} {sign : ℤ} {l : List ℕ} {p q : Fin l.length → List Lattice}
    (hp : IsCanonicalPrefixPathFamily h x n d sign l p)
    (hq : IsCanonicalPrefixPathFamily h x n d sign l q) : p = q := by
  obtain ⟨hp, rfl⟩ := hp
  obtain ⟨hq, rfl⟩ := hq
  rfl

/-- Canonical path-family data are genuine path data for the same prefix. -/
theorem highestStartPrefixPathData_of_isCanonical {h : Lattice → ℤ} {x : Lattice}
    {n : ℕ} {d : Fin 4} {sign : ℤ} {l : List ℕ} {paths : Fin l.length → List Lattice}
    (hc : IsCanonicalPrefixPathFamily h x n d sign l paths) :
    HighestStartPrefixPathData h x n d sign l paths := by
  obtain ⟨hp, rfl⟩ := hc
  exact canonicalPrefixPaths_spec h x n d sign hp

/-- Rectangle locality of the truncated canonical selection. -/
theorem isCanonicalPrefixPathFamily_congr {h g : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ} {l : List ℕ}
    {paths : Fin l.length → List Lattice}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n d → h v = g v) :
    IsCanonicalPrefixPathFamily h x n d sign l paths ↔
      IsCanonicalPrefixPathFamily g x n d sign l paths := by
  have he : ∀ s i, HasCrossingAtStartIndex h x n d s i ↔
      HasCrossingAtStartIndex g x n d s i := hasCrossingAtStartIndex_congr heq
  constructor
  · rintro ⟨hp, rfl⟩
    have hpg : HighestStartPrefixFrom g x n d sign 0 l :=
      (highestStartPrefixFrom_congr he).mp hp
    refine ⟨hpg, ?_⟩
    funext i
    exact canonicalSelfAvoidingPathAtStartIndex_congr heq _ _ _ _
  · rintro ⟨hp, rfl⟩
    have hph : HighestStartPrefixFrom h x n d sign 0 l :=
      (highestStartPrefixFrom_congr he).mpr hp
    refine ⟨hph, ?_⟩
    funext i
    exact canonicalSelfAvoidingPathAtStartIndex_congr
      (fun v hv => (heq v hv).symm) _ _ _ _

/-- The start-only cell for one fixed truncated prefix. -/
def highestStartPrefixEvent (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ)
    (l : List ℕ) : Set Environment :=
  {ω | HighestStartPrefixFrom (normalizedHeight ω) x n d sign 0 l}

/-- The cell that reveals exactly one selected path family on a fixed
truncated prefix. -/
def canonicalPrefixPathEvent (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ)
    (l : List ℕ) (paths : Fin l.length → List Lattice) : Set Environment :=
  {ω | IsCanonicalPrefixPathFamily (normalizedHeight ω) x n d sign l paths}

/-- The start-only truncated-prefix cell is clopen. -/
theorem isClopen_highestStartPrefixEvent (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (l : List ℕ) : IsClopen (highestStartPrefixEvent x n d sign l) := by
  let box := centeredFaceBox x (24 * n)
  let extend (a : box → ℤ) (v : Lattice) := if hv : v ∈ box then a ⟨v, hv⟩ else 0
  let histories : Set (box → ℤ) :=
    {a | HighestStartPrefixFrom (extend a) x n d sign 0 l}
  have hrestrict : Continuous (fun ω : Environment =>
      fun v : box => normalizedHeight ω v) :=
    continuous_pi (fun v => TorusLimit.continuous_normalizedHeight_int v)
  have heq : highestStartPrefixEvent x n d sign l =
      (fun ω : Environment => fun v : box => normalizedHeight ω v) ⁻¹' histories := by
    ext ω
    change (HighestStartPrefixFrom (normalizedHeight ω) x n d sign 0 l ↔
      HighestStartPrefixFrom (extend (fun v : box => normalizedHeight ω v)) x n d sign 0 l)
    apply highestStartPrefixFrom_congr
    apply hasCrossingAtStartIndex_congr
    intro v hv
    have hb : v ∈ box := mem_centeredFaceBox_of_mem_crossingRectangle hv
    simp only [extend, dif_pos hb]
  rw [heq]
  exact (isClopen_discrete histories).preimage hrestrict

/-- Every selected truncated path cell is clopen on actual environments. -/
theorem isClopen_canonicalPrefixPathEvent (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (l : List ℕ) (paths : Fin l.length → List Lattice) :
    IsClopen (canonicalPrefixPathEvent x n d sign l paths) := by
  let box := centeredFaceBox x (24 * n)
  let extend (a : box → ℤ) (v : Lattice) := if hv : v ∈ box then a ⟨v, hv⟩ else 0
  let histories : Set (box → ℤ) :=
    {a | IsCanonicalPrefixPathFamily (extend a) x n d sign l paths}
  have hrestrict : Continuous (fun ω : Environment =>
      fun v : box => normalizedHeight ω v) :=
    continuous_pi (fun v => TorusLimit.continuous_normalizedHeight_int v)
  have heq : canonicalPrefixPathEvent x n d sign l paths =
      (fun ω : Environment => fun v : box => normalizedHeight ω v) ⁻¹' histories := by
    ext ω
    change (IsCanonicalPrefixPathFamily (normalizedHeight ω) x n d sign l paths ↔
      IsCanonicalPrefixPathFamily
        (extend (fun v : box => normalizedHeight ω v)) x n d sign l paths)
    apply isCanonicalPrefixPathFamily_congr
    intro v hv
    have hb : v ∈ box := mem_centeredFaceBox_of_mem_crossingRectangle hv
    simp only [extend, dif_pos hb]
  rw [heq]
  exact (isClopen_discrete histories).preimage hrestrict

/-- Distinct prescribed path families give disjoint selected cells. -/
theorem disjoint_canonicalPrefixPathEvent {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {l : List ℕ} {p q : Fin l.length → List Lattice} (hpq : p ≠ q) :
    Disjoint (canonicalPrefixPathEvent x n d sign l p)
      (canonicalPrefixPathEvent x n d sign l q) := by
  apply Set.disjoint_left.mpr
  intro ω hωp hωq
  exact hpq (isCanonicalPrefixPathFamily_unique hωp hωq)

/-- A finite path family indexed by the entries of a fixed prefix.  Every
path is a nodup list in the finite crossing box. -/
abbrev BoxedPrefixPathFamily (x : Lattice) (n : ℕ) (l : List ℕ) :=
  Fin l.length → {p : List (↥(centeredFaceBox x (24 * n))) // p.Nodup}

/-- Forget the finite-box packaging of a path family. -/
def unboxPrefixPaths {x : Lattice} {n : ℕ} {l : List ℕ}
    (p : BoxedPrefixPathFamily x n l) : Fin l.length → List Lattice :=
  fun i => crossingBoxPathList (p i)

/-- Unboxing is injective. -/
theorem unboxPrefixPaths_injective {x : Lattice} {n : ℕ} {l : List ℕ} :
    Function.Injective (unboxPrefixPaths (x := x) (n := n) (l := l)) := by
  intro p q hpq
  funext i
  apply Subtype.ext
  exact (List.map_injective_iff.mpr Subtype.val_injective) (congrFun hpq i)

/-- The finite-catalogue version of a selected truncated path cell. -/
def boxedCanonicalPrefixPathEvent (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ)
    (l : List ℕ) (p : BoxedPrefixPathFamily x n l) : Set Environment :=
  canonicalPrefixPathEvent x n d sign l (unboxPrefixPaths p)

/-- Different finite path catalogues give disjoint selected cells. -/
theorem disjoint_boxedCanonicalPrefixPathEvent {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {l : List ℕ} {p q : BoxedPrefixPathFamily x n l} (hpq : p ≠ q) :
    Disjoint (boxedCanonicalPrefixPathEvent x n d sign l p)
      (boxedCanonicalPrefixPathEvent x n d sign l q) := by
  apply disjoint_canonicalPrefixPathEvent
  exact fun h => hpq (unboxPrefixPaths_injective h)

/-- Each selected path can be packaged into the finite rectangle catalogue. -/
theorem exists_boxedCanonicalPrefixPathFamily {h : Lattice → ℤ} {x : Lattice}
    {n : ℕ} {d : Fin 4} {sign : ℤ} {l : List ℕ}
    (hp : HighestStartPrefixFrom h x n d sign 0 l) :
    ∃ p : BoxedPrefixPathFamily x n l,
      IsCanonicalPrefixPathFamily h x n d sign l (unboxPrefixPaths p) := by
  let paths := canonicalPrefixPaths h x n d sign hp
  have hspec (i : Fin l.length) : SelfAvoidingPathCrossingAtStartIndex h x n d
      (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i) (paths i) :=
    canonicalPrefixPaths_selfAvoiding h x n d sign hp i
  have hbox (i : Fin l.length) : ∀ v ∈ paths i, v ∈ centeredFaceBox x (24 * n) := by
    intro v hv
    obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩ := (hspec i).1
    exact mem_centeredFaceBox_of_mem_crossingRectangle (hsupp v hv)
  let p : BoxedPrefixPathFamily x n l := fun i =>
    toCrossingBoxPath (paths i) (hbox i) (hspec i).2
  refine ⟨p, hp, ?_⟩
  funext i
  exact crossingBoxPathList_toCrossingBoxPath (paths i) (hbox i) (hspec i).2

/-- The selected finite path cells partition the start-only cell of the fixed
prefix.  No terminal search is present on either side. -/
theorem iUnion_boxedCanonicalPrefixPathEvent (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (l : List ℕ) :
    (⋃ p : BoxedPrefixPathFamily x n l,
      boxedCanonicalPrefixPathEvent x n d sign l p) =
      highestStartPrefixEvent x n d sign l := by
  ext ω
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨p, hp, hpaths⟩
    exact hp
  · intro hp
    obtain ⟨p, hcanon⟩ := exists_boxedCanonicalPrefixPathFamily
      (h := normalizedHeight ω) (x := x) (n := n) (d := d) (sign := sign) hp
    exact ⟨p, hcanon⟩

/-- Exact finite summation after restriction by any measurable event `A` and
any untouched measurable exterior event `E`.  The two restrictions are kept
in their literal positions so this can be applied to the next event and to
its blocker without discarding exterior conditioning. -/
theorem sum_measureReal_inter_boxedCanonicalPrefixPathEvent
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (l : List ℕ)
    (A E : Set Environment) (hA : MeasurableSet A) (hE : MeasurableSet E)
    (μ : Measure Environment) [IsFiniteMeasure μ] :
    (∑ p : BoxedPrefixPathFamily x n l,
      μ.real (A ∩ (boxedCanonicalPrefixPathEvent x n d sign l p ∩ E))) =
      μ.real (A ∩ (highestStartPrefixEvent x n d sign l ∩ E)) := by
  have hdis : Pairwise (Function.onFun Disjoint (fun p : BoxedPrefixPathFamily x n l =>
      A ∩ (boxedCanonicalPrefixPathEvent x n d sign l p ∩ E))) := by
    intro p q hpq
    exact (disjoint_boxedCanonicalPrefixPathEvent
      (x := x) (n := n) (d := d) (sign := sign) hpq).mono
      (fun _ h => h.2.1) (fun _ h => h.2.1)
  have hmeas : ∀ p : BoxedPrefixPathFamily x n l,
      MeasurableSet (A ∩ (boxedCanonicalPrefixPathEvent x n d sign l p ∩ E)) := by
    intro p
    exact hA.inter ((isClopen_canonicalPrefixPathEvent x n d sign l
      (unboxPrefixPaths p)).2.measurableSet.inter hE)
  calc
    _ = μ.real (⋃ p : BoxedPrefixPathFamily x n l,
        A ∩ (boxedCanonicalPrefixPathEvent x n d sign l p ∩ E)) :=
      (measureReal_iUnion_fintype hdis hmeas).symm
    _ = μ.real (A ∩ ((⋃ p : BoxedPrefixPathFamily x n l,
        boxedCanonicalPrefixPathEvent x n d sign l p) ∩ E)) := by
      rw [Set.iUnion_inter, Set.inter_iUnion]
    _ = _ := by rw [iUnion_boxedCanonicalPrefixPathEvent]

/-- The masses of the selected path cells, intersected with an arbitrary
untouched exterior event, sum exactly to the mass of the start-prefix cell
with the same exterior restriction. -/
theorem sum_measureReal_boxedCanonicalPrefixPathEvent_inter
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (l : List ℕ)
    (E : Set Environment) (hE : MeasurableSet E)
    (μ : Measure Environment) [IsFiniteMeasure μ] :
    (∑ p : BoxedPrefixPathFamily x n l,
      μ.real (boxedCanonicalPrefixPathEvent x n d sign l p ∩ E)) =
      μ.real (highestStartPrefixEvent x n d sign l ∩ E) := by
  simpa only [Set.univ_inter] using
    sum_measureReal_inter_boxedCanonicalPrefixPathEvent x n d sign l Set.univ E
      MeasurableSet.univ hE μ

/-- On the full start-only cell of a fixed odd prefix, the positive-start
blocker remains disjoint from the next even ordered event. -/
theorem disjoint_prefixBlock_inter_startPrefix_nextEven
    {x : Lattice} {n : ℕ} {d : Fin 4} {l : List ℕ}
    (j : ℕ) (hl : l.length = 2 * j + 1) (E : Set Environment) :
    Disjoint (highestStartPrefixBlock x n d l ∩
      (highestStartPrefixEvent x n d 1 l ∩ E))
      ({ω | HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * (j + 1))} ∩
        (highestStartPrefixEvent x n d 1 l ∩ E)) := by
  apply Set.disjoint_left.mpr
  intro ω hωB hωN
  exact not_hasOrderedCrossings_next_even_of_allPositiveStartsFrom j hl
    hωB.2.1 hωB.1 hωN.1

/-- The next-event-plus-blocker bound on the entire fixed start-prefix cell,
with an arbitrary exterior event and the same denominator on both sides. -/
theorem measureReal_nextEven_add_prefixBlock_le_startPrefix
    {x : Lattice} {n : ℕ} {d : Fin 4} {l : List ℕ}
    (j : ℕ) (hl : l.length = 2 * j + 1)
    (E : Set Environment) (hE : MeasurableSet E)
    (μ : Measure Environment) [IsFiniteMeasure μ] :
    μ.real ({ω | HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * (j + 1))} ∩
        (highestStartPrefixEvent x n d 1 l ∩ E)) +
      μ.real (highestStartPrefixBlock x n d l ∩
        (highestStartPrefixEvent x n d 1 l ∩ E)) ≤
      μ.real (highestStartPrefixEvent x n d 1 l ∩ E) := by
  let H := highestStartPrefixEvent x n d 1 l
  let B := highestStartPrefixBlock x n d l
  let N := {ω | HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * (j + 1))}
  let O := H ∩ E
  have hNO : N ∩ O ⊆ O := fun _ hω => hω.2
  have hBN : Disjoint (B ∩ O) (N ∩ O) :=
    disjoint_prefixBlock_inter_startPrefix_nextEven j hl E
  have hBres : B ∩ O ⊆ O \ (N ∩ O) := by
    intro ω hω
    exact ⟨hω.2, fun hωN => Set.disjoint_left.mp hBN hω hωN⟩
  have hH : MeasurableSet H :=
    (isClopen_highestStartPrefixEvent x n d 1 l).2.measurableSet
  have hO : MeasurableSet O := hH.inter hE
  have hNcl : IsClopen N := by
    let t : ℝ := 8 * (n : ℝ)
    have hcn : crossingN t = n := by
      norm_num [t, crossingN]
    have hc := isClopen_orderedCrossingEvent x t d 1 (2 * (j + 1))
    have heq : orderedCrossingEvent x t d 1 (2 * (j + 1)) = N := by
      ext ω
      change HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d 1
          (2 * (j + 1)) ↔
        HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * (j + 1))
      rw [hcn]
    rw [← heq]
    exact hc
  have haccounting := measureReal_odd_inter_eq_next_add_residual μ O (N ∩ O) Set.univ
    hNO hO (hNcl.2.measurableSet.inter hO) MeasurableSet.univ
  simp only [Set.inter_univ] at haccounting
  have hblock := measureReal_mono hBres (measure_ne_top μ (O \ (N ∩ O)))
  change μ.real (N ∩ O) + μ.real (B ∩ O) ≤ μ.real O
  linarith

/-- Sum the next-event and blocker bounds over the canonical disjoint finite
path refinement.  This is the missing summation form of the preceding
fixed-path ratio bound; it does not assert a positive blocker lower bound. -/
theorem sum_measureReal_nextEven_add_prefixBlock_le_startPrefix
    {x : Lattice} {n : ℕ} {d : Fin 4} {l : List ℕ}
    (j : ℕ) (hl : l.length = 2 * j + 1)
    (E : Set Environment) (hE : MeasurableSet E)
    (μ : Measure Environment) [IsFiniteMeasure μ] :
    (∑ p : BoxedPrefixPathFamily x n l,
      μ.real ({ω | HasOrderedCrossings (normalizedHeight ω) x n d 1
          (2 * (j + 1))} ∩
        (boxedCanonicalPrefixPathEvent x n d 1 l p ∩ E))) +
      (∑ p : BoxedPrefixPathFamily x n l,
        μ.real (highestStartPrefixBlock x n d l ∩
          (boxedCanonicalPrefixPathEvent x n d 1 l p ∩ E))) ≤
      μ.real (highestStartPrefixEvent x n d 1 l ∩ E) := by
  let N := {ω | HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * (j + 1))}
  let B := highestStartPrefixBlock x n d l
  have hNcl : IsClopen N := by
    let t : ℝ := 8 * (n : ℝ)
    have hcn : crossingN t = n := by
      norm_num [t, crossingN]
    have hc := isClopen_orderedCrossingEvent x t d 1 (2 * (j + 1))
    have heq : orderedCrossingEvent x t d 1 (2 * (j + 1)) = N := by
      ext ω
      change HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d 1
          (2 * (j + 1)) ↔
        HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * (j + 1))
      rw [hcn]
    rw [← heq]
    exact hc
  have hB : MeasurableSet B :=
    (isClopen_highestStartPrefixBlock x n d l).2.measurableSet
  rw [sum_measureReal_inter_boxedCanonicalPrefixPathEvent x n d 1 l N E
      hNcl.2.measurableSet hE μ,
    sum_measureReal_inter_boxedCanonicalPrefixPathEvent x n d 1 l B E hB hE μ]
  exact measureReal_nextEven_add_prefixBlock_le_startPrefix j hl E hE μ

/-- Positive-denominator conditional form of the canonical summation bound.
The denominator is exactly the fixed start-prefix cell intersected with the
untouched exterior event. -/
theorem sum_measureReal_nextEven_ratio_add_prefixBlock_ratio_le_one
    {x : Lattice} {n : ℕ} {d : Fin 4} {l : List ℕ}
    (j : ℕ) (hl : l.length = 2 * j + 1)
    (E : Set Environment) (hE : MeasurableSet E)
    (μ : Measure Environment) [IsFiniteMeasure μ]
    (hden : 0 < μ.real (highestStartPrefixEvent x n d 1 l ∩ E)) :
    (∑ p : BoxedPrefixPathFamily x n l,
      μ.real ({ω | HasOrderedCrossings (normalizedHeight ω) x n d 1
          (2 * (j + 1))} ∩
        (boxedCanonicalPrefixPathEvent x n d 1 l p ∩ E))) /
        μ.real (highestStartPrefixEvent x n d 1 l ∩ E) +
      (∑ p : BoxedPrefixPathFamily x n l,
        μ.real (highestStartPrefixBlock x n d l ∩
          (boxedCanonicalPrefixPathEvent x n d 1 l p ∩ E))) /
        μ.real (highestStartPrefixEvent x n d 1 l ∩ E) ≤ 1 := by
  have hsum := sum_measureReal_nextEven_add_prefixBlock_le_startPrefix
    (x := x) (n := n) (d := d) j hl E hE μ
  rw [← add_div, div_le_iff₀ hden]
  simpa using hsum

end
end SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement
