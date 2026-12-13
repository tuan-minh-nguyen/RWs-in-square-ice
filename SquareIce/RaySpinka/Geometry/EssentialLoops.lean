import Mathlib.Probability.Process.Filtration
import SquareIce.RaySpinka.Finite.Reflection

set_option maxHeartbeats 200000

/-!
# Essential-loop histories and the first inside loop

This file adds the labels used in Ray--Spinka's essential-loop indexing to the
literal finite colouring exploration.  A trace lists enclosed domains from the
outside inwards.  For a test box `B`, `insideCount` is `N`, `outsideCount` is
`M - N`, and `firstInsideIndex?` records the first loop contained in `B`.
For nested traces its value, when present, is exactly `M - N`; consequently it
is also the length parameter of the corrected zero-height return walk.

The probability part uses the actual finite extension fibers and their sign-
flipping reflection.  A reflection-invariant nested trace is an observable
independent of the next essential-loop increment.  This is an exact finite
conditional law, with a separate measurable prefix filtration.  Constructing
the next *outermost* essential loop, proving its exploration history invariant
under reflection, and proving loop-count tails remain geometric/statistical
inputs.  No mod-6 loop is asserted to exist, and `firstInsideIndex? = none` is
not confused with the `outermostLoop? = none` failure sentinel.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Location of an explored loop relative to the fixed test box. -/
inductive LoopPosition where
  | outside
  | inside
  deriving DecidableEq, Repr

/-- The Boolean inside test used for counting. -/
def insideTest {X : Type*} (B D : Finset X) : Bool := decide (D ⊆ B)

/-- The explicit outside/inside label of one loop. -/
def loopPosition {X : Type*} (B D : Finset X) : LoopPosition :=
  if D ⊆ B then .inside else .outside

@[simp] lemma loopPosition_of_subset {X : Type*} {B D : Finset X}
    (h : D ⊆ B) : loopPosition B D = .inside := by simp [loopPosition, h]

@[simp] lemma loopPosition_of_not_subset {X : Type*} {B D : Finset X}
    (h : ¬ D ⊆ B) : loopPosition B D = .outside := by simp [loopPosition, h]

/-- Labels in exploration order, from the outside towards the target. -/
def loopPositions {X : Type*} (B : Finset X) (L : List (Finset X)) :
    List LoopPosition := L.map (loopPosition B)

/-- `N`: the number of explored essential loops contained in the test box. -/
def insideCount {X : Type*} (B : Finset X) (L : List (Finset X)) : ℕ :=
  L.countP (insideTest B)

/-- The raw count of loops carrying the outside label. -/
def rawOutsideCount {X : Type*} (B : Finset X) (L : List (Finset X)) : ℕ :=
  L.countP (fun D => decide ¬ insideTest B D = true)

/-- `N' = M - N`, as in the corrected indexing before the return calculation. -/
def outsideCount {X : Type*} (B : Finset X) (L : List (Finset X)) : ℕ :=
  L.length - insideCount B L

lemma insideCount_le_length {X : Type*} (B : Finset X) (L : List (Finset X)) :
    insideCount B L ≤ L.length := List.countP_le_length

lemma length_eq_inside_add_rawOutside {X : Type*} (B : Finset X)
    (L : List (Finset X)) :
    L.length = insideCount B L + rawOutsideCount B L :=
  List.length_eq_countP_add_countP (insideTest B)

lemma outsideCount_eq_rawOutsideCount {X : Type*} (B : Finset X)
    (L : List (Finset X)) :
    outsideCount B L = rawOutsideCount B L := by
  have h := length_eq_inside_add_rawOutside B L
  unfold outsideCount
  omega

/-- Partial first-inside index.  `none` means that this finite trace contains
no inside loop; existence of a later/mod-6 loop is a separate geometric gate. -/
def firstInsideIndex? {X : Type*} (B : Finset X) : List (Finset X) → Option ℕ
  | [] => none
  | D :: L => if D ⊆ B then some 0 else (firstInsideIndex? B L).map Nat.succ

lemma firstInsideIndex?_eq_none_iff {X : Type*} (B : Finset X)
    (L : List (Finset X)) :
    firstInsideIndex? B L = none ↔ ∀ D ∈ L, ¬ D ⊆ B := by
  induction L with
  | nil => simp [firstInsideIndex?]
  | cons D L ih =>
      by_cases hD : D ⊆ B <;>
        simp [firstInsideIndex?, hD, ih]

lemma firstInsideIndex?_some_lt {X : Type*} {B : Finset X}
    {L : List (Finset X)} {i : ℕ} (hi : firstInsideIndex? B L = some i) :
    i < L.length := by
  induction L generalizing i with
  | nil => simp [firstInsideIndex?] at hi
  | cons D L ih =>
      by_cases hD : D ⊆ B
      · simp [firstInsideIndex?, hD] at hi
        subst i
        simp
      · simp [firstInsideIndex?, hD, Option.map_eq_some_iff] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        have := ih hj
        simp only [List.length_cons]
        omega

/-- The located first-inside loop is genuinely inside, and all preceding loop
positions are outside.  The index is an actual list index, not just a count. -/
lemma firstInsideIndex?_some_spec {X : Type*} {B : Finset X}
    {L : List (Finset X)} {i : ℕ} (hi : firstInsideIndex? B L = some i) :
    ∃ D, L[i]? = some D ∧ D ⊆ B ∧ ∀ E ∈ L.take i, ¬ E ⊆ B := by
  induction L generalizing i with
  | nil => simp [firstInsideIndex?] at hi
  | cons D L ih =>
      by_cases hD : D ⊆ B
      · simp [firstInsideIndex?, hD] at hi
        subst i
        exact ⟨D, by simp, hD, by simp⟩
      · simp [firstInsideIndex?, hD, Option.map_eq_some_iff] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        obtain ⟨E, hget, hin, hbefore⟩ := ih hj
        refine ⟨E, by simpa using hget, hin, ?_⟩
        intro F hF
        simp only [List.take_succ_cons, List.mem_cons] at hF
        rcases hF with rfl | hF
        · exact hD
        · exact hbefore F hF

/-- Strong ordered nesting: every later enclosed domain is contained in every
earlier one.  This is the deterministic shape of the source exploration. -/
def NestedDomainChain {X : Type*} : List (Finset X) → Prop
  | [] => True
  | D :: L => (∀ E ∈ L, E ⊆ D) ∧ NestedDomainChain L

lemma NestedDomainChain.tail {X : Type*} {D : Finset X} {L : List (Finset X)}
    (h : NestedDomainChain (D :: L)) : NestedDomainChain L := h.2

lemma NestedDomainChain.subset_of_mem_tail {X : Type*} {D E : Finset X}
    {L : List (Finset X)} (h : NestedDomainChain (D :: L)) (hE : E ∈ L) :
    E ⊆ D := h.1 E hE

lemma NestedDomainChain.take {X : Type*} (n : ℕ) {L : List (Finset X)}
    (h : NestedDomainChain L) : NestedDomainChain (L.take n) := by
  induction L generalizing n with
  | nil => simp [NestedDomainChain]
  | cons D L ih =>
      cases n with
      | zero => simp [NestedDomainChain]
      | succ n =>
          simp only [List.take_succ_cons, NestedDomainChain]
          refine ⟨?_, ih n h.tail⟩
          intro E hE
          exact h.subset_of_mem_tail (List.mem_of_mem_take hE)

lemma insideCount_eq_length_of_mem {X : Type*} {B : Finset X}
    {L : List (Finset X)} (h : ∀ D ∈ L, D ⊆ B) :
    insideCount B L = L.length := by
  apply List.countP_eq_length.mpr
  intro D hD
  exact decide_eq_true (h D hD)

lemma NestedDomainChain.insideCount_cons_of_head {X : Type*} {B D : Finset X}
    {L : List (Finset X)} (hn : NestedDomainChain (D :: L)) (hD : D ⊆ B) :
    insideCount B (D :: L) = (D :: L).length := by
  apply insideCount_eq_length_of_mem
  intro E hE
  simp only [List.mem_cons] at hE
  rcases hE with rfl | hE
  · exact hD
  · exact (hn.subset_of_mem_tail hE).trans hD

/-- Exact nested count split: the first inside index and the inside count sum
to the total number `M` of explored essential loops. -/
theorem insideCount_add_firstInsideIndex {X : Type*} {B : Finset X}
    {L : List (Finset X)} {i : ℕ} (hn : NestedDomainChain L)
    (hi : firstInsideIndex? B L = some i) :
    insideCount B L + i = L.length := by
  induction L generalizing i with
  | nil => simp [firstInsideIndex?] at hi
  | cons D L ih =>
      by_cases hD : D ⊆ B
      · simp [firstInsideIndex?, hD] at hi
        subst i
        simp [hn.insideCount_cons_of_head hD]
      · simp [firstInsideIndex?, hD, Option.map_eq_some_iff] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        have hcount := ih hn.tail hj
        have htest : insideTest B D = false := decide_eq_false hD
        simp only [insideCount, List.countP_cons, htest, Bool.false_eq_true,
          ↓reduceIte] at *
        simp only [List.length_cons] at *
        omega

/-- If no inside loop has been discovered then `N = 0` and `N' = M`. -/
theorem insideCount_eq_zero_of_firstInsideIndex_none {X : Type*} {B : Finset X}
    {L : List (Finset X)} (hi : firstInsideIndex? B L = none) :
    insideCount B L = 0 := by
  apply List.countP_eq_zero.mpr
  intro D hD
  have hnot := (firstInsideIndex?_eq_none_iff B L).mp hi D hD
  simp [insideTest, hnot]

theorem outsideCount_eq_length_of_firstInsideIndex_none {X : Type*}
    {B : Finset X} {L : List (Finset X)}
    (hi : firstInsideIndex? B L = none) : outsideCount B L = L.length := by
  simp [outsideCount, insideCount_eq_zero_of_firstInsideIndex_none hi]

/-- The corrected source indexing: the outside-loop count `N' = M - N` is the
actual first-inside index, not an off-by-one successor. -/
theorem outsideCount_eq_firstInsideIndex {X : Type*} {B : Finset X}
    {L : List (Finset X)} {i : ℕ} (hn : NestedDomainChain L)
    (hi : firstInsideIndex? B L = some i) : outsideCount B L = i := by
  have h := insideCount_add_firstInsideIndex hn hi
  unfold outsideCount
  omega

/-- The random-walk correction is applied to the proved outside-loop count. -/
def essentialReturnWalkLength {X : Type*} (B : Finset X)
    (L : List (Finset X)) : ℕ := zeroHeightWalkLength (outsideCount B L)

theorem essentialReturnWalkLength_eq_of_firstInsideIndex {X : Type*}
    {B : Finset X} {L : List (Finset X)} {i : ℕ} (hn : NestedDomainChain L)
    (hi : firstInsideIndex? B L = some i) :
    essentialReturnWalkLength B L = i + 1 + if Even i then 1 else 0 := by
  rw [essentialReturnWalkLength, outsideCount_eq_firstInsideIndex hn hi,
    zeroHeightWalkLength]

/-- Monotone lattice boxes give a concrete source of nested test domains. -/
lemma vertexBox_subset_vertexBox (v : ℤ × ℤ) {r s : ℕ} (hrs : r ≤ s) :
    vertexBox v r ⊆ vertexBox v s := by
  intro z hz
  have hrsZ : (r : ℤ) ≤ (s : ℤ) := by exact_mod_cast hrs
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hz ⊢
  omega

lemma nestedDomainChain_pair {X : Type*} {D E : Finset X} (h : E ⊆ D) :
    NestedDomainChain [D, E] := by
  refine ⟨?_, ⟨by simp, trivial⟩⟩
  simpa using h

lemma not_vertexBox_subset_of_lt (v : ℤ × ℤ) {r s : ℕ} (hrs : r < s) :
    ¬ vertexBox v s ⊆ vertexBox v r := by
  intro hsub
  have hs0 : (0 : ℤ) ≤ (s : ℤ) := by positivity
  have hm : (v.1 + (s : ℤ), v.2) ∈ vertexBox v s := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
    omega
  have hm' := hsub hm
  have hrsZ : (r : ℤ) < (s : ℤ) := by exact_mod_cast hrs
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hm'
  omega

/-- The actual enclosed dyadic exponent of a literal dyadic vertex box is its
exponent.  The upper bound uses a concrete point in the next larger box. -/
lemma enclosedDyadicExponent_vertexBox_pow (v : ℤ × ℤ) (k : ℕ) :
    enclosedDyadicExponent (vertexBox v (2 ^ k)) v = k := by
  unfold enclosedDyadicExponent
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · exact enclosed_dyadic_exponent_le_card (D := vertexBox v (2 ^ k))
      (v := v) (s := k) subset_rfl
  · intro _hk
    exact subset_rfl
  · intro n hkn _hncard hsub
    exact not_vertexBox_subset_of_lt v
      (Nat.pow_lt_pow_right (by omega) hkn) hsub

/-- A small literal nested lattice trace validates the source indexing: the
radius-two loop is outside the radius-one test box, and the first inside loop
has index one. -/
def indexingExampleTrace : List (Finset (ℤ × ℤ)) :=
  [vertexBox 0 (2 ^ 2), vertexBox 0 (2 ^ 1), vertexBox 0 (2 ^ 0)]

def indexingExampleBox : Finset (ℤ × ℤ) := vertexBox 0 (2 ^ 1)

lemma indexingExample_nested : NestedDomainChain indexingExampleTrace := by
  refine ⟨?_, nestedDomainChain_pair (vertexBox_subset_vertexBox 0 (by omega))⟩
  intro E hE
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl
  · exact vertexBox_subset_vertexBox 0 (by omega)
  · exact vertexBox_subset_vertexBox 0 (by omega)

lemma indexingExample_firstInside :
    firstInsideIndex? indexingExampleBox indexingExampleTrace = some 1 := by
  have hnot : ¬ vertexBox (0 : ℤ × ℤ) (2 ^ 2) ⊆ vertexBox 0 (2 ^ 1) := by
    exact not_vertexBox_subset_of_lt 0 (Nat.pow_lt_pow_right (by omega) (by omega))
  norm_num at hnot
  simp [indexingExampleBox, indexingExampleTrace, firstInsideIndex?, hnot]

/-- Exact worked count and corrected return length for the literal trace:
`M = 3`, `N = 2`, `N' = 1`, hence `N'' = 2`. -/
theorem indexingExample_count_and_return :
    insideCount indexingExampleBox indexingExampleTrace = 2 ∧
      outsideCount indexingExampleBox indexingExampleTrace = 1 ∧
      essentialReturnWalkLength indexingExampleBox indexingExampleTrace = 2 := by
  have hi := indexingExample_firstInside
  have hcount := insideCount_add_firstInsideIndex indexingExample_nested hi
  have hout := outsideCount_eq_firstInsideIndex indexingExample_nested hi
  have hwalk := essentialReturnWalkLength_eq_of_firstInsideIndex
    indexingExample_nested hi
  have hlen : indexingExampleTrace.length = 3 := rfl
  refine ⟨by omega, hout, ?_⟩
  rw [hwalk]
  norm_num

/-- An essential loop has a certified separating circuit and an exact integer
height.  Its parent-to-child increment is constrained separately below. -/
structure EssentialLoopDatum (h : ℤ × ℤ → ℤ) (v : ℤ × ℤ) where
  certificate : CertifiedLevelLoop h v 2
  height : ℤ
  exact_level : ∀ z ∈ certificate.circuit, h z = height

/-- The source's `|H_{m+1}-H_m| = 2` relation, together with inward nesting. -/
def EssentialLoopStep {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (parent child : EssentialLoopDatum h v) : Prop :=
  |child.height - parent.height| = 2 ∧
    child.certificate.enclosed ⊆ parent.certificate.enclosed

/-- Geometric part of an essential trace used by the inside/outside labels. -/
def essentialDomains {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (L : List (EssentialLoopDatum h v)) : List (Finset (ℤ × ℤ)) :=
  L.map fun γ => γ.certificate.enclosed

/-- The increment sign carried by an exact two-step essential-loop transition. -/
def essentialIncrementSign {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (parent child : EssentialLoopDatum h v) : Bool :=
  decide (0 < child.height - parent.height)

lemma essentialIncrementSign_value {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {parent child : EssentialLoopDatum h v} (hstep : EssentialLoopStep parent child) :
    (if essentialIncrementSign parent child then
        child.height - parent.height = 2 else child.height - parent.height = -2) := by
  by_cases hpos : 0 < child.height - parent.height
  · have hdiff : child.height - parent.height = 2 := by
      have habs := hstep.1
      rw [abs_of_pos hpos] at habs
      exact habs
    have hpos' : parent.height < child.height := by omega
    simpa [essentialIncrementSign, hpos'] using hdiff
  · have hne : child.height - parent.height ≠ 0 := by
      intro hz
      have habs := hstep.1
      rw [hz, abs_zero] at habs
      norm_num at habs
    have hneg : child.height - parent.height < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpos) hne
    have hdiff : child.height - parent.height = -2 := by
      have habs := hstep.1
      rw [abs_of_neg hneg] at habs
      linarith
    have hpos' : ¬ parent.height < child.height := by omega
    simpa [essentialIncrementSign, hpos'] using hdiff

/-- A finite explored history consists only of the revealed nested geometry.
Its inside/outside labels and first-inside index are derived, never sampled as
independent external flags. -/
@[ext] structure EssentialHistory (B : Finset (ℤ × ℤ)) where
  domains : List (Finset (ℤ × ℤ))
  nested : NestedDomainChain domains

attribute [simp] EssentialHistory.nested

/-- Forget the proof field when computing loop statistics. -/
@[simp] def EssentialHistory.insideCount {B : Finset (ℤ × ℤ)}
    (H : EssentialHistory B) : ℕ := _root_.SquareIce.RaySpinka.insideCount B H.domains

@[simp] def EssentialHistory.outsideCount {B : Finset (ℤ × ℤ)}
    (H : EssentialHistory B) : ℕ := _root_.SquareIce.RaySpinka.outsideCount B H.domains

@[simp] def EssentialHistory.firstInsideIndex? {B : Finset (ℤ × ℤ)}
    (H : EssentialHistory B) : Option ℕ :=
  _root_.SquareIce.RaySpinka.firstInsideIndex? B H.domains

/-- Prefix of an explored history; this is the information available at a
finite stage of the nested exploration. -/
def EssentialHistory.prefix {B : Finset (ℤ × ℤ)} (n : ℕ)
    (H : EssentialHistory B) : EssentialHistory B where
  domains := H.domains.take n
  nested := H.nested.take n

@[simp] lemma EssentialHistory.prefix_domains {B : Finset (ℤ × ℤ)} (n : ℕ)
    (H : EssentialHistory B) : (H.prefix n).domains = H.domains.take n := rfl

lemma EssentialHistory.prefix_prefix {B : Finset (ℤ × ℤ)} {n m : ℕ}
    (hnm : n ≤ m) (H : EssentialHistory B) :
    (H.prefix m).prefix n = H.prefix n := by
  apply EssentialHistory.ext
  simp [List.take_take, Nat.min_eq_left hnm]

/-- Sign reflection together with a genuinely revealed nested trace.  The
`trace_reflect` field is the precise remaining geometric selection gate: the
outermost-loop construction must make this full history reflection-invariant. -/
structure EssentialExplorationSign {V K : Type*} [Fintype V] [Fintype K]
    (M : FiniteColoringModel V) (ι : K → V) (B : Finset (ℤ × ℤ))
    extends ExplorationSign M ι where
  trace : Coloring M → List (Finset (ℤ × ℤ))
  trace_nested : ∀ c, NestedDomainChain (trace c)
  trace_reflect : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
    trace (reflect f c).1 = trace c.1

/-- A genuine `±2` path-height increment is exactly the Boolean value carried
by the already-verified path reflection. -/
lemma pathHeightSign_two_unit {V : Type*} [Fintype V]
    {M : FiniteColoringModel V} (c : Coloring M) (v : V) (p : List V)
    (habs : |pathHeightFrom c.1 v p| = 2) :
    (if pathHeightSign v p c then pathHeightFrom c.1 v p = 2
      else pathHeightFrom c.1 v p = -2) := by
  by_cases hpos : 0 < pathHeightFrom c.1 v p
  · have hval : pathHeightFrom c.1 v p = 2 := by
      rw [abs_of_pos hpos] at habs
      exact habs
    simpa [pathHeightSign, hpos] using hval
  · have hne : pathHeightFrom c.1 v p ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at habs
      norm_num at habs
    have hneg : pathHeightFrom c.1 v p < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
    have hval : pathHeightFrom c.1 v p = -2 := by
      rw [abs_of_neg hneg] at habs
      linarith
    simpa [pathHeightSign, hpos] using hval

/-- Package the literal region/path reflection as an essential exploration.
The hypothesis `hincrement` is deliberately stronger than nonzero: it says
that the reflected quantity really is an essential two-unit height increment.
The separate trace fields are the remaining outermost-loop selection gate. -/
def regionEssentialExplorationSign {V K : Type*} [Fintype V] [Fintype K]
    (M : FiniteColoringModel V) (R : Finset V) (ι : K → V)
    (B : Finset (ℤ × ℤ)) (v : V) (p : List V)
    (hcompatible : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      ReflectionCompatible M R c.1)
    (houtside : ∀ k, ι k ∉ R) (hp : AdjacentFrom M v p)
    (hinside : ∀ x ∈ v :: p, x ∈ R)
    (hincrement : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      |pathHeightFrom c.1.1 v p| = 2)
    (trace : Coloring M → List (Finset (ℤ × ℤ)))
    (trace_nested : ∀ c, NestedDomainChain (trace c))
    (trace_reflect : ∀ (f : FeasiblePattern M ι) (c : Extension M ι f.1),
      trace ((regionReflection M R ι f (hcompatible f) houtside c)).1 = trace c.1) :
    EssentialExplorationSign M ι B where
  toExplorationSign := regionHeightExplorationSign M R ι v p hcompatible houtside
    hp hinside (fun f c => by
      have habs := hincrement f c
      intro hz
      rw [hz, abs_zero] at habs
      norm_num at habs)
  trace := trace
  trace_nested := trace_nested
  trace_reflect := trace_reflect

namespace EssentialExplorationSign

variable {V K : Type*} [Fintype V] [Fintype K]
variable {M : FiniteColoringModel V} {ι : K → V} {B : Finset (ℤ × ℤ)}

/-- Full explored history attached to the actual finite colouring. -/
def history (E : EssentialExplorationSign M ι B) (c : Coloring M) :
    EssentialHistory B where
  domains := E.trace c
  nested := E.trace_nested c

/-- Explored prefix at stage `n`. -/
def historyPrefix (E : EssentialExplorationSign M ι B) (n : ℕ)
    (c : Coloring M) : EssentialHistory B := (E.history c).prefix n

@[simp] lemma history_trace (E : EssentialExplorationSign M ι B)
    (c : Coloring M) : (E.history c).domains = E.trace c := rfl

@[simp] lemma historyPrefix_domains (E : EssentialExplorationSign M ι B)
    (n : ℕ) (c : Coloring M) :
    (E.historyPrefix n c).domains = (E.trace c).take n := rfl

lemma history_reflect (E : EssentialExplorationSign M ι B)
    (f : FeasiblePattern M ι) (c : Extension M ι f.1) :
    E.history (E.reflect f c).1 = E.history c.1 := by
  apply EssentialHistory.ext
  exact E.trace_reflect f c

/-- Exact conditional factorization on an explored extension fiber.  The
observable `G` may read all inside/outside labels, `N`, `N'`, the first inside
loop and its index.  The essential increment remains fair. -/
theorem fiber_sum_history_mul_sign (E : EssentialExplorationSign M ι B)
    (f : FeasiblePattern M ι) (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    (∑ c : Extension M ι f.1, G (E.history c.1) * F (E.sign c.1)) =
      ((F false + F true) / 2) * ∑ c : Extension M ι f.1, G (E.history c.1) := by
  letI : Nonempty (Extension M ι f.1) := f.2
  let A := ∑ c : Extension M ι f.1, G (E.history c.1) * F (E.sign c.1)
  let A' := ∑ c : Extension M ι f.1, G (E.history c.1) * F (!(E.sign c.1))
  have hAA' : A = A' := by
    have h := Fintype.sum_equiv (E.reflect f)
      (fun c : Extension M ι f.1 =>
        G (E.history (E.reflect f c).1) * F (E.sign (E.reflect f c).1))
      (fun c : Extension M ι f.1 => G (E.history c.1) * F (E.sign c.1))
      (fun _ => rfl)
    simp only [E.history_reflect, E.sign_reflect] at h
    exact h.symm
  have hpoint (b : Bool) : F b + F (!b) = F false + F true := by
    cases b <;> simp [add_comm]
  have hadd : A + A' =
      (F false + F true) * ∑ c : Extension M ι f.1, G (E.history c.1) := by
    dsimp [A, A']
    rw [← Finset.sum_add_distrib]
    calc
      (∑ c : Extension M ι f.1,
          (G (E.history c.1) * F (E.sign c.1) +
            G (E.history c.1) * F (!(E.sign c.1)))) =
          ∑ _c : Extension M ι f.1,
            G (E.history _c.1) * (F false + F true) := by
              apply Finset.sum_congr rfl
              intro c _hc
              rw [← mul_add, hpoint]
      _ = _ := by
        simpa [mul_comm] using (Finset.sum_mul Finset.univ
          (fun c : Extension M ι f.1 => G (E.history c.1)) (F false + F true)).symm
  dsimp [A] at hAA' ⊢
  nlinarith

/-- Normalized form of `fiber_sum_history_mul_sign`: the conditional sign law
is fair after multiplying by any real observable of the explored history. -/
theorem fiber_expect_history_mul_sign (E : EssentialExplorationSign M ι B)
    (f : FeasiblePattern M ι) (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    (𝔼 c : Extension M ι f.1, G (E.history c.1) * F (E.sign c.1)) =
      (𝔼 c : Extension M ι f.1, G (E.history c.1)) * ((F false + F true) / 2) := by
  letI : Nonempty (Extension M ι f.1) := f.2
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    E.fiber_sum_history_mul_sign f G F]
  have hcard : (Fintype.card (Extension M ι f.1) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr f.2).ne'
  field_simp

/-- The actual resampling-PMF version of the conditional essential-loop law. -/
theorem fiber_resampling_expect_history_mul_sign
    (E : EssentialExplorationSign M ι B) (f : FeasiblePattern M ι)
    (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    Coupling.expect (fiberResamplingLaw M ι f)
        (fun c => G (E.history c) * F (E.sign c)) =
      Coupling.expect (fiberResamplingLaw M ι f) (fun c => G (E.history c)) *
        ((F false + F true) / 2) := by
  letI : Nonempty (Extension M ι f.1) := f.2
  have hprod := Coupling.expect_comp_of_map
    (PMF.uniformOfFintype (Extension M ι f.1)) (fiberResamplingLaw M ι f)
    (fun e : Extension M ι f.1 => (e.1 : Coloring M)) (by rfl)
    (fun c => G (E.history c) * F (E.sign c))
  have hhist := Coupling.expect_comp_of_map
    (PMF.uniformOfFintype (Extension M ι f.1)) (fiberResamplingLaw M ι f)
    (fun e : Extension M ι f.1 => (e.1 : Coloring M)) (by rfl)
    (fun c => G (E.history c))
  rw [← hprod, ← hhist, expect_uniformOfFintype, expect_uniformOfFintype]
  exact E.fiber_expect_history_mul_sign f G F

/-- Prefix-generated filtration on the finite colouring sample space.  This is
adapted from the public finite-marked-ball comap pattern; the observable here
is the actual nested exploration prefix, not an abstract matrix/flag. -/
def explorationFiltration (E : EssentialExplorationSign M ι B) :
    Filtration ℕ (⊤ : MeasurableSpace (Coloring M)) where
  seq n := MeasurableSpace.comap (E.historyPrefix n) ⊤
  mono' n _m hnm := MeasurableSpace.comap_le_comap_of_eq_comp
    (EssentialHistory.prefix n)
    (fun _s _hs => MeasurableSpace.measurableSet_top)
    (funext fun c => ((E.history c).prefix_prefix hnm).symm)
  le' _ := le_top

lemma measurable_historyPrefix (E : EssentialExplorationSign M ι B) (n : ℕ) :
    @Measurable (Coloring M) (EssentialHistory B)
      (E.explorationFiltration n) ⊤ (E.historyPrefix n) :=
  fun _s hs => ⟨_s, hs, rfl⟩

/-- The first-inside index discovered by stage `n` is filtration-measurable.
`none` here means `not yet in this prefix`, not global loop-discovery failure. -/
theorem measurable_firstInsideIndex_prefix (E : EssentialExplorationSign M ι B)
    (n : ℕ) :
    @Measurable (Coloring M) (Option ℕ) (E.explorationFiltration n) ⊤
      (fun c => (E.historyPrefix n c).firstInsideIndex?) := by
  intro s _hs
  change MeasurableSet[E.explorationFiltration n] (E.historyPrefix n ⁻¹'
    ((fun H : EssentialHistory B => H.firstInsideIndex?) ⁻¹' s))
  exact E.measurable_historyPrefix n MeasurableSpace.measurableSet_top

/-- Likewise all outside/inside labels revealed by stage `n` are adapted. -/
theorem measurable_loopPositions_prefix (E : EssentialExplorationSign M ι B)
    (n : ℕ) :
    @Measurable (Coloring M) (List LoopPosition) (E.explorationFiltration n) ⊤
      (fun c => loopPositions B (E.historyPrefix n c).domains) := by
  intro s _hs
  change MeasurableSet[E.explorationFiltration n] (E.historyPrefix n ⁻¹'
    ((fun H : EssentialHistory B => loopPositions B H.domains) ⁻¹' s))
  exact E.measurable_historyPrefix n MeasurableSpace.measurableSet_top

end EssentialExplorationSign

end
end SquareIce.RaySpinka
