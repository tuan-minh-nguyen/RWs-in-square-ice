import SquareIce.Components.ConditionalOrderedFirstPair
import SquareIce.TorusLimit.AdaptiveStartSideBlocking

set_option autoImplicit false
set_option warningAsError true

/-!
# Truncated highest-start observations and the next ordered pair

The existing `HighestOrderedExploration` module exposes a complete maximal
observation.  Conditioning on that complete observation already decides all
future stages.  Here we expose only a fixed finite prefix, together with its
actual signed paths.  A next crossing exists exactly when this prefix has a
one-entry highest-start extension.  In particular, after an odd positive-start
prefix, the new entry is the next negative crossing of the successive-pair
argument.  No probability decrement or conditional finite-energy statement is
assumed.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory Set Topology
open SquareIce Environment Environment.Torus
open scoped Classical

namespace SquareIce.CrossingFirstMoment.OrderedNextPair

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit AdaptiveStartSideBlocking OrderedPairDecrement

noncomputable section

/-- Two greedy highest-start prefixes of the same length are equal.  Unlike
`isHighestStartExploration_unique`, this does not reveal or compare their
terminal searches. -/
theorem highestStartPrefixFrom_unique_of_length_eq
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {lower : ℕ} {l₁ l₂ : List ℕ}
    (h₁ : HighestStartPrefixFrom h x n d sign lower l₁)
    (h₂ : HighestStartPrefixFrom h x n d sign lower l₂)
    (hlen : l₁.length = l₂.length) : l₁ = l₂ := by
  induction l₁ generalizing l₂ sign lower with
  | nil =>
      exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons a as ih =>
      cases l₂ with
      | nil => simp at hlen
      | cons b bs =>
          simp only [HighestStartPrefixFrom] at h₁ h₂
          have hab : a = b := by
            by_cases hab : a < b
            · exact (h₂.2.2.2.1 a h₁.1 hab h₁.2.2.1).elim
            by_cases hba : b < a
            · exact (h₁.2.2.2.1 b h₂.1 hba h₂.2.2.1).elim
            omega
          subst b
          congr
          exact ih h₁.2.2.2.2 h₂.2.2.2.2 (Nat.succ.inj hlen)

/-- Every initial segment of a highest-start prefix is again a highest-start
prefix, with no terminal condition attached. -/
theorem highestStartPrefixFrom_take
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {lower : ℕ} {l : List ℕ}
    (hp : HighestStartPrefixFrom h x n d sign lower l) (k : ℕ) :
    HighestStartPrefixFrom h x n d sign lower (l.take k) := by
  induction l generalizing sign lower k with
  | nil => simp [HighestStartPrefixFrom]
  | cons a l ih =>
      cases k with
      | zero => simp [HighestStartPrefixFrom]
      | succ k =>
          simp only [List.take_succ_cons, HighestStartPrefixFrom] at hp ⊢
          exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, ih hp.2.2.2.2 k⟩

/-- A highest-start prefix of length one greater than a fixed prefix must be
its one-entry extension. -/
theorem eq_append_single_of_highestStartPrefix_of_length_add_one
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {lower : ℕ} {l l' : List ℕ}
    (hp : HighestStartPrefixFrom h x n d sign lower l)
    (hp' : HighestStartPrefixFrom h x n d sign lower l')
    (hlen : l'.length = l.length + 1) :
    ∃ j : ℕ, l' = l ++ [j] := by
  have htake : HighestStartPrefixFrom h x n d sign lower (l'.take l.length) :=
    highestStartPrefixFrom_take hp' l.length
  have htakeLen : (l'.take l.length).length = l.length := by
    simp only [List.length_take]
    omega
  have hstart : l'.take l.length = l :=
    highestStartPrefixFrom_unique_of_length_eq htake hp htakeLen
  have hdropLen : (l'.drop l.length).length = 1 := by
    rw [List.length_drop, hlen]
    simp
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hdropLen
  refine ⟨j, ?_⟩
  calc
    l' = l'.take l.length ++ l'.drop l.length := (List.take_append_drop _ _).symm
    _ = l ++ [j] := by rw [hstart, hj]

/-- The literal ordered event at the next stage is equivalent to a one-entry
extension of the *same* already revealed highest-start prefix. -/
theorem hasOrderedCrossings_succ_iff_exists_append_single
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {l : List ℕ}
    (hp : HighestStartPrefixFrom h x n d sign 0 l) :
    HasOrderedCrossings h x n d sign (l.length + 1) ↔
      ∃ j : ℕ, HighestStartPrefixFrom h x n d sign 0 (l ++ [j]) := by
  constructor
  · intro hm
    obtain ⟨l', hlen, hp'⟩ :=
      (hasOrderedCrossings_iff_exists_highestStartPrefix h x n d sign
        (l.length + 1)).mp hm
    obtain ⟨j, rfl⟩ :=
      eq_append_single_of_highestStartPrefix_of_length_add_one hp hp' hlen
    exact ⟨j, hp'⟩
  · rintro ⟨j, hj⟩
    have hm := hasOrderedCrossings_of_highestStartPrefixFrom hj
    simpa only [List.length_append, List.length_singleton] using hm

/-- After an odd prefix beginning with sign `1`, the next even event is exactly
an extension by one start index.  The sign discipline in
`HighestStartPrefixFrom` makes that new entry negative. -/
theorem hasOrderedCrossings_next_even_iff_exists_append_single
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {l : List ℕ} (j : ℕ)
    (hl : l.length = 2 * j + 1)
    (hp : HighestStartPrefixFrom h x n d 1 0 l) :
    HasOrderedCrossings h x n d 1 (2 * (j + 1)) ↔
      ∃ k : ℕ, HighestStartPrefixFrom h x n d 1 0 (l ++ [k]) := by
  have hm := hasOrderedCrossings_succ_iff_exists_append_single hp
  rw [hl] at hm
  have heq : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
  rw [heq]
  exact hm

/-- The sign of the final entry in a one-entry extension. -/
theorem hasCrossingAtStartIndex_of_append_single
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {lower : ℕ} {l : List ℕ} {j : ℕ}
    (hp : HighestStartPrefixFrom h x n d sign lower (l ++ [j])) :
    HasCrossingAtStartIndex h x n d
      (if l.length % 2 = 0 then sign else -sign) j := by
  induction l generalizing sign lower with
  | nil =>
      simpa only [List.nil_append, HighestStartPrefixFrom, List.length_nil,
        Nat.zero_mod, ↓reduceIte] using hp.2.2.1
  | cons a l ih =>
      simp only [List.cons_append, HighestStartPrefixFrom] at hp
      have hrec := ih hp.2.2.2.2
      have hsign :
          (if (a :: l).length % 2 = 0 then sign else -sign) =
            (if l.length % 2 = 0 then -sign else -(-sign)) := by
        simp only [List.length_cons]
        split <;> split <;> omega
      rw [hsign]
      exact hrec

/-- After an odd prefix the appended start is genuinely negative. -/
theorem hasCrossingAtStartIndex_neg_one_of_odd_append_single
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {l : List ℕ} {k j : ℕ} (hl : l.length = 2 * j + 1)
    (hp : HighestStartPrefixFrom h x n d 1 0 (l ++ [k])) :
    HasCrossingAtStartIndex h x n d (-1) k := by
  have hc := hasCrossingAtStartIndex_of_append_single hp
  have hodd : l.length % 2 ≠ 0 := by omega
  simpa only [hodd, ↓reduceIte] using hc

/-- The lower bound for the search after a prefix.  For a nonempty prefix this
is one more than its last start, but the recursive form also handles the empty
prefix without a defaulted last-entry convention. -/
def NextStartLower (lower : ℕ) : List ℕ → ℕ
  | [] => lower
  | a :: l => NextStartLower (a + 1) l

/-- A one-entry highest-start extension starts at or after the recursive lower
bound determined by the prefix. -/
theorem nextStartLower_le_of_append_single
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {lower : ℕ} {l : List ℕ} {j : ℕ}
    (hp : HighestStartPrefixFrom h x n d sign lower (l ++ [j])) :
    NextStartLower lower l ≤ j := by
  induction l generalizing sign lower with
  | nil => exact hp.1
  | cons a l ih =>
      simp only [List.cons_append, HighestStartPrefixFrom] at hp
      exact ih hp.2.2.2.2

/-- Positive spins on every remaining start rule out an odd prefix's
next-negative extension. -/
theorem not_exists_append_single_of_allPositiveStartsFrom
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {l : List ℕ} (hodd : l.length % 2 ≠ 0)
    (hp : AllPositiveStartsFrom h x n d (NextStartLower 0 l)) :
    ¬ ∃ k : ℕ, HighestStartPrefixFrom h x n d 1 0 (l ++ [k]) := by
  rintro ⟨k, hk⟩
  have hneg : HasCrossingAtStartIndex h x n d (-1) k := by
    have hc := hasCrossingAtStartIndex_of_append_single hk
    simpa only [hodd, ↓reduceIte] using hc
  have hlo : NextStartLower 0 l ≤ k := nextStartLower_le_of_append_single hk
  have hbound : k < orderedStartBound n :=
    lt_orderedStartBound_of_mem_highestStartPrefixFrom hk (by simp)
  exact not_hasCrossingAtStartIndex_of_allPositiveStartsFrom hp hlo hbound hneg

/-- Fixed-prefix form of the next-negative blocker: if all remaining start
vertices are positive, the next even ordered event cannot occur. -/
theorem not_hasOrderedCrossings_next_even_of_allPositiveStartsFrom
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {l : List ℕ} (j : ℕ) (hl : l.length = 2 * j + 1)
    (hp : HighestStartPrefixFrom h x n d 1 0 l)
    (hplus : AllPositiveStartsFrom h x n d (NextStartLower 0 l)) :
    ¬ HasOrderedCrossings h x n d 1 (2 * (j + 1)) := by
  rw [hasOrderedCrossings_next_even_iff_exists_append_single j hl hp]
  exact not_exists_append_single_of_allPositiveStartsFrom (by omega) hplus

/-- Positive spins at every start remaining after a fixed prefix. -/
def highestStartPrefixBlock (x : Lattice) (n : ℕ) (d : Fin 4) (l : List ℕ) :
    Set Environment :=
  {ω | AllPositiveStartsFrom (normalizedHeight ω) x n d (NextStartLower 0 l)}

/-- The fixed-prefix blocking event is clopen. -/
theorem isClopen_highestStartPrefixBlock (x : Lattice) (n : ℕ) (d : Fin 4)
    (l : List ℕ) : IsClopen (highestStartPrefixBlock x n d l) := by
  let box := centeredFaceBox x (24 * n)
  let extend (a : box → ℤ) (v : Lattice) := if hv : v ∈ box then a ⟨v, hv⟩ else 0
  let cells : Set (box → ℤ) :=
    {a | AllPositiveStartsFrom (extend a) x n d (NextStartLower 0 l)}
  have hrestrict : Continuous (fun ω : Environment =>
      fun v : box => normalizedHeight ω v) :=
    continuous_pi (fun v => TorusLimit.continuous_normalizedHeight_int v)
  have heq : highestStartPrefixBlock x n d l =
      (fun ω : Environment => fun v : box => normalizedHeight ω v) ⁻¹' cells := by
    ext ω
    change (AllPositiveStartsFrom (normalizedHeight ω) x n d (NextStartLower 0 l) ↔
      AllPositiveStartsFrom (extend (fun v : box => normalizedHeight ω v)) x n d
        (NextStartLower 0 l))
    apply allPositiveStartsFrom_congr
    intro v hv
    have hb : v ∈ box := mem_centeredFaceBox_of_mem_crossingRectangle hv
    simp only [extend, dif_pos hb]
  rw [heq]
  exact (isClopen_discrete cells).preimage hrestrict

/-- Exact signed paths attached to a truncated highest-start observation.
This is not the complete maximal path observation from
`HighestOrderedExploration`. -/
def HighestStartPrefixPathData (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) (l : List ℕ)
    (paths : Fin l.length → List Lattice) : Prop :=
  HighestStartPrefixFrom h x n d sign 0 l ∧ ∀ i : Fin l.length,
    HasPathCrossingAtStartIndex h x n d
      (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i) (paths i)

/-- Every literal ordered event has a truncated observation with actual signed
paths at every highest start. -/
theorem exists_highestStartPrefixPathData_of_hasOrderedCrossings
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {m : ℕ} (hm : HasOrderedCrossings h x n d sign m) :
    ∃ l : List ℕ, ∃ paths : Fin l.length → List Lattice,
      l.length = m ∧ HighestStartPrefixPathData h x n d sign l paths := by
  obtain ⟨l, hlen, hp⟩ :=
    (hasOrderedCrossings_iff_exists_highestStartPrefix h x n d sign m).mp hm
  have he : ∀ i : Fin l.length, HasCrossingAtStartIndex h x n d
      (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i) :=
    hasCrossingAtStartIndex_get_of_highestStartPrefixFrom hp
  have hpath : ∀ i : Fin l.length, ∃ path : List Lattice,
      HasPathCrossingAtStartIndex h x n d
        (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i) path := by
    intro i
    obtain ⟨z, hcross, hindex⟩ := he i
    obtain ⟨path, hpath⟩ := (crossesFrom_iff_exists_onPath h x z n d _).mp hcross
    exact ⟨path, z, hpath, hindex⟩
  exact ⟨l, fun i => Classical.choose (hpath i), hlen, hp,
    fun i => Classical.choose_spec (hpath i)⟩

/-- Truncated path data depend only on heights in the literal rectangle. -/
theorem highestStartPrefixPathData_congr {h g : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ} {l : List ℕ}
    {paths : Fin l.length → List Lattice}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n d → h v = g v) :
    HighestStartPrefixPathData h x n d sign l paths ↔
      HighestStartPrefixPathData g x n d sign l paths := by
  have he : ∀ s i, HasCrossingAtStartIndex h x n d s i ↔
      HasCrossingAtStartIndex g x n d s i :=
    fun s i => hasCrossingAtStartIndex_congr heq s i
  simp only [HighestStartPrefixPathData, highestStartPrefixFrom_congr he,
    hasPathCrossingAtStartIndex_congr heq]

/-- A cell revealing exactly one truncated start-and-path history. -/
def highestStartPrefixPathEvent (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ)
    (l : List ℕ) (paths : Fin l.length → List Lattice) : Set Environment :=
  {ω | HighestStartPrefixPathData (normalizedHeight ω) x n d sign l paths}

/-- Every truncated start-and-path observation cell is clopen on actual
square-ice environments. -/
theorem isClopen_highestStartPrefixPathEvent (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (l : List ℕ) (paths : Fin l.length → List Lattice) :
    IsClopen (highestStartPrefixPathEvent x n d sign l paths) := by
  let box := centeredFaceBox x (24 * n)
  let extend (a : box → ℤ) (v : Lattice) := if hv : v ∈ box then a ⟨v, hv⟩ else 0
  let histories : Set (box → ℤ) :=
    {a | HighestStartPrefixPathData (extend a) x n d sign l paths}
  have hrestrict : Continuous (fun ω : Environment =>
      fun v : box => normalizedHeight ω v) :=
    continuous_pi (fun v => TorusLimit.continuous_normalizedHeight_int v)
  have heq : highestStartPrefixPathEvent x n d sign l paths =
      (fun ω : Environment => fun v : box => normalizedHeight ω v) ⁻¹' histories := by
    ext ω
    change (HighestStartPrefixPathData (normalizedHeight ω) x n d sign l paths ↔
      HighestStartPrefixPathData (extend (fun v : box => normalizedHeight ω v))
        x n d sign l paths)
    apply highestStartPrefixPathData_congr
    intro v hv
    have hb : v ∈ box := mem_centeredFaceBox_of_mem_crossingRectangle hv
    simp only [extend, dif_pos hb]
  rw [heq]
  exact (isClopen_discrete histories).preimage hrestrict

/-- Membership in a truncated path-observation cell implies the literal
ordered event of exactly its length. -/
theorem hasOrderedCrossings_of_mem_highestStartPrefixPathEvent
    {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ} {l : List ℕ}
    {paths : Fin l.length → List Lattice} {ω : Environment}
    (hω : ω ∈ highestStartPrefixPathEvent x n d sign l paths) :
    HasOrderedCrossings (normalizedHeight ω) x n d sign l.length :=
  hasOrderedCrossings_of_highestStartPrefixFrom hω.1

/-- On a fixed odd truncated path cell, the positive-start blocker is disjoint
from the next even event.  The exterior event is left completely arbitrary. -/
theorem disjoint_prefixBlock_inter_cell_nextEven
    {x : Lattice} {n : ℕ} {d : Fin 4} {l : List ℕ}
    {paths : Fin l.length → List Lattice} (j : ℕ) (hl : l.length = 2 * j + 1)
    (E : Set Environment) :
    Disjoint (highestStartPrefixBlock x n d l ∩
      (highestStartPrefixPathEvent x n d 1 l paths ∩ E))
      ({ω | HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * (j + 1))} ∩
        (highestStartPrefixPathEvent x n d 1 l paths ∩ E)) := by
  apply Set.disjoint_left.mpr
  intro ω hωB hωN
  exact not_hasOrderedCrossings_next_even_of_allPositiveStartsFrom j hl hωB.2.1.1
    hωB.1 hωN.1

/-- On every fixed truncated path cell and every finite measure, second-stage
mass plus disjoint protective mass is at most the conditioned cell mass.  No
lower bound on the protective mass is assumed. -/
theorem measureReal_nextEven_add_prefixBlock_le_cell
    {x : Lattice} {n : ℕ} {d : Fin 4} {l : List ℕ}
    {paths : Fin l.length → List Lattice} (j : ℕ) (hl : l.length = 2 * j + 1)
    (E : Set Environment) (hE : MeasurableSet E)
    (μ : Measure Environment) [IsFiniteMeasure μ] :
    μ.real ({ω | HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * (j + 1))} ∩
        (highestStartPrefixPathEvent x n d 1 l paths ∩ E)) +
      μ.real (highestStartPrefixBlock x n d l ∩
        (highestStartPrefixPathEvent x n d 1 l paths ∩ E)) ≤
      μ.real (highestStartPrefixPathEvent x n d 1 l paths ∩ E) := by
  let H := highestStartPrefixPathEvent x n d 1 l paths
  let B := highestStartPrefixBlock x n d l
  let N := {ω | HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * (j + 1))}
  let O := H ∩ E
  have hNO : N ∩ O ⊆ O := fun _ hω => hω.2
  have hBN : Disjoint (B ∩ O) (N ∩ O) :=
    disjoint_prefixBlock_inter_cell_nextEven j hl E
  have hBres : B ∩ O ⊆ O \ (N ∩ O) := by
    intro ω hω
    exact ⟨hω.2, fun hωN => Set.disjoint_left.mp hBN hω hωN⟩
  have hH : MeasurableSet H :=
    (isClopen_highestStartPrefixPathEvent x n d 1 l paths).2.measurableSet
  have hO : MeasurableSet O := hH.inter hE
  have hNcl : IsClopen N := by
    let t : ℝ := 8 * (n : ℝ)
    have hcn : crossingN t = n := by
      norm_num [t, crossingN]
    have hc := isClopen_orderedCrossingEvent x t d 1 (2 * (j + 1))
    have heq : orderedCrossingEvent x t d 1 (2 * (j + 1)) = N := by
      ext ω
      change HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d 1 (2 * (j + 1)) ↔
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

/-- Positive-denominator conditional form.  The denominator is exactly the
mass of the revealed path cell intersected with the untouched exterior event;
the next event is not normalized by the ambient space. -/
theorem measureReal_nextEven_ratio_add_prefixBlock_ratio_le_one
    {x : Lattice} {n : ℕ} {d : Fin 4} {l : List ℕ}
    {paths : Fin l.length → List Lattice} (j : ℕ) (hl : l.length = 2 * j + 1)
    (E : Set Environment) (hE : MeasurableSet E)
    (μ : Measure Environment) [IsFiniteMeasure μ]
    (hden : 0 < μ.real (highestStartPrefixPathEvent x n d 1 l paths ∩ E)) :
    μ.real ({ω | HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * (j + 1))} ∩
        (highestStartPrefixPathEvent x n d 1 l paths ∩ E)) /
        μ.real (highestStartPrefixPathEvent x n d 1 l paths ∩ E) +
      μ.real (highestStartPrefixBlock x n d l ∩
        (highestStartPrefixPathEvent x n d 1 l paths ∩ E)) /
        μ.real (highestStartPrefixPathEvent x n d 1 l paths ∩ E) ≤ 1 := by
  have hsum := measureReal_nextEven_add_prefixBlock_le_cell
    (x := x) (n := n) (d := d) (paths := paths) j hl E hE μ
  rw [← add_div, div_le_iff₀ hden]
  simpa using hsum

end
end SquareIce.CrossingFirstMoment.OrderedNextPair

open scoped Classical
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.highestStartPrefixFrom_unique_of_length_eq
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.highestStartPrefixFrom_take
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.eq_append_single_of_highestStartPrefix_of_length_add_one
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.hasOrderedCrossings_succ_iff_exists_append_single
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.hasOrderedCrossings_next_even_iff_exists_append_single
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.hasCrossingAtStartIndex_of_append_single
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.hasCrossingAtStartIndex_neg_one_of_odd_append_single
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.NextStartLower
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.nextStartLower_le_of_append_single
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.not_exists_append_single_of_allPositiveStartsFrom
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.not_hasOrderedCrossings_next_even_of_allPositiveStartsFrom
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.highestStartPrefixBlock
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.isClopen_highestStartPrefixBlock
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.HighestStartPrefixPathData
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.exists_highestStartPrefixPathData_of_hasOrderedCrossings
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.highestStartPrefixPathData_congr
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.highestStartPrefixPathEvent
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.isClopen_highestStartPrefixPathEvent
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.hasOrderedCrossings_of_mem_highestStartPrefixPathEvent
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.disjoint_prefixBlock_inter_cell_nextEven
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.measureReal_nextEven_add_prefixBlock_le_cell
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.measureReal_nextEven_ratio_add_prefixBlock_ratio_le_one
