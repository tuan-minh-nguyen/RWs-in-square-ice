import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.SuccPred
import Mathlib.SetTheory.Cardinal.Finite

set_option warningAsError true

/-!
# Finite path-budget steps in DCKMO's high-height argument

We prove the path selection and edge budget used in Duminil-Copin, Karrila,
Manolescu and Oulamara, DOI 10.4171/JEMS/1436, Lemmas 4.2 and 4.3. In Lemma
4.2, the chosen pair divides the excess of upward crossings in half.
-/

open scoped BigOperators

namespace SquareIce.DCKMOHighHeightCombinatorics

noncomputable section

local instance propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Total number of edges in the `i`-th left/right path pair. -/
def pairedLength {E : Type*} {L : ℕ} (left right : Fin L → List E) (i : Fin L) : ℕ :=
  (left i).length + (right i).length

/-- **DCKMO Lemma 4.2, short-pair selection, integer form.**  If `L` pairs of
paths have total length at most `B`, one pair has length at most `B/L` after
clearing denominators. -/
theorem exists_pairedLength_mul_le {E : Type*} {L : ℕ} (hL : 0 < L)
    (left right : Fin L → List E) {B : ℕ}
    (hsum : (∑ i, pairedLength left right i) ≤ B) :
    ∃ i, L * pairedLength left right i ≤ B := by
  by_contra! h
  have hstep : (B + 1) * L ≤ ∑ i : Fin L, L * pairedLength left right i := by
    simpa [nsmul_eq_mul, mul_comm] using
      (Finset.card_nsmul_le_sum Finset.univ (fun i => L * pairedLength left right i)
        (B + 1) (fun i _ => by have := h i; omega))
  rw [← Finset.mul_sum] at hstep
  have hmul := Nat.mul_le_mul_left L hsum
  nlinarith

/-- The same short-pair bound in the real-valued form displayed in the source. -/
theorem exists_pairedLength_le_div {E : Type*} {L : ℕ} (hL : 0 < L)
    (left right : Fin L → List E) {B : ℕ}
    (hsum : (∑ i, pairedLength left right i) ≤ B) :
    ∃ i, (pairedLength left right i : ℝ) ≤ (B : ℝ) / L := by
  obtain ⟨i, hi⟩ := exists_pairedLength_mul_le hL left right hsum
  refine ⟨i, (le_div_iff₀ (by exact_mod_cast hL)).2 ?_⟩
  exact_mod_cast (by simpa [mul_comm] using hi)

/-- A family of pairwise-disjoint finite edge sets contained in `edges` has
total cardinality at most the cardinality of `edges`. -/
lemma sum_card_le_of_pairwise_disjoint {ι E : Type*} [DecidableEq E]
    (s : Finset ι) (arcs : ι → Finset E) (edges : Finset E)
    (hsub : ∀ i ∈ s, arcs i ⊆ edges)
    (hdisj : (s : Set ι).PairwiseDisjoint arcs) :
    (∑ i ∈ s, (arcs i).card) ≤ edges.card := by
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

/-- Total length of a family of pairwise edge-disjoint, individually
self-avoiding paths is bounded by the number of available edges. -/
lemma sum_length_le_of_pairwise_disjoint {ι E : Type*} [DecidableEq E]
    (s : Finset ι) (paths : ι → List E) (edges : Finset E)
    (hnodup : ∀ i ∈ s, (paths i).Nodup)
    (hsub : ∀ i ∈ s, ∀ e ∈ paths i, e ∈ edges)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → List.Disjoint (paths i) (paths j)) :
    (∑ i ∈ s, (paths i).length) ≤ edges.card := by
  calc
    (∑ i ∈ s, (paths i).length) = ∑ i ∈ s, (paths i).toFinset.card := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (List.toFinset_card_of_nodup (hnodup i hi)).symm
    _ ≤ edges.card := by
      apply sum_card_le_of_pairwise_disjoint s (fun i => (paths i).toFinset) edges
      · intro i hi e he
        exact hsub i hi e (List.mem_toFinset.mp he)
      · intro i hi j hj hij
        change Disjoint (paths i).toFinset (paths j).toFinset
        rw [Finset.disjoint_left]
        intro e hei hej
        exact List.disjoint_left.mp (hdisj i hi j hj hij)
          (List.mem_toFinset.mp hei) (List.mem_toFinset.mp hej)

/-- **DCKMO Lemma 4.2 with the cylinder edge budget discharged.**  Pairwise
edge-disjoint self-avoiding left/right path families in a finite edge set of
size at most `2*M*N` contain a pair of total length at most `2*M*N/L`. -/
theorem exists_pairedLength_le_div_of_disjoint {E : Type*} [DecidableEq E]
    {L M N : ℕ} (hL : 0 < L) (left right : Fin L → List E) (edges : Finset E)
    (hedges : edges.card ≤ 2 * M * N)
    (hnodup : ∀ i, ((left i).Nodup ∧ (right i).Nodup))
    (hsub : ∀ i, (∀ e ∈ left i, e ∈ edges) ∧ (∀ e ∈ right i, e ∈ edges))
    (hdisj : ∀ i j : Fin L, i ≠ j →
      (List.Disjoint (left i) (left j) ∧ List.Disjoint (right i) (right j) ∧
        List.Disjoint (left i) (right j) ∧ List.Disjoint (right i) (left j)))
    (hwithin : ∀ i, List.Disjoint (left i) (right i)) :
    ∃ i, (pairedLength left right i : ℝ) ≤ (2 * M * N : ℕ) / (L : ℝ) := by
  let paths : Fin L ⊕ Fin L → List E := Sum.elim left right
  have hsum : (∑ i : Fin L ⊕ Fin L, (paths i).length) ≤ edges.card := by
    apply sum_length_le_of_pairwise_disjoint Finset.univ paths edges
    · rintro (i | i) _
      · exact (hnodup i).1
      · exact (hnodup i).2
    · rintro (i | i) _ e he
      · exact (hsub i).1 e he
      · exact (hsub i).2 e he
    · rintro (i | i) _ (j | j) _ hij
      · exact (hdisj i j (fun h => hij (congrArg Sum.inl h))).1
      · by_cases h : i = j
        · subst j
          exact hwithin i
        · exact (hdisj i j h).2.2.1
      · by_cases h : i = j
        · subst j
          exact (hwithin i).symm
        · exact (hdisj i j h).2.2.2
      · exact (hdisj i j (fun h => hij (congrArg Sum.inr h))).2.1
  have hsplit : (∑ i, pairedLength left right i) =
      ∑ i : Fin L ⊕ Fin L, (paths i).length := by
    rw [Fintype.sum_sum_type]
    simp [paths, pairedLength, Finset.sum_add_distrib]
  have hsum' : (∑ i, pairedLength left right i) ≤ 2 * M * N :=
    hsplit.trans_le (hsum.trans hedges)
  simpa using exists_pairedLength_le_div hL left right hsum'

/-- Using the first time each positive level is reached, we select `d`
positive steps in order. The steps strictly between two successive selections
sum to zero. -/
theorem exists_ordered_excess_steps {S d : ℕ} (a : ℕ → ℤ)
    (ha : ∀ j < S, a j = -1 ∨ a j = 1)
    (hsum : ∑ j ∈ Finset.range S, a j = d) :
    ∃ cut : Fin d → Fin S, StrictMono cut ∧
      ∀ i, a (cut i).val = 1 ∧ ∑ j ∈ Finset.range (cut i).val, a j = i.val := by
  let f (n : ℕ) := ∑ j ∈ Finset.range n, a j
  have hreach (i : Fin d) : ∃ n, (i.val : ℤ) + 1 ≤ f n :=
    ⟨S, by rw [show f S = d from hsum]; exact_mod_cast i.isLt⟩
  let t (i : Fin d) := Nat.find (hreach i)
  have hle (i : Fin d) : t i ≤ S := Nat.find_min' (hreach i) (by
    rw [show f S = d from hsum]
    exact_mod_cast i.isLt)
  have hlevel (i : Fin d) : (i.val : ℤ) + 1 ≤ f (t i) := Nat.find_spec (hreach i)
  have hpos (i : Fin d) : 0 < t i := by
    by_contra! h
    have hi := hlevel i
    have hz : t i = 0 := by omega
    simp [hz, f] at hi
    omega
  let cut (i : Fin d) : Fin S := ⟨t i - 1, by have := hle i; have := hpos i; omega⟩
  have hnext (i : Fin d) : (cut i).val + 1 = t i := by
    have := hpos i
    dsimp [cut]
    omega
  have hprev (i : Fin d) : f (cut i).val < (i.val : ℤ) + 1 := by
    apply lt_of_not_ge (Nat.find_min (hreach i) ?_)
    change (cut i).val < t i
    rw [← hnext i]
    omega
  have hstep (i : Fin d) : f (t i) = f (cut i).val + a (cut i).val := by
    rw [← hnext i]
    simp only [f, Finset.sum_range_succ]
  have hcut (i : Fin d) : a (cut i).val = 1 ∧ f (cut i).val = i.val ∧ f (t i) = i.val + 1 := by
    have hp := hprev i
    have hn := hlevel i
    have he := hstep i
    rcases ha _ (cut i).isLt with h | h <;> omega
  refine ⟨cut, ?_, fun i => ⟨(hcut i).1, (hcut i).2.1⟩⟩
  intro i j hij
  have h : t i ≤ t j := Nat.find_min' (hreach i) (by have := hlevel j; omega)
  have hne : t i ≠ t j := by
    intro he
    have hi := (hcut i).2.2
    have hj := (hcut j).2.2
    rw [he] at hi
    omega
  change (cut i).val < (cut j).val
  have hi := hnext i
  have hj := hnext j
  omega

/-- Choose two upward paths whose intervening arc, including the first path,
contains half the excess of upward paths. Their combined length is at most
`B / L`, where `B` bounds the total length of the paths. -/
theorem exists_short_balancing_pair {E : Type*} {S L B : ℕ} (hL : 0 < L)
    (a : ℕ → ℤ) (ha : ∀ j < S, a j = -1 ∨ a j = 1)
    (hsum : ∑ j ∈ Finset.range S, a j = (L + L : ℕ))
    (paths : Fin S → List E) (hlen : (∑ i, (paths i).length) ≤ B) :
    ∃ i j : Fin S, i < j ∧ a i.val = 1 ∧ a j.val = 1 ∧
      (∑ n ∈ Finset.Ico i.val j.val, a n) = L ∧
      L * ((paths i).length + (paths j).length) ≤ B := by
  obtain ⟨cut, hmono, hcut⟩ := exists_ordered_excess_steps a ha hsum
  let first (i : Fin L) : Fin (L + L) := i.castAdd L
  let second (i : Fin L) : Fin (L + L) := i.natAdd L
  have htotal : (∑ i : Fin L, pairedLength (paths ∘ cut ∘ first) (paths ∘ cut ∘ second) i) ≤ B := by
    let e : Fin (L + L) ↪ Fin S := ⟨cut, hmono.injective⟩
    calc
      _ = ∑ i : Fin (L + L), (paths (e i)).length := by
        rw [Fin.sum_univ_add]
        simp [pairedLength, first, second, e, Finset.sum_add_distrib]
      _ = ∑ i ∈ Finset.univ.map e, (paths i).length := by rw [Finset.sum_map]
      _ ≤ ∑ i : Fin S, (paths i).length := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ B := hlen
  obtain ⟨i, hi⟩ := exists_pairedLength_mul_le hL _ _ htotal
  have horder : cut (first i) < cut (second i) := by
    apply hmono
    change i.val < L + i.val
    omega
  refine ⟨cut (first i), cut (second i), horder, (hcut (first i)).1, (hcut (second i)).1, ?_, hi⟩
  rw [Finset.sum_Ico_eq_sub _ (le_of_lt horder), (hcut (first i)).2, (hcut (second i)).2]
  change ((L + i.val : ℕ) : ℤ) - i.val = L
  omega

/-- Two entry columns and the lists of turns, with a bound on their total length. -/
abbrev ShortPathCode (N B : ℕ) :=
  Fin N × Fin N × {p : List Bool × List Bool // p.1.length + p.2.length ≤ B}

private def shortPathCodeEmbedding (N B : ℕ) : ShortPathCode N B ↪
    Fin N × Fin N × Fin (B + 1) × Fin (B + 1) × (Fin B → Bool) := by
  let f (p : ShortPathCode N B) : Fin N × Fin N × Fin (B + 1) × Fin (B + 1) × (Fin B → Bool) :=
    (p.1, p.2.1, ⟨p.2.2.val.1.length, by have := p.2.2.property; omega⟩,
      ⟨p.2.2.val.2.length, by have := p.2.2.property; omega⟩,
      fun i => ((p.2.2.val.1 ++ p.2.2.val.2)[i.val]?).getD false)
  have h : Function.Injective f := by
    rintro ⟨i, j, ⟨u, v⟩, h⟩ ⟨i', j', ⟨u', v'⟩, h'⟩ he
    have hi : i = i' := congrArg Prod.fst he
    have hj : j = j' := congrArg (fun x => x.2.1) he
    have hu : u.length = u'.length := congrArg (fun x => x.2.2.1.val) he
    have hv : v.length = v'.length := congrArg (fun x => x.2.2.2.1.val) he
    have hw : u ++ v = u' ++ v' := by
      apply List.ext_getElem (by simp [hu, hv])
      intro n hn hn'
      have hB : n < B := by
        simp only [List.length_append] at hn
        exact hn.trans_le h
      have hget := congrArg (fun x => x.2.2.2.2 ⟨n, hB⟩) he
      change ((u ++ v)[n]?).getD false = ((u' ++ v')[n]?).getD false at hget
      rwa [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn'] at hget
    obtain ⟨rfl, rfl⟩ := List.append_inj hw hu
    subst i'
    subst j'
    rfl
  exact ⟨f, h⟩

instance (N B : ℕ) : Finite (ShortPathCode N B) :=
  Finite.of_injective _ (shortPathCodeEmbedding N B).injective

/-- We encode the two lists by their lengths and a single padded word. -/
theorem card_shortPathCode_le (N B : ℕ) :
    Nat.card (ShortPathCode N B) ≤ N ^ 2 * (B + 1) ^ 2 * 2 ^ B := by
  simpa [Nat.card_eq_fintype_card, pow_two, mul_assoc] using
    Nat.card_le_card_of_injective _ (shortPathCodeEmbedding N B).injective

/-- An arc is long for the `12*N/n` threshold in DCKMO Lemma 4.3 when its
cardinality, after clearing denominators, exceeds `12*N/n`. -/
def LongArc (N n size : ℕ) : Prop := 12 * N < n * size

/-- A triple is tight when none of its six top/bottom arcs is long. -/
def TightTriple {E : Type*} [DecidableEq E] {N n : ℕ}
    (arcs : Fin 6 → Fin n → Finset E) (i : Fin n) : Prop :=
  ∀ k, ¬ LongArc N n (arcs k i).card

/-- For one pairwise-disjoint arc family in an `N`-edge row, strictly less than
one twelfth of the arcs cross the `12*N/n` threshold. -/
lemma twelve_mul_card_longArc_lt {E : Type*} [DecidableEq E] {N n : ℕ} (hn : 0 < n)
    (arcs : Fin n → Finset E) (row : Finset E) (hrow : row.card = N)
    (hsub : ∀ i, arcs i ⊆ row) (hdisj : (Set.univ : Set (Fin n)).PairwiseDisjoint arcs) :
    12 * (Finset.univ.filter (fun i => LongArc N n (arcs i).card)).card < n := by
  classical
  let bad := Finset.univ.filter (fun i => LongArc N n (arcs i).card)
  have htotal : (∑ i ∈ bad, n * (arcs i).card) ≤ n * N := by
    calc
      (∑ i ∈ bad, n * (arcs i).card) = n * ∑ i ∈ bad, (arcs i).card := by
        rw [Finset.mul_sum]
      _ ≤ n * N := by
        rw [← hrow]
        apply Nat.mul_le_mul_left
        apply sum_card_le_of_pairwise_disjoint bad arcs row
        · intro i hi
          exact hsub i
        · intro i _ j _ hij
          exact hdisj (by simp) (by simp) hij
  have hlarge : (∑ _i ∈ bad, (12 * N + 1)) ≤ ∑ i ∈ bad, n * (arcs i).card := by
    apply Finset.sum_le_sum
    intro i hi
    have hlong : LongArc N n (arcs i).card := (Finset.mem_filter.mp hi).2
    dsimp [LongArc] at hlong
    omega
  have hsumconst : (∑ _i ∈ bad, (12 * N + 1)) = bad.card * (12 * N + 1) := by
    simp
  rw [hsumconst] at hlarge
  by_contra! hge
  have hcard : 0 < bad.card := by
    dsimp [bad] at hge ⊢
    omega
  have hmul := Nat.mul_le_mul_right N hge
  nlinarith

/-- **DCKMO Lemma 4.3, six-arc counting step.**  Given six pairwise-disjoint
families of top/bottom arcs in a common `N`-edge ambient row, strictly more
than half of the triples have no long arc.  The planar disjointness of the
source's quads is an explicit hypothesis, not concealed in the definition of
goodness. -/
lemma lt_two_mul_card_tightTriple {E : Type*} [DecidableEq E] {N n : ℕ} (hn : 0 < n)
    (arcs : Fin 6 → Fin n → Finset E) (row : Finset E) (hrow : row.card = N)
    (hsub : ∀ k i, arcs k i ⊆ row)
    (hdisj : ∀ k, (Set.univ : Set (Fin n)).PairwiseDisjoint (arcs k)) :
    n < 2 * (Finset.univ.filter (TightTriple (N := N) arcs)).card := by
  classical
  let long : Fin 6 → Finset (Fin n) := fun k =>
    Finset.univ.filter (fun i => LongArc N n (arcs k i).card)
  have hlong : ∀ k, 12 * (long k).card < n := by
    intro k
    exact twelve_mul_card_longArc_lt hn (arcs k) row hrow (hsub k) (hdisj k)
  have hsix : 12 * (∑ k, (long k).card) + 6 ≤ 6 * n := by
    calc
      12 * (∑ k, (long k).card) + 6 = ∑ k, (12 * (long k).card + 1) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
      _ ≤ ∑ _k : Fin 6, n := by
        apply Finset.sum_le_sum
        intro k _
        have := hlong k
        omega
      _ = 6 * n := by simp [mul_comm]
  let bad : Fin n → Prop := fun i => ∃ k, i ∈ long k
  have hbad : (Finset.univ.filter bad).card ≤ ∑ k, (long k).card := by
    calc
      (Finset.univ.filter bad).card ≤ (Finset.univ.biUnion long).card := by
        apply Finset.card_le_card
        intro i hi
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hk⟩
      _ ≤ ∑ k, (long k).card := Finset.card_biUnion_le
  have hbadlt : 2 * (Finset.univ.filter bad).card < n := by
    nlinarith
  have hpartition := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) bad
  have hgood : (Finset.univ.filter (TightTriple (N := N) arcs)) =
      Finset.univ.filter (fun i => ¬ bad i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (∀ k, ¬ LongArc N n (arcs k i).card) ↔
      ¬ ∃ k, i ∈ Finset.univ.filter (fun i => LongArc N n (arcs k i).card)
    constructor
    · intro htight hex
      obtain ⟨k, hk⟩ := hex
      exact htight k (Finset.mem_filter.mp hk).2
    · intro hgood k hki
      exact hgood ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩⟩
  rw [hgood]
  simp only [Finset.card_univ, Fintype.card_fin] at hpartition
  nlinarith

end

end SquareIce.DCKMOHighHeightCombinatorics
