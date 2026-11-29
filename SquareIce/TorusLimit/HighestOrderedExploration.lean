import SquareIce.TorusLimit.OrderedRectangleCrossings

/-!
# Highest-start exploration of ordered agreement crossings

The start side has only `48 * n + 1` possible indices.  We reveal the least
eligible start, change the required sign, and continue strictly below it.
The definitions include all odd prefixes and the terminal empty case.
-/

open Filter MeasureTheory Set Topology
open SquareIce.Environment.Torus

namespace SquareIce.OrderedRectangleCrossings

open Components InfiniteVolume EnvironmentCompact

/-- The number of integer positions on a starting side. -/
def orderedStartBound (n : ℕ) : ℕ := 48 * n + 1

/-- Existence of a signed crossing whose starting-side position has index `i`.
The index is zero at the largest allowed negative side-order coordinate. -/
def HasCrossingAtStartIndex (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (i : ℕ) : Prop :=
  ∃ z : Lattice, CrossesFrom (SignedAgreementPath h) x n d sign z ∧
    crossingOrder d (z - x) + 24 * (n : ℤ) = (i : ℤ)

/-- An ordered family expressed entirely by its starting-side indices. -/
def HasOrderedCrossingIndices (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (m : ℕ) : Prop :=
  ∃ w : Fin m → ℕ, StrictMono w ∧ ∀ i : Fin m,
    w i < orderedStartBound n ∧
      HasCrossingAtStartIndex h x n d
        (if (i : ℕ) % 2 = 0 then sign else -sign) (w i)

/-- The indexed family representation is equivalent to the literal ordered
path-family event. -/
theorem hasOrderedCrossingIndices_iff (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) :
    HasOrderedCrossingIndices h x n d sign m ↔
      HasOrderedCrossings h x n d sign m := by
  constructor
  · rintro ⟨w, hw, helig⟩
    unfold HasOrderedCrossings HasOrderedCrossingsOn
    let z : Fin m → Lattice := fun i => Classical.choose (helig i).2
    have hz (i : Fin m) := Classical.choose_spec (helig i).2
    refine ⟨z, ?_, fun i => (hz i).1⟩
    intro a b hab
    have hw' : (w a : ℤ) < w b := by exact_mod_cast hw hab
    have ha := (hz a).2
    have hb := (hz b).2
    dsimp only [z]
    omega
  · intro hm
    obtain ⟨z, hz, hpaths⟩ := hm
    have hside (i : Fin m) :
        -(24 * (n : ℤ)) ≤ crossingOrder d (z i - x) ∧
          crossingOrder d (z i - x) ≤ 24 * (n : ℤ) := by
      obtain ⟨path, w, hhead, hlast, hstart, hend, hsupp, hsigned⟩ := hpaths i
      have hzmem : z i ∈ path := List.mem_of_head? hhead
      exact ((mem_crossingRectangle_iff d).mp (hsupp _ hzmem)).2
    let w : Fin m → ℕ := fun i =>
      Int.toNat (crossingOrder d (z i - x) + 24 * (n : ℤ))
    have hwcast (i : Fin m) :
        (w i : ℤ) = crossingOrder d (z i - x) + 24 * (n : ℤ) := by
      exact Int.toNat_of_nonneg (by have := (hside i).1; omega)
    refine ⟨w, ?_, ?_⟩
    · intro a b hab
      have hlt : crossingOrder d (z a - x) < crossingOrder d (z b - x) := hz hab
      have hlt' : (w a : ℤ) < w b := by rw [hwcast, hwcast]; omega
      exact_mod_cast hlt'
    · intro i
      constructor
      · have hi := hwcast i
        have hu := (hside i).2
        dsimp only [orderedStartBound]
        omega
      · exact ⟨z i, hpaths i, (hwcast i).symm⟩

/-- `HighestStartPrefixFrom` says that every listed index is the least eligible
index at or after the current lower bound.  The empty prefix imposes no terminal
condition. -/
def HighestStartPrefixFrom (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (lower : ℕ) : List ℕ → Prop
  | [] => True
  | j :: js =>
      lower ≤ j ∧ j < orderedStartBound n ∧
        HasCrossingAtStartIndex h x n d sign j ∧
        (∀ k, lower ≤ k → k < j → ¬ HasCrossingAtStartIndex h x n d sign k) ∧
        HighestStartPrefixFrom h x n d (-sign) (j + 1) js

/-- Absence of another eligible crossing after a highest-start prefix. -/
def NoStartAfterPrefix (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (lower : ℕ) : List ℕ → Prop
  | [] => ∀ j, lower ≤ j → j < orderedStartBound n →
      ¬ HasCrossingAtStartIndex h x n d sign j
  | j :: js => NoStartAfterPrefix h x n d (-sign) (j + 1) js

/-- Every index in a highest-start prefix obeys its current lower bound. -/
theorem lower_le_of_mem_highestStartPrefixFrom {h : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4} {sign : ℤ} {lower : ℕ} {l : List ℕ}
    (hp : HighestStartPrefixFrom h x n d sign lower l) {j : ℕ} (hj : j ∈ l) :
    lower ≤ j := by
  induction l generalizing sign lower with
  | nil => simp at hj
  | cons a l ih =>
      simp only [HighestStartPrefixFrom] at hp
      rcases hp with ⟨hlo, hb, ha, hmin, htail⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hlo
      · have hrec := ih htail hj
        omega

/-- Every index in a highest-start prefix lies on the finite starting side. -/
theorem lt_orderedStartBound_of_mem_highestStartPrefixFrom {h : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ} {lower : ℕ} {l : List ℕ}
    (hp : HighestStartPrefixFrom h x n d sign lower l) {j : ℕ} (hj : j ∈ l) :
    j < orderedStartBound n := by
  induction l generalizing sign lower with
  | nil => simp at hj
  | cons a l ih =>
      simp only [HighestStartPrefixFrom] at hp
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hp.2.1
      · exact ih hp.2.2.2.2 hj

/-- Highest-start indices are strictly increasing. -/
theorem sortedLT_of_highestStartPrefixFrom {h : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4} {sign : ℤ} {lower : ℕ} {l : List ℕ}
    (hp : HighestStartPrefixFrom h x n d sign lower l) : l.SortedLT := by
  induction l generalizing sign lower with
  | nil => exact List.Pairwise.nil.sortedLT
  | cons a l ih =>
      simp only [HighestStartPrefixFrom] at hp
      apply List.Pairwise.sortedLT
      apply List.pairwise_cons.mpr
      refine ⟨?_, (ih hp.2.2.2.2).pairwise⟩
      intro b hb
      have hlower := lower_le_of_mem_highestStartPrefixFrom hp.2.2.2.2 hb
      omega

/-- The `i`-th revealed index has exactly the required alternating sign. -/
theorem hasCrossingAtStartIndex_get_of_highestStartPrefixFrom {h : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ} {lower : ℕ} {l : List ℕ}
    (hp : HighestStartPrefixFrom h x n d sign lower l) (i : Fin l.length) :
    HasCrossingAtStartIndex h x n d
      (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i) := by
  induction l generalizing sign lower with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
      simp only [HighestStartPrefixFrom] at hp
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hp.2.2.1
      · have hrec := ih hp.2.2.2.2 j
        have hsign :
            (if (j.succ : ℕ) % 2 = 0 then sign else -sign) =
              (if (j : ℕ) % 2 = 0 then -sign else -(-sign)) := by
          rw [Fin.val_succ]
          split <;> split <;> omega
        have hget : (a :: l).get j.succ = l.get j := rfl
        rw [hsign, hget]
        exact hrec

/-- A highest-start prefix gives back an ordered family of actual path
witnesses, including every odd length. -/
theorem hasOrderedCrossings_of_highestStartPrefixFrom {h : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ} {lower : ℕ} {l : List ℕ}
    (hp : HighestStartPrefixFrom h x n d sign lower l) :
    HasOrderedCrossings h x n d sign l.length := by
  rw [← hasOrderedCrossingIndices_iff]
  refine ⟨l.get, (sortedLT_of_highestStartPrefixFrom hp).strictMono_get, ?_⟩
  intro i
  exact ⟨lt_orderedStartBound_of_mem_highestStartPrefixFrom hp (List.get_mem l i),
    hasCrossingAtStartIndex_get_of_highestStartPrefixFrom hp i⟩

/-- A complete highest-start exploration is a highest prefix followed by the
empty search for the next required sign. -/
def IsHighestStartExploration (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (lower : ℕ) (l : List ℕ) : Prop :=
  HighestStartPrefixFrom h x n d sign lower l ∧
    NoStartAfterPrefix h x n d sign lower l

/-- Complete highest-start observations are unique; in particular, the empty
observation says precisely that the first signed crossing does not exist. -/
theorem isHighestStartExploration_unique {h : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4} {sign : ℤ} {lower : ℕ} {l₁ l₂ : List ℕ}
    (h₁ : IsHighestStartExploration h x n d sign lower l₁)
    (h₂ : IsHighestStartExploration h x n d sign lower l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ sign lower with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons b bs =>
          simp only [IsHighestStartExploration, HighestStartPrefixFrom,
            NoStartAfterPrefix] at h₁ h₂
          exact (h₁.2 b h₂.1.1 h₂.1.2.1 h₂.1.2.2.1).elim
  | cons a as ih =>
      cases l₂ with
      | nil =>
          simp only [IsHighestStartExploration, HighestStartPrefixFrom,
            NoStartAfterPrefix] at h₁ h₂
          exact (h₂.2 a h₁.1.1 h₁.1.2.1 h₁.1.2.2.1).elim
      | cons b bs =>
          simp only [IsHighestStartExploration, HighestStartPrefixFrom,
            NoStartAfterPrefix] at h₁ h₂
          have hab : a = b := by
            by_cases hab : a < b
            · exact (h₂.1.2.2.2.1 a h₁.1.1 hab h₁.1.2.2.1).elim
            by_cases hba : b < a
            · exact (h₁.1.2.2.2.1 b h₂.1.1 hba h₂.1.2.2.1).elim
            omega
          subst b
          congr
          exact ih ⟨h₁.1.2.2.2.2, h₁.2⟩ ⟨h₂.1.2.2.2.2, h₂.2⟩

/-- Every valid index family has a highest-start greedy representative of the
same length. -/
theorem exists_highestStartPrefixFrom_of_indexFamily {h : Lattice → ℤ} {x : Lattice}
    {n : ℕ} {d : Fin 4} {m : ℕ} (sign : ℤ) (lower : ℕ) (w : Fin m → ℕ)
    (hw : StrictMono w) (hb : ∀ i, w i < orderedStartBound n)
    (he : ∀ i : Fin m, HasCrossingAtStartIndex h x n d
      (if (i : ℕ) % 2 = 0 then sign else -sign) (w i))
    (hlo : ∀ i, lower ≤ w i) :
    ∃ l : List ℕ, l.length = m ∧ HighestStartPrefixFrom h x n d sign lower l := by
  classical
  induction m generalizing sign lower with
  | zero => exact ⟨[], rfl, trivial⟩
  | succ m ih =>
      have hfirst : lower ≤ w 0 ∧ w 0 < orderedStartBound n ∧
          HasCrossingAtStartIndex h x n d sign (w 0) := by
        exact ⟨hlo 0, hb 0, by simpa using he 0⟩
      let hex : ∃ j, lower ≤ j ∧ j < orderedStartBound n ∧
          HasCrossingAtStartIndex h x n d sign j := ⟨w 0, hfirst⟩
      let j : ℕ := Nat.find hex
      have hj : lower ≤ j ∧ j < orderedStartBound n ∧
          HasCrossingAtStartIndex h x n d sign j := Nat.find_spec hex
      have hjw : j ≤ w 0 := Nat.find_min' hex hfirst
      let wt : Fin m → ℕ := w ∘ Fin.succ
      have hwt : StrictMono wt :=
        hw.comp (fun _ _ hij => Fin.succ_lt_succ_iff.mpr hij)
      have hbt : ∀ i, wt i < orderedStartBound n := fun i => hb i.succ
      have hlot : ∀ i, j + 1 ≤ wt i := by
        intro i
        have hlt : w 0 < w i.succ := hw (Fin.succ_pos i)
        dsimp only [wt, Function.comp_apply]
        omega
      have het : ∀ i : Fin m, HasCrossingAtStartIndex h x n d
          (if (i : ℕ) % 2 = 0 then -sign else -(-sign)) (wt i) := by
        intro i
        have hsign :
            (if (i.succ : ℕ) % 2 = 0 then sign else -sign) =
              (if (i : ℕ) % 2 = 0 then -sign else -(-sign)) := by
          rw [Fin.val_succ]
          split <;> split <;> omega
        simpa only [wt, Function.comp_apply, hsign] using he i.succ
      obtain ⟨l, hl, hp⟩ := ih (-sign) (j + 1) wt hwt hbt het hlot
      refine ⟨j :: l, by simp only [List.length_cons, hl], ?_⟩
      simp only [HighestStartPrefixFrom]
      refine ⟨hj.1, hj.2.1, hj.2.2, ?_, hp⟩
      intro k hlk hkj hk
      exact Nat.find_min hex hkj ⟨hlk, by omega, hk⟩

/-- Existence of an actual ordered path family is equivalent to existence of
its highest-start prefix of the same length. -/
theorem hasOrderedCrossings_iff_exists_highestStartPrefix (h : Lattice → ℤ)
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (m : ℕ) :
    HasOrderedCrossings h x n d sign m ↔
      ∃ l : List ℕ, l.length = m ∧ HighestStartPrefixFrom h x n d sign 0 l := by
  constructor
  · intro hm
    obtain ⟨w, hw, helig⟩ := (hasOrderedCrossingIndices_iff h x n d sign m).mpr hm
    exact exists_highestStartPrefixFrom_of_indexFamily sign 0 w hw
      (fun i => (helig i).1) (fun i => (helig i).2) (fun i => Nat.zero_le _)
  · rintro ⟨l, rfl, hp⟩
    exact hasOrderedCrossings_of_highestStartPrefixFrom hp

/-- The largest ordered prefix length, before restricting to even lengths. -/
noncomputable def maximalOrderedPrefixLength (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) : ℕ := by
  classical
  exact Nat.findGreatest (fun m => HasOrderedCrossings h x n d sign m) (orderedStartBound n)

/-- The empty family realizes length zero. -/
theorem hasOrderedCrossings_zero (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) : HasOrderedCrossings h x n d sign 0 :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- The maximal prefix bound is attained. -/
theorem hasOrderedCrossings_maximalOrderedPrefixLength (h : Lattice → ℤ) (x : Lattice)
    (n : ℕ) (d : Fin 4) (sign : ℤ) :
    HasOrderedCrossings h x n d sign (maximalOrderedPrefixLength h x n d sign) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (hasOrderedCrossings_zero h x n d sign)

/-- Exact threshold characterization of the maximal odd-or-even prefix length. -/
theorem le_maximalOrderedPrefixLength_iff (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) :
    m ≤ maximalOrderedPrefixLength h x n d sign ↔ HasOrderedCrossings h x n d sign m := by
  classical
  constructor
  · intro hm
    exact HasOrderedCrossings.prefix hm (hasOrderedCrossings_maximalOrderedPrefixLength h x n d sign)
  · intro hm
    apply Nat.le_findGreatest _ hm
    simpa only [orderedStartBound] using hm.length_le

/-- The finite start-side packing bounds the maximal prefix length. -/
theorem maximalOrderedPrefixLength_le (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) :
    maximalOrderedPrefixLength h x n d sign ≤ orderedStartBound n := by
  classical
  exact Nat.findGreatest_le _

/-- If a highest prefix had no terminal search, it could be extended by one
least eligible index. -/
theorem exists_highestStartPrefix_cons_of_not_noStartAfterPrefix {h : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ} {lower : ℕ} {l : List ℕ}
    (hp : HighestStartPrefixFrom h x n d sign lower l)
    (hno : ¬ NoStartAfterPrefix h x n d sign lower l) :
    ∃ j : ℕ, HighestStartPrefixFrom h x n d sign lower (l ++ [j]) := by
  classical
  induction l generalizing sign lower with
  | nil =>
      simp only [NoStartAfterPrefix] at hno
      have hex : ∃ j, lower ≤ j ∧ j < orderedStartBound n ∧
          HasCrossingAtStartIndex h x n d sign j := by
        by_contra hn
        apply hno
        intro j hlo hj hcross
        exact hn ⟨j, hlo, hj, hcross⟩
      refine ⟨Nat.find hex, ?_⟩
      simp only [List.nil_append, HighestStartPrefixFrom]
      have hspec := Nat.find_spec hex
      refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_, trivial⟩
      intro k hlk hk hkcross
      exact Nat.find_min hex hk ⟨hlk, by omega, hkcross⟩
  | cons a l ih =>
      simp only [HighestStartPrefixFrom] at hp
      simp only [NoStartAfterPrefix] at hno
      obtain ⟨j, hj⟩ := ih hp.2.2.2.2 hno
      refine ⟨j, ?_⟩
      simpa only [List.cons_append, HighestStartPrefixFrom] using
        (show lower ≤ a ∧ a < orderedStartBound n ∧
          HasCrossingAtStartIndex h x n d sign a ∧
          (∀ k, lower ≤ k → k < a → ¬ HasCrossingAtStartIndex h x n d sign k) ∧
          HighestStartPrefixFrom h x n d (-sign) (a + 1) (l ++ [j]) from
            ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hj⟩)

/-- The maximal highest-start prefix has a genuine terminal empty case. -/
theorem noStartAfterPrefix_at_maximalOrderedPrefixLength {h : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ} {l : List ℕ}
    (hl : l.length = maximalOrderedPrefixLength h x n d sign)
    (hp : HighestStartPrefixFrom h x n d sign 0 l) :
    NoStartAfterPrefix h x n d sign 0 l := by
  by_contra hno
  classical
  obtain ⟨j, hj⟩ := exists_highestStartPrefix_cons_of_not_noStartAfterPrefix hp hno
  have hextend := hasOrderedCrossings_of_highestStartPrefixFrom hj
  have hle := (le_maximalOrderedPrefixLength_iff h x n d sign
    ((l ++ [j]).length)).mpr hextend
  simp only [List.length_append, List.length_singleton] at hle
  omega

/-- The complete maximal highest-start observation exists on every height. -/
theorem exists_isHighestStartExploration_at_maximalOrderedPrefixLength
    (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) :
    ∃ l : List ℕ, l.length = maximalOrderedPrefixLength h x n d sign ∧
      IsHighestStartExploration h x n d sign 0 l := by
  obtain ⟨l, hl, hp⟩ := (hasOrderedCrossings_iff_exists_highestStartPrefix h x n d sign
    (maximalOrderedPrefixLength h x n d sign)).mp
      (hasOrderedCrossings_maximalOrderedPrefixLength h x n d sign)
  exact ⟨l, hl, hp, noStartAfterPrefix_at_maximalOrderedPrefixLength hl hp⟩

/-- The canonical finite exploration history.  Its entries are start indices;
termination is the proved absence of another eligible alternating crossing. -/
noncomputable def highestStartObservation (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) : List ℕ :=
  Classical.choose (exists_isHighestStartExploration_at_maximalOrderedPrefixLength h x n d sign)

/-- Specification of the canonical observation. -/
theorem highestStartObservation_spec (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) :
    (highestStartObservation h x n d sign).length = maximalOrderedPrefixLength h x n d sign ∧
      IsHighestStartExploration h x n d sign 0 (highestStartObservation h x n d sign) :=
  Classical.choose_spec (exists_isHighestStartExploration_at_maximalOrderedPrefixLength h x n d sign)

/-- Nonempty stages of the canonical observation are exactly the literal odd or
even ordered crossing events. -/
theorem le_length_highestStartObservation_iff (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) :
    m ≤ (highestStartObservation h x n d sign).length ↔
      HasOrderedCrossings h x n d sign m := by
  rw [(highestStartObservation_spec h x n d sign).1]
  exact le_maximalOrderedPrefixLength_iff h x n d sign m

/-- Signed-path agreement is preserved by height equality on the path. -/
theorem highestStart_signedAgreementPath_congr {h g : Lattice → ℤ} {sign : ℤ}
    {path : List Lattice} (heq : ∀ v ∈ path, h v = g v)
    (hp : SignedAgreementPath h sign path) : SignedAgreementPath g sign path := by
  constructor
  · rw [List.forall_iff_forall_mem]
    intro v hv
    have hs := List.forall_iff_forall_mem.mp hp.1 v hv
    simpa only [evenSpin, heq v hv] using hs
  · apply List.IsChain.imp_of_mem_imp _ hp.2
    intro u v hu hv hadj
    simpa only [AgreementDiagonal, evenSpin, heq u hu, heq v hv] using hadj

/-- A crossing from a fixed start depends only on heights in the rectangle. -/
theorem crossesFrom_highestStart_congr {h g : Lattice → ℤ} {x z : Lattice} {n : ℕ}
    {d : Fin 4} {sign : ℤ}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n d → h v = g v) :
    CrossesFrom (SignedAgreementPath h) x n d sign z ↔
      CrossesFrom (SignedAgreementPath g) x n d sign z := by
  have transfer {a b : Lattice → ℤ}
      (hab : ∀ v, integerToPlane v ∈ crossingRectangle x n d → a v = b v)
      {s : ℤ} (hc : CrossesFrom (SignedAgreementPath a) x n d s z) :
      CrossesFrom (SignedAgreementPath b) x n d s z := by
    obtain ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp⟩ := hc
    refine ⟨path, w, hhead, hlast, hstart, hend, hsupp, ?_⟩
    exact highestStart_signedAgreementPath_congr (fun v hv => hab v (hsupp v hv)) hp
  exact ⟨transfer heq, transfer (fun v hv => (heq v hv).symm)⟩

/-- Start-index eligibility depends only on heights in the literal rectangle. -/
theorem hasCrossingAtStartIndex_congr {h g : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n d → h v = g v)
    (sign : ℤ) (i : ℕ) :
    HasCrossingAtStartIndex h x n d sign i ↔ HasCrossingAtStartIndex g x n d sign i := by
  simp only [HasCrossingAtStartIndex, crossesFrom_highestStart_congr heq]

/-- Highest-start prefixes are invariant under rectangle-local height equality. -/
theorem highestStartPrefixFrom_congr {h g : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4} {sign : ℤ} {lower : ℕ} {l : List ℕ}
    (heq : ∀ s i, HasCrossingAtStartIndex h x n d s i ↔
      HasCrossingAtStartIndex g x n d s i) :
    HighestStartPrefixFrom h x n d sign lower l ↔
      HighestStartPrefixFrom g x n d sign lower l := by
  induction l generalizing sign lower with
  | nil => rfl
  | cons a l ih => simp only [HighestStartPrefixFrom, heq, ih]

/-- Terminal searches are invariant under the same eligibility equivalence. -/
theorem noStartAfterPrefix_congr {h g : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4} {sign : ℤ} {lower : ℕ} {l : List ℕ}
    (heq : ∀ s i, HasCrossingAtStartIndex h x n d s i ↔
      HasCrossingAtStartIndex g x n d s i) :
    NoStartAfterPrefix h x n d sign lower l ↔ NoStartAfterPrefix g x n d sign lower l := by
  induction l generalizing sign lower with
  | nil => simp only [NoStartAfterPrefix, heq]
  | cons a l ih => simp only [NoStartAfterPrefix, ih]

/-- Complete observations are invariant under an eligibility equivalence. -/
theorem isHighestStartExploration_congr {h g : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4} {sign : ℤ} {lower : ℕ} {l : List ℕ}
    (heq : ∀ s i, HasCrossingAtStartIndex h x n d s i ↔
      HasCrossingAtStartIndex g x n d s i) :
    IsHighestStartExploration h x n d sign lower l ↔
      IsHighestStartExploration g x n d sign lower l := by
  simp only [IsHighestStartExploration, highestStartPrefixFrom_congr heq,
    noStartAfterPrefix_congr heq]

/-- The canonical observation depends only on heights inside the rectangle. -/
theorem highestStartObservation_congr {h g : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4} {sign : ℤ}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n d → h v = g v) :
    highestStartObservation h x n d sign = highestStartObservation g x n d sign := by
  apply isHighestStartExploration_unique (highestStartObservation_spec h x n d sign).2
  apply (isHighestStartExploration_congr
    (fun s i => hasCrossingAtStartIndex_congr heq s i)).mpr
  exact (highestStartObservation_spec g x n d sign).2

/-- Exact characterization of the canonical observation cells: a proposed history
is realized precisely when it is complete and has the maximal length. -/
theorem highestStartObservation_eq_iff (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) (l : List ℕ) :
    highestStartObservation h x n d sign = l ↔
      l.length = maximalOrderedPrefixLength h x n d sign ∧
        IsHighestStartExploration h x n d sign 0 l := by
  constructor
  · rintro rfl
    exact highestStartObservation_spec h x n d sign
  · rintro ⟨hl, hc⟩
    exact isHighestStartExploration_unique (highestStartObservation_spec h x n d sign).2 hc

/-- The empty observation is exactly absence of the first signed crossing. -/
theorem highestStartObservation_eq_nil_iff (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) :
    highestStartObservation h x n d sign = [] ↔ ¬ HasOrderedCrossings h x n d sign 1 := by
  constructor
  · intro heq hcross
    have hone := (le_length_highestStartObservation_iff h x n d sign 1).mpr hcross
    rw [heq] at hone
    simp at hone
  · intro hno
    have hstage : ¬ 1 ≤ (highestStartObservation h x n d sign).length := by
      intro hone
      exact hno ((le_length_highestStartObservation_iff h x n d sign 1).mp hone)
    have hlen : (highestStartObservation h x n d sign).length = 0 := by omega
    exact List.length_eq_zero_iff.mp hlen

/-- An actual signed crossing with a prescribed start and a prescribed full
path, rather than merely an existentially quantified path. -/
def CrossesFromOnPath (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (z : Lattice) (path : List Lattice) : Prop :=
  ∃ w : Lattice, path.head? = some z ∧ path.getLast? = some w ∧
    crossingProgress d (z - x) = crossingStart n d ∧
    crossingProgress d (w - x) = crossingStart n d + (n : ℤ) ∧
    (∀ v ∈ path, integerToPlane v ∈ crossingRectangle x n d) ∧
    SignedAgreementPath h sign path

/-- Existence of a path in `CrossesFrom` is the fixed-path predicate summed
over paths. -/
theorem crossesFrom_iff_exists_onPath (h : Lattice → ℤ) (x z : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) :
    CrossesFrom (SignedAgreementPath h) x n d sign z ↔
      ∃ path : List Lattice, CrossesFromOnPath h x n d sign z path := by
  constructor
  · rintro ⟨path, w, hhead, hlast, hstart, hend, hsupp, hsigned⟩
    exact ⟨path, w, hhead, hlast, hstart, hend, hsupp, hsigned⟩
  · rintro ⟨path, w, hhead, hlast, hstart, hend, hsupp, hsigned⟩
    exact ⟨path, w, hhead, hlast, hstart, hend, hsupp, hsigned⟩

/-- Exact full-path data at one highest-start index. -/
def HasPathCrossingAtStartIndex (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (i : ℕ) (path : List Lattice) : Prop :=
  ∃ z : Lattice, CrossesFromOnPath h x n d sign z path ∧
    crossingOrder d (z - x) + 24 * (n : ℤ) = (i : ℤ)

/-- Exact path-valued reveal data over a complete highest-start history. -/
def HighestStartPathObservation (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (l : List ℕ) (paths : Fin l.length → List Lattice) : Prop :=
  highestStartObservation h x n d sign = l ∧ ∀ i : Fin l.length,
    HasPathCrossingAtStartIndex h x n d
      (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i) (paths i)

/-- Every complete start-index observation has exact actual signed paths. -/
theorem exists_highestStartPathObservation (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) :
    ∃ l : List ℕ, ∃ paths : Fin l.length → List Lattice,
      HighestStartPathObservation h x n d sign l paths := by
  let l := highestStartObservation h x n d sign
  have hp : ∀ i : Fin l.length, HasCrossingAtStartIndex h x n d
      (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i) := by
    exact hasCrossingAtStartIndex_get_of_highestStartPrefixFrom
      (highestStartObservation_spec h x n d sign).2.1
  have hpath : ∀ i : Fin l.length, ∃ path : List Lattice,
      HasPathCrossingAtStartIndex h x n d
        (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i) path := by
    intro i
    obtain ⟨z, hcross, hindex⟩ := hp i
    obtain ⟨path, hpath⟩ := (crossesFrom_iff_exists_onPath h x z n d _).mp hcross
    exact ⟨path, z, hpath, hindex⟩
  exact ⟨l, fun i => Classical.choose (hpath i), rfl,
    fun i => Classical.choose_spec (hpath i)⟩

/-- Fixed-path predicates depend only on heights in the rectangle. -/
theorem crossesFromOnPath_highestStart_congr {h g : Lattice → ℤ} {x z : Lattice}
    {n : ℕ} {d : Fin 4} {sign : ℤ} {path : List Lattice}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n d → h v = g v) :
    CrossesFromOnPath h x n d sign z path ↔ CrossesFromOnPath g x n d sign z path := by
  have transfer {a b : Lattice → ℤ}
      (hab : ∀ v, integerToPlane v ∈ crossingRectangle x n d → a v = b v)
      {s : ℤ} (hc : CrossesFromOnPath a x n d s z path) :
      CrossesFromOnPath b x n d s z path := by
    obtain ⟨w, hhead, hlast, hstart, hend, hsupp, hp⟩ := hc
    exact ⟨w, hhead, hlast, hstart, hend, hsupp,
      highestStart_signedAgreementPath_congr (fun v hv => hab v (hsupp v hv)) hp⟩
  exact ⟨transfer heq, transfer (fun v hv => (heq v hv).symm)⟩

/-- Exact path-index data are rectangle-local. -/
theorem hasPathCrossingAtStartIndex_congr {h g : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n d → h v = g v)
    (sign : ℤ) (i : ℕ) (path : List Lattice) :
    HasPathCrossingAtStartIndex h x n d sign i path ↔
      HasPathCrossingAtStartIndex g x n d sign i path := by
  simp only [HasPathCrossingAtStartIndex, crossesFromOnPath_highestStart_congr heq]

/-- Full path observations are invariant under rectangle-local height equality. -/
theorem highestStartPathObservation_congr {h g : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4} {sign : ℤ} {l : List ℕ} {paths : Fin l.length → List Lattice}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n d → h v = g v) :
    HighestStartPathObservation h x n d sign l paths ↔
      HighestStartPathObservation g x n d sign l paths := by
  simp only [HighestStartPathObservation, highestStartObservation_congr heq,
    hasPathCrossingAtStartIndex_congr heq]

/-- Equality to exact full-path exploration data. -/
def highestStartPathObservationEvent (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ)
    (l : List ℕ) (paths : Fin l.length → List Lattice) : Set Environment :=
  {ω | HighestStartPathObservation (normalizedHeight ω) x n d sign l paths}

/-- Every exact full-path observation cell is clopen on actual environments. -/
theorem isClopen_highestStartPathObservationEvent (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (l : List ℕ) (paths : Fin l.length → List Lattice) :
    IsClopen (highestStartPathObservationEvent x n d sign l paths) := by
  let box := centeredFaceBox x (24 * n)
  let extend (a : box → ℤ) (v : Lattice) := if hv : v ∈ box then a ⟨v, hv⟩ else 0
  let histories : Set (box → ℤ) :=
    {a | HighestStartPathObservation (extend a) x n d sign l paths}
  have hrestrict : Continuous (fun ω : Environment =>
      fun v : box => normalizedHeight ω v) :=
    continuous_pi (fun v => TorusLimit.continuous_normalizedHeight_int v)
  have heq : highestStartPathObservationEvent x n d sign l paths =
      (fun ω : Environment => fun v : box => normalizedHeight ω v) ⁻¹' histories := by
    ext ω
    change (HighestStartPathObservation (normalizedHeight ω) x n d sign l paths ↔
      HighestStartPathObservation (extend (fun v : box => normalizedHeight ω v))
        x n d sign l paths)
    rw [highestStartPathObservation_congr (h := normalizedHeight ω)
      (g := extend (fun v : box => normalizedHeight ω v)) (sign := sign)]
    intro v hv
    have hb : v ∈ box := mem_centeredFaceBox_of_mem_crossingRectangle hv
    simp only [extend, dif_pos hb]
  rw [heq]
  exact (isClopen_discrete histories).preimage hrestrict

/-- Equality to one finite exploration history, including the empty history. -/
def highestStartObservationEvent (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ)
    (l : List ℕ) : Set Environment :=
  {ω | highestStartObservation (normalizedHeight ω) x n d sign = l}

/-- Every finite highest-start observation cell is clopen on actual square-ice
environments. -/
theorem isClopen_highestStartObservationEvent (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (l : List ℕ) : IsClopen (highestStartObservationEvent x n d sign l) := by
  let box := centeredFaceBox x (24 * n)
  let extend (a : box → ℤ) (v : Lattice) := if hv : v ∈ box then a ⟨v, hv⟩ else 0
  let histories : Set (box → ℤ) :=
    {a | highestStartObservation (extend a) x n d sign = l}
  have hrestrict : Continuous (fun ω : Environment =>
      fun v : box => normalizedHeight ω v) :=
    continuous_pi (fun v => TorusLimit.continuous_normalizedHeight_int v)
  have heq : highestStartObservationEvent x n d sign l =
      (fun ω : Environment => fun v : box => normalizedHeight ω v) ⁻¹' histories := by
    ext ω
    change (highestStartObservation (normalizedHeight ω) x n d sign = l ↔
      highestStartObservation (extend (fun v : box => normalizedHeight ω v)) x n d sign = l)
    rw [highestStartObservation_congr (h := normalizedHeight ω)
      (g := extend (fun v : box => normalizedHeight ω v)) (sign := sign)]
    intro v hv
    have hb : v ∈ box := mem_centeredFaceBox_of_mem_crossingRectangle hv
    simp only [extend, dif_pos hb]
  rw [heq]
  exact (isClopen_discrete histories).preimage hrestrict

end SquareIce.OrderedRectangleCrossings

namespace SquareIce.TorusLimit

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings

/-- The stage at which the highest-start exploration has at least `m` entries. -/
def highestStartNonemptyEvent (x : Lattice) (t : ℝ) (d : Fin 4) (sign : ℤ) (m : ℕ) :
    Set Environment :=
  {ω | m ≤ (highestStartObservation (normalizedHeight ω) x (crossingN t) d sign).length}

/-- Every exploration stage is the existing literal ordered event. -/
theorem highestStartNonemptyEvent_eq_orderedCrossingEvent (x : Lattice) (t : ℝ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) :
    highestStartNonemptyEvent x t d sign m = orderedCrossingEvent x t d sign m := by
  ext ω
  exact le_length_highestStartObservation_iff
    (normalizedHeight ω) x (crossingN t) d sign m

/-- Each next stage is contained in the preceding odd-or-even prefix. -/
theorem highestStartNonemptyEvent_succ_subset (x : Lattice) (t : ℝ) (d : Fin 4)
    (sign : ℤ) (m : ℕ) :
    highestStartNonemptyEvent x t d sign (m + 1) ⊆ highestStartNonemptyEvent x t d sign m := by
  intro ω hω
  exact (Nat.le_succ m).trans hω

/-- The next even stage is contained in the immediately preceding odd stage. -/
theorem highestStartNonemptyEvent_next_even_subset_odd (x : Lattice) (t : ℝ) (d : Fin 4)
    (j : ℕ) :
    highestStartNonemptyEvent x t d 1 (2 * (j + 1)) ⊆
      highestStartNonemptyEvent x t d 1 (2 * j + 1) := by
  intro ω hω
  exact (by omega : 2 * j + 1 ≤ 2 * (j + 1)).trans hω

/-- All exploration stages are clopen. -/
theorem isClopen_highestStartNonemptyEvent (x : Lattice) (t : ℝ) (d : Fin 4)
    (sign : ℤ) (m : ℕ) : IsClopen (highestStartNonemptyEvent x t d sign m) := by
  rw [highestStartNonemptyEvent_eq_orderedCrossingEvent]
  exact isClopen_orderedCrossingEvent x t d sign m

/-- The next even event is exactly nonemptiness of exploration stage `2 * j`,
and is also exactly the literal even-counter threshold. -/
theorem highestStartNonemptyEvent_two_mul (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ) :
    highestStartNonemptyEvent x t d 1 (2 * j) =
      {ω | 2 * j ≤ actualOrderedCrossingZ ω x t d} := by
  ext ω
  exact (le_length_highestStartObservation_iff
    (normalizedHeight ω) x (crossingN t) d 1 (2 * j)).trans
      (le_actualOrderedCrossingZ_iff ω x t d j).symm

/-- Exact finite zero-winding probability for every highest-start stage. -/
theorem zeroWindingProbability_highestStartNonemptyEvent (k : ℕ) (x : Lattice) (t : ℝ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) (hL : 48 * crossingN t + 1 < 2 * (k + 1)) :
    (zeroWindingProbability k : Measure Environment) (highestStartNonemptyEvent x t d sign m) =
      zeroWindingMeasure (2 * (k + 1)) {ω |
        HasOrderedCrossingsOn (TorusSignedAgreementPath ω) x (crossingN t) d sign m} := by
  rw [highestStartNonemptyEvent_eq_orderedCrossingEvent]
  exact zeroWindingProbability_orderedCrossingEvent k x t d sign m hL

end SquareIce.TorusLimit
