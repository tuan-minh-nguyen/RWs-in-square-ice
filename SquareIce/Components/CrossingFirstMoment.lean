import SquareIce.Components.CrossingCount
import SquareIce.TorusLimit.TorusHeightFKG
import Mathlib.Algebra.BigOperators.Expect

/-!
# A first finite-energy bound for actual alternating rectangle crossings

This file formalizes the small-scale blocking step in DKKLM, Lemma 19.1,
without assuming the DKKLM crossing or arm tail. On the left side of the
literal east rectangle there are `48*n+1` lattice faces. If every even face
on that side has selected spin `+1`, no negative signed-agreement crossing can
start there. Hence an alternating list of length at least two is impossible.

A one-coordinate extension inequality is retained explicitly as
`HasPlusBranching`. It says that, after revealing any finite collection of
plus coordinates, one further plus coordinate costs a factor at most `k` in
configuration count. Induction gives the normalized block lower bound
`k^(-|S|)`. The actual square-ice application uses the uniform law on
`ZeroWindingEnvironment`. Conditioning on another cylinder event is obtained
by applying the same theorem to the corresponding subtype, with the branching
inequality required on that conditioned law as well.

The final estimate is a first-pair bound, uniform in `m ≥ 1`:
`P(Alt(2*m)) ≤ 1-k^(-(48*n+1))`. It is not exponential in `m`, and does not
prove the full DKKLM rectangle-crossing tail.
-/

open scoped BigOperators
open Classical

namespace SquareIce.CrossingFirstMoment

open SquareIce

noncomputable section

/-- Configurations having a prescribed finite collection of plus signs. -/
def plusSet {Ω ι : Type*} [Fintype Ω] (p : Ω → ι → Prop) (s : Finset ι) : Finset Ω :=
  Finset.univ.filter (fun ω => ∀ i ∈ s, p ω i)

@[simp] lemma mem_plusSet {Ω ι : Type*} [Fintype Ω]
    {p : Ω → ι → Prop} {s : Finset ι} {ω : Ω} :
    ω ∈ plusSet p s ↔ ∀ i ∈ s, p ω i := by
  simp [plusSet]

lemma plusSet_insert {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (p : Ω → ι → Prop) {s : Finset ι} {i : ι} :
    plusSet p (insert i s) = Finset.univ.filter
      (fun ω => (∀ j ∈ s, p ω j) ∧ p ω i) := by
  ext ω
  simp only [mem_plusSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · intro h
    exact ⟨fun j hj => h j (Or.inr hj), h i (Or.inl rfl)⟩
  · rintro ⟨hs, hi⟩ j (rfl | hj)
    · exact hi
    · exact hs j hj

/-- The ratio-free finite-energy hypothesis used for the blocking event. -/
def HasPlusBranching {Ω ι : Type*} [Fintype Ω]
    (p : Ω → ι → Prop) (k : ℕ) : Prop :=
  ∀ (s : Finset ι) (i : ι), i ∉ s →
    (plusSet p s).card ≤ k * (Finset.univ.filter
      (fun ω => (∀ j ∈ s, p ω j) ∧ p ω i)).card

/-- Iterating one-coordinate finite energy gives the exact cardinal blocking
bound. This uses no independence and no probabilistic tail hypothesis. -/
theorem card_univ_le_pow_mul_plusSet_card
    {Ω ι : Type*} [Fintype Ω] {p : Ω → ι → Prop} {k : ℕ}
    (hbranch : HasPlusBranching p k) :
    ∀ s : Finset ι, Fintype.card Ω ≤ k ^ s.card * (plusSet p s).card := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp [plusSet]
  | @insert i s hi ih =>
      have hb := hbranch s i hi
      rw [← plusSet_insert] at hb
      calc
        Fintype.card Ω ≤ k ^ s.card * (plusSet p s).card := ih
        _ ≤ k ^ s.card * (k * (plusSet p (insert i s)).card) :=
          Nat.mul_le_mul_left _ hb
        _ = k ^ (insert i s).card * (plusSet p (insert i s)).card := by
          rw [Finset.card_insert_of_notMem hi, pow_succ]
          ac_rfl

/-- The normalized uniform probability of the simultaneous-plus event. -/
theorem inv_pow_le_expect_allPlus
    {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
    {p : Ω → ι → Prop} {k : ℕ} (hbranch : HasPlusBranching p k) :
    (((k : ℝ) ^ Fintype.card ι)⁻¹) ≤
      (𝔼 ω : Ω, if (∀ i, p ω i) then (1 : ℝ) else 0) := by
  have hN := card_univ_le_pow_mul_plusSet_card hbranch (Finset.univ : Finset ι)
  have hN' : Fintype.card Ω ≤ k ^ Fintype.card ι *
      (Finset.univ.filter (fun ω => ∀ i, p ω i)).card := by
    simpa only [plusSet, Finset.card_univ, Finset.mem_univ, forall_const] using hN
  have hNR : (Fintype.card Ω : ℝ) ≤ (k : ℝ) ^ Fintype.card ι *
      ((Finset.univ.filter (fun ω => ∀ i, p ω i)).card : ℝ) := by
    exact_mod_cast hN'
  have hNpos : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast Fintype.card_pos
  have hprodPos : (0 : ℝ) < (k : ℝ) ^ Fintype.card ι *
      ((Finset.univ.filter (fun ω => ∀ i, p ω i)).card : ℝ) :=
    lt_of_lt_of_le hNpos hNR
  have hkpos : (0 : ℝ) < (k : ℝ) ^ Fintype.card ι := by
    have hnonneg : (0 : ℝ) ≤
        ((Finset.univ.filter (fun ω => ∀ i, p ω i)).card : ℝ) := by positivity
    nlinarith
  have hsum : (∑ ω : Ω, if (∀ i, p ω i) then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun ω => ∀ i, p ω i)).card : ℝ) := by
    simpa using (Finset.sum_boole (R := ℝ) (fun ω => ∀ i, p ω i) Finset.univ)
  rw [Fintype.expect_eq_sum_div_card, hsum]
  apply (le_div_iff₀ hNpos).2
  rw [inv_mul_eq_div, div_le_iff₀ hkpos]
  simpa only [mul_comm] using hNR

/-- Indicators of propositionally equivalent predicates have the same finite
uniform expectation, independently of the selected decidability instances. -/
lemma expect_ite_congr {Ω : Type*} [Fintype Ω]
    {p q : Ω → Prop} [DecidablePred p] [DecidablePred q] (a b : ℝ)
    (hpq : ∀ ω, p ω ↔ q ω) :
    (𝔼 ω : Ω, if p ω then a else b) = (𝔼 ω : Ω, if q ω then a else b) := by
  apply Finset.expect_congr rfl
  intro ω _hω
  by_cases hp : p ω
  · rw [if_pos hp, if_pos ((hpq ω).mp hp)]
  · have hnq : ¬ q ω := fun hq => hp ((hpq ω).mpr hq)
    rw [if_neg hp, if_neg hnq]

/-- Changing only the computational decision procedure does not change an
indicator expectation. -/
lemma expect_ite_decidable_congr {Ω : Type*} [Fintype Ω]
    (p : Ω → Prop) (d₁ d₂ : DecidablePred p) (a b : ℝ) :
    (𝔼 ω : Ω, @ite ℝ (p ω) (d₁ ω) a b) =
      (𝔼 ω : Ω, @ite ℝ (p ω) (d₂ ω) a b) := by
  apply Finset.expect_congr rfl
  intro ω _hω
  rw [Subsingleton.elim (d₁ ω) (d₂ ω)]

/-- The lattice faces on the left side of the actual east crossing rectangle. -/
def eastLeftBoundary (x : ℤ × ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  ({x.1 + (n : ℤ)} : Finset ℤ) ×ˢ
    (Finset.Icc (x.2 - 24 * (n : ℤ)) (x.2 + 24 * (n : ℤ)))

@[simp] lemma mem_eastLeftBoundary {x u : ℤ × ℤ} {n : ℕ} :
    u ∈ eastLeftBoundary x n ↔ u.1 = x.1 + (n : ℤ) ∧
      x.2 - 24 * (n : ℤ) ≤ u.2 ∧ u.2 ≤ x.2 + 24 * (n : ℤ) := by
  rw [eastLeftBoundary, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]

lemma eastLeftBoundary_subset_eastRectangleLattice (x : ℤ × ℤ) (n : ℕ) :
    eastLeftBoundary x n ⊆ eastRectangleLattice x n := by
  intro u hu
  rw [mem_eastLeftBoundary] at hu
  simp only [eastRectangleLattice, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨by omega, by omega⟩, hu.2⟩

@[simp] lemma card_eastLeftBoundary (x : ℤ × ℤ) (n : ℕ) :
    (eastLeftBoundary x n).card = 48 * n + 1 := by
  simp only [eastLeftBoundary, Finset.card_product, Int.card_Icc,
    Finset.card_singleton, one_mul]
  rw [show x.2 + 24 * (n : ℤ) + 1 - (x.2 - 24 * (n : ℤ)) =
    ((48 * n + 1 : ℕ) : ℤ) by omega]
  exact Int.toNat_natCast _

/-- Every even selected spin on the left side of the east rectangle is plus. -/
def LeftBoundaryAllPlus (h : ℤ × ℤ → ℤ) (x : ℤ × ℤ) (n : ℕ) : Prop :=
  ∀ u : {u // u ∈ eastLeftBoundary x n}, EvenFace u.1 → evenSpin h u.1 = 1

/-- Read the sign of an actual crossing at its head on an all-plus boundary. -/
lemma crossing_sign_eq_one_of_leftBoundaryAllPlus
    {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ}
    (hp : LeftBoundaryAllPlus h x n) (γ : EastShortCrossingPath h x n) : γ.sign = 1 := by
  let C := γ.crossing
  let hne := eastShortCrossing_nonempty C
  let u := γ.1.head hne
  have humem : u ∈ γ.1 := List.head_mem hne
  have huR := C.2.2.1 u humem
  have huR' := huR
  simp only [eastRectangleLattice, Finset.mem_product, Finset.mem_Icc] at huR'
  have huL : u ∈ eastLeftBoundary x n := by
    rw [mem_eastLeftBoundary]
    exact ⟨eastShortCrossing_head C, huR'.2⟩
  have hpf := hp ⟨u, huL⟩ (evenFace_mem_signedAgreementPath C.1 humem)
  exact (evenSpin_mem_signedAgreementPath C.1 humem).symm.trans hpf

/-- Any alternating family with at least two entries contains a negative crossing. -/
lemma exists_negative_of_alternating_length_ge_two
    {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ}
    {l : List (EastShortCrossingPath h x n)}
    (hl : AlternatingEastCrossingList l) (hlen : 2 ≤ l.length) :
    ∃ γ ∈ l, γ.sign = -1 := by
  cases l with
  | nil => simp at hlen
  | cons a l =>
      cases l with
      | nil => simp at hlen
      | cons b t =>
          have hab := (List.isChain_cons_cons.mp hl.2).1
          change b.sign = -a.sign at hab
          rcases a.sign_eq_one_or_neg_one with ha | ha
          · exact ⟨b, by simp, by simp [hab, ha]⟩
          · exact ⟨a, by simp, ha⟩

/-- The all-plus left boundary is incompatible with the actual `2m` event. -/
theorem not_alternating_of_leftBoundaryAllPlus
    {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n m : ℕ}
    (hp : LeftBoundaryAllPlus h x n) (hm : 1 ≤ m) :
    ¬ AlternatingEastCrossingCountAtLeast h x n (2 * m) := by
  rintro ⟨l, hl, hlen⟩
  have htwo : 2 ≤ l.length := (Nat.mul_le_mul_left 2 hm).trans hlen
  obtain ⟨γ, _hγ, hs⟩ := exists_negative_of_alternating_length_ge_two hl htwo
  have hone := crossing_sign_eq_one_of_leftBoundaryAllPlus hp γ
  rw [hs] at hone
  norm_num at hone

/-- Finite energy for the even selected spins on the literal left boundary. -/
def LeftBoundaryPlusBranching {Ω : Type*} [Fintype Ω]
    (h : Ω → ℤ × ℤ → ℤ) (x : ℤ × ℤ) (n : ℕ) (k : ℕ) : Prop :=
  HasPlusBranching (fun ω (u : {u // u ∈ eastLeftBoundary x n}) =>
    EvenFace u.1 → evenSpin (h ω) u.1 = 1) k

/-- First nontrivial actual crossing bound, with the finite-energy input explicit. -/
theorem expect_alternating_le_one_sub_inv_pow
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (h : Ω → ℤ × ℤ → ℤ) (x : ℤ × ℤ) (n m k : ℕ) (hm : 1 ≤ m)
    (hbranch : LeftBoundaryPlusBranching h x n k) :
    (𝔼 ω : Ω, if AlternatingEastCrossingCountAtLeast (h ω) x n (2 * m)
      then (1 : ℝ) else 0) ≤ 1 - ((k : ℝ) ^ (48 * n + 1))⁻¹ := by
  have hb := inv_pow_le_expect_allPlus hbranch
  have hcard : Fintype.card {u // u ∈ eastLeftBoundary x n} = 48 * n + 1 := by
    rw [Fintype.card_coe, card_eastLeftBoundary]
  rw [hcard] at hb
  have hb : (((k : ℝ) ^ (48 * n + 1))⁻¹) ≤
      (𝔼 ω : Ω, if LeftBoundaryAllPlus (h ω) x n then (1 : ℝ) else 0) := by
    calc
      (((k : ℝ) ^ (48 * n + 1))⁻¹) ≤ _ := hb
      _ = _ := expect_ite_decidable_congr _ _ _ _ _
  have hpoint (ω : Ω) :
      (if AlternatingEastCrossingCountAtLeast (h ω) x n (2 * m)
        then (1 : ℝ) else 0) +
      (if LeftBoundaryAllPlus (h ω) x n then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hA : AlternatingEastCrossingCountAtLeast (h ω) x n (2 * m)
    · have hnB : ¬ LeftBoundaryAllPlus (h ω) x n := by
        intro hB
        exact not_alternating_of_leftBoundaryAllPlus hB hm hA
      rw [if_pos hA, if_neg hnB]
      norm_num
    · by_cases hB : LeftBoundaryAllPlus (h ω) x n
      · rw [if_neg hA, if_pos hB]
        norm_num
      · rw [if_neg hA, if_neg hB]
        norm_num
  have hsum :
      (𝔼 ω : Ω, if AlternatingEastCrossingCountAtLeast (h ω) x n (2 * m)
        then (1 : ℝ) else 0) +
      (𝔼 ω : Ω, if LeftBoundaryAllPlus (h ω) x n then (1 : ℝ) else 0) ≤ 1 := by
    calc
      _ = (𝔼 ω : Ω, (
          (if AlternatingEastCrossingCountAtLeast (h ω) x n (2 * m)
            then (1 : ℝ) else 0) +
          (if LeftBoundaryAllPlus (h ω) x n then (1 : ℝ) else 0))) :=
        (Finset.expect_add_distrib Finset.univ _ _).symm
      _ ≤ (𝔼 _ω : Ω, (1 : ℝ)) := Finset.expect_le_expect (fun ω _hω => hpoint ω)
      _ = 1 := Fintype.expect_const _
  linarith

/-- The certified first-pair probability bound is strictly smaller than one. -/
theorem expect_alternating_lt_one
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (h : Ω → ℤ × ℤ → ℤ) (x : ℤ × ℤ) (n m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hbranch : LeftBoundaryPlusBranching h x n k) :
    (𝔼 ω : Ω, if AlternatingEastCrossingCountAtLeast (h ω) x n (2 * m)
      then (1 : ℝ) else 0) < 1 := by
  have hbound := expect_alternating_le_one_sub_inv_pow h x n m k hm hbranch
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hpow : (1 : ℝ) < (k : ℝ) ^ (48 * n + 1) := one_lt_pow₀ hkR (by omega)
  have hinvpos : 0 < ((k : ℝ) ^ (48 * n + 1))⁻¹ :=
    inv_pos.mpr (zero_lt_one.trans hpow)
  linarith

end

end SquareIce.CrossingFirstMoment

namespace SquareIce.TorusLimit

open SquareIce CrossingFirstMoment

noncomputable section

/-- Actual zero-winding finite square-ice form of the first-pair estimate. -/
theorem zeroWinding_expect_alternating_le_one_sub_inv_pow
    (N : ℕ) [NeZero N] [Nonempty (ZeroWindingEnvironment N)]
    (x : ℤ × ℤ) (n m k : ℕ) (hm : 1 ≤ m)
    (hbranch : LeftBoundaryPlusBranching
      (fun ω : ZeroWindingEnvironment N => normalizedHeight (periodicLift ω.1)) x n k) :
    (𝔼 ω : ZeroWindingEnvironment N,
      if AlternatingEastCrossingCountAtLeast
        (normalizedHeight (periodicLift ω.1)) x n (2 * m)
      then (1 : ℝ) else 0) ≤ 1 - ((k : ℝ) ^ (48 * n + 1))⁻¹ :=
  expect_alternating_le_one_sub_inv_pow _ x n m k hm hbranch

/-- The zero-winding bound is strictly below one when `2 ≤ k`. -/
theorem zeroWinding_expect_alternating_lt_one
    (N : ℕ) [NeZero N] [Nonempty (ZeroWindingEnvironment N)]
    (x : ℤ × ℤ) (n m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hbranch : LeftBoundaryPlusBranching
      (fun ω : ZeroWindingEnvironment N => normalizedHeight (periodicLift ω.1)) x n k) :
    (𝔼 ω : ZeroWindingEnvironment N,
      if AlternatingEastCrossingCountAtLeast
        (normalizedHeight (periodicLift ω.1)) x n (2 * m)
      then (1 : ℝ) else 0) < 1 :=
  expect_alternating_lt_one _ x n m k hm hk hbranch

end

end SquareIce.TorusLimit
