import SquareIce.Components.AlmostEverywhereActualBand

/-!
# Every odd seed has an infinite-component square-ice environment

The all-environment finiteness field of `ActualBandData` is uninhabited at
any marked index.  Starting with the flat odd height, put height `2` on one
selected even corner of every square along a northeast diagonal ray.  All
nearest-neighbour jumps retain absolute value one.  The other corner remains
at height zero, so every ray step crosses a non-agreement square.

At most one selected corner is the origin.  In that exceptional square we
select the other even corner instead; this preserves the normalization
`h(0) = 0`.  The construction is deterministic and uses the literal
`complementComponent`, not a replacement graph.
-/

open scoped BigOperators
open Classical

namespace SquareIce.ComponentBandBridge.InfiniteComponentWitness

open SquareIce

/-- Odd faces along the northeast diagonal from `seed`. -/
def rayOdd (seed : ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  (seed.1 + (n : ℤ), seed.2 + (n : ℤ))

/-- First even corner of the square between successive odd ray faces. -/
def rayA (seed : ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  (seed.1 + (n : ℤ) + 1, seed.2 + (n : ℤ))

/-- Second even corner of the same square. -/
def rayB (seed : ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  (seed.1 + (n : ℤ), seed.2 + (n : ℤ) + 1)

/-- Select a nonzero even corner, switching sides if `rayA` is the origin. -/
noncomputable def rayModified (seed : ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  if rayA seed n = 0 then rayB seed n else rayA seed n

/-- The points on which height two replaces the flat odd height. -/
def IsModified (seed z : ℤ × ℤ) : Prop := ∃ n : ℕ, rayModified seed n = z

/-- An actual one-Lipschitz height with an infinite component at `seed`. -/
noncomputable def infiniteComponentHeight (seed : ℤ × ℤ) (z : ℤ × ℤ) : ℤ :=
  if IsModified seed z then 2 else if EvenFace z then 0 else 1

lemma oddFace_rayOdd {seed : ℤ × ℤ} (hseed : OddFace seed) (n : ℕ) :
    OddFace (rayOdd seed n) := by
  rcases hseed with ⟨k, hk⟩
  refine ⟨k + (n : ℤ), ?_⟩
  dsimp only [rayOdd]
  omega

lemma evenFace_rayA {seed : ℤ × ℤ} (hseed : OddFace seed) (n : ℕ) :
    EvenFace (rayA seed n) := by
  rcases hseed with ⟨k, hk⟩
  refine ⟨k + (n : ℤ) + 1, ?_⟩
  dsimp only [rayA]
  omega

lemma evenFace_rayB {seed : ℤ × ℤ} (hseed : OddFace seed) (n : ℕ) :
    EvenFace (rayB seed n) := by
  rcases hseed with ⟨k, hk⟩
  refine ⟨k + (n : ℤ) + 1, ?_⟩
  dsimp only [rayB]
  omega

lemma evenFace_rayModified {seed : ℤ × ℤ} (hseed : OddFace seed) (n : ℕ) :
    EvenFace (rayModified seed n) := by
  unfold rayModified
  split_ifs
  · exact evenFace_rayB hseed n
  · exact evenFace_rayA hseed n

lemma rayOdd_injective (seed : ℤ × ℤ) : Function.Injective (rayOdd seed) := by
  intro n m h
  have hs := congrArg Prod.snd h
  change seed.2 + (n : ℤ) = seed.2 + (m : ℤ) at hs
  have hnm : (n : ℤ) = (m : ℤ) := add_left_cancel hs
  exact_mod_cast hnm

lemma rayA_injective (seed : ℤ × ℤ) : Function.Injective (rayA seed) := by
  intro n m h
  have hs := congrArg Prod.snd h
  change seed.2 + (n : ℤ) = seed.2 + (m : ℤ) at hs
  have hnm : (n : ℤ) = (m : ℤ) := add_left_cancel hs
  exact_mod_cast hnm

lemma rayB_injective (seed : ℤ × ℤ) : Function.Injective (rayB seed) := by
  intro n m h
  have hs := congrArg Prod.snd h
  change seed.2 + (n : ℤ) + 1 = seed.2 + (m : ℤ) + 1 at hs
  have hnm : (n : ℤ) = (m : ℤ) := by omega
  exact_mod_cast hnm

lemma rayA_ne_rayB (seed : ℤ × ℤ) (n m : ℕ) : rayA seed n ≠ rayB seed m := by
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change seed.1 + (n : ℤ) + 1 = seed.1 + (m : ℤ) at h₁
  change seed.2 + (n : ℤ) = seed.2 + (m : ℤ) + 1 at h₂
  omega

lemma rayModified_ne_zero (seed : ℤ × ℤ) (n : ℕ) : rayModified seed n ≠ 0 := by
  unfold rayModified
  split_ifs with hA
  · intro hB
    exact rayA_ne_rayB seed n n (hA.trans hB.symm)
  · exact ‹_›

lemma rayOdd_zero (seed : ℤ × ℤ) : rayOdd seed 0 = seed := by
  apply Prod.ext <;> simp [rayOdd]

lemma rayOdd_succ (seed : ℤ × ℤ) (n : ℕ) :
    rayOdd seed (n + 1) = rayOdd seed n + (1, 1) := by
  apply Prod.ext <;> simp [rayOdd] <;> ring

lemma rayA_from_rayOdd (seed : ℤ × ℤ) (n : ℕ) :
    rayA seed n = rayOdd seed n + (1, 0) := by
  apply Prod.ext <;> simp [rayOdd, rayA]

lemma rayB_from_rayOdd (seed : ℤ × ℤ) (n : ℕ) :
    rayB seed n = rayOdd seed n + (0, 1) := by
  apply Prod.ext <;> simp [rayOdd, rayB]

lemma rayOdd_succ_from_rayA (seed : ℤ × ℤ) (n : ℕ) :
    rayOdd seed (n + 1) = rayA seed n + (0, 1) := by
  apply Prod.ext <;> simp [rayOdd, rayA] <;> ring

lemma rayOdd_succ_from_rayB (seed : ℤ × ℤ) (n : ℕ) :
    rayOdd seed (n + 1) = rayB seed n + (1, 0) := by
  apply Prod.ext <;> simp [rayOdd, rayB] <;> ring

lemma infiniteComponentHeight_eq_two_of_modified (seed : ℤ × ℤ) (n : ℕ) :
    infiniteComponentHeight seed (rayModified seed n) = 2 := by
  unfold infiniteComponentHeight
  rw [if_pos ⟨n, rfl⟩]

lemma infiniteComponentHeight_eq_zero_of_even {seed z : ℤ × ℤ}
    (hz : EvenFace z) (hn : ¬ IsModified seed z) :
    infiniteComponentHeight seed z = 0 := by
  simp [infiniteComponentHeight, hn, hz]

lemma infiniteComponentHeight_eq_one_of_odd {seed z : ℤ × ℤ}
    (hseed : OddFace seed) (hz : OddFace z) :
    infiniteComponentHeight seed z = 1 := by
  have hn : ¬ IsModified seed z := by
    rintro ⟨n, rfl⟩
    exact not_evenFace_of_oddFace hz (evenFace_rayModified hseed n)
  simp [infiniteComponentHeight, hn, not_evenFace_of_oddFace hz]

lemma infiniteComponentHeight_eq_zero_or_two_of_even {seed z : ℤ × ℤ}
    (hz : EvenFace z) : infiniteComponentHeight seed z = 0 ∨
      infiniteComponentHeight seed z = 2 := by
  by_cases hn : IsModified seed z
  · right
    obtain ⟨n, rfl⟩ := hn
    exact infiniteComponentHeight_eq_two_of_modified seed n
  · left
    exact infiniteComponentHeight_eq_zero_of_even hz hn

lemma infiniteComponentHeight_zero {seed : ℤ × ℤ} (_hseed : OddFace seed) :
    infiniteComponentHeight seed 0 = 0 := by
  have hn : ¬ IsModified seed (0 : ℤ × ℤ) := by
    rintro ⟨n, hn⟩
    exact rayModified_ne_zero seed n hn
  exact infiniteComponentHeight_eq_zero_of_even (by simp [EvenFace]) hn

lemma infiniteComponentHeight_oneLipschitz {seed : ℤ × ℤ} (hseed : OddFace seed) :
    OneLipschitz (infiniteComponentHeight seed) := by
  intro x y hxy
  rcases evenFace_or_oddFace x with hx | hx
  · have hy := oddFace_of_even_adjacent hxy hx
    rw [infiniteComponentHeight_eq_one_of_odd hseed hy]
    rcases infiniteComponentHeight_eq_zero_or_two_of_even hx with h | h <;>
      rw [h] <;> norm_num
  · have hy := evenFace_of_odd_adjacent (adjacent_symm hxy) hx
    rw [infiniteComponentHeight_eq_one_of_odd hseed hx]
    rcases infiniteComponentHeight_eq_zero_or_two_of_even hy with h | h <;>
      rw [h] <;> norm_num

lemma evenSpin_infiniteComponentHeight_eq_one {seed z : ℤ × ℤ}
    (hz : infiniteComponentHeight seed z = 0) :
    evenSpin (infiniteComponentHeight seed) z = 1 := by
  simp [evenSpin, hz]

lemma evenSpin_infiniteComponentHeight_eq_neg_one {seed z : ℤ × ℤ}
    (hz : infiniteComponentHeight seed z = 2) :
    evenSpin (infiniteComponentHeight seed) z = -1 := by
  norm_num [evenSpin, signPow, hz]

lemma rayB_not_modified_of_rayA_ne_zero {seed : ℤ × ℤ}
    (n : ℕ) (hA : rayA seed n ≠ 0) : ¬ IsModified seed (rayB seed n) := by
  rintro ⟨m, hm⟩
  unfold rayModified at hm
  split_ifs at hm with hmz
  · have hmn : m = n := rayB_injective seed hm
    subst m
    exact hA hmz
  · exact rayA_ne_rayB seed m n hm

lemma rayA_not_modified_of_rayA_eq_zero {seed : ℤ × ℤ}
    (n : ℕ) (hA : rayA seed n = 0) : ¬ IsModified seed (rayA seed n) := by
  rintro ⟨m, hm⟩
  have hnz := rayModified_ne_zero seed m
  rw [hm, hA] at hnz
  exact hnz rfl

lemma ray_spins_differ {seed : ℤ × ℤ} (hseed : OddFace seed) (n : ℕ) :
    evenSpin (infiniteComponentHeight seed) (rayA seed n) ≠
      evenSpin (infiniteComponentHeight seed) (rayB seed n) := by
  by_cases hA : rayA seed n = 0
  · have hBv : infiniteComponentHeight seed (rayB seed n) = 2 := by
      have heq : rayModified seed n = rayB seed n := by simp [rayModified, hA]
      rw [← heq]
      exact infiniteComponentHeight_eq_two_of_modified seed n
    have hAv : infiniteComponentHeight seed (rayA seed n) = 0 :=
      infiniteComponentHeight_eq_zero_of_even (evenFace_rayA hseed n)
        (rayA_not_modified_of_rayA_eq_zero n hA)
    rw [evenSpin_infiniteComponentHeight_eq_one hAv,
      evenSpin_infiniteComponentHeight_eq_neg_one hBv]
    norm_num
  · have hAv : infiniteComponentHeight seed (rayA seed n) = 2 := by
      have heq : rayModified seed n = rayA seed n := by simp [rayModified, hA]
      rw [← heq]
      exact infiniteComponentHeight_eq_two_of_modified seed n
    have hBv : infiniteComponentHeight seed (rayB seed n) = 0 :=
      infiniteComponentHeight_eq_zero_of_even (evenFace_rayB hseed n)
        (rayB_not_modified_of_rayA_ne_zero n hA)
    rw [evenSpin_infiniteComponentHeight_eq_neg_one hAv,
      evenSpin_infiniteComponentHeight_eq_one hBv]
    norm_num

lemma oddOpenStep_ray {seed : ℤ × ℤ} (hseed : OddFace seed) (n : ℕ) :
    OddOpenStep (infiniteComponentHeight seed) (rayOdd seed n)
      (rayOdd seed (n + 1)) := by
  refine ⟨Or.inl (rayOdd_succ seed n), oddFace_rayOdd hseed n,
    rayA seed n, rayB seed n, evenFace_rayA hseed n, evenFace_rayB hseed n,
    Or.inr (Or.inl (rayA_from_rayOdd seed n)),
    Or.inr (Or.inr (Or.inl (rayOdd_succ_from_rayA seed n))),
    Or.inr (Or.inr (Or.inr (rayB_from_rayOdd seed n))),
    Or.inl (rayOdd_succ_from_rayB seed n), ray_spins_differ hseed n⟩

lemma rayOdd_mem_complementComponent {seed : ℤ × ℤ} (hseed : OddFace seed) (n : ℕ) :
    rayOdd seed n ∈ complementComponent (infiniteComponentHeight seed) seed := by
  induction n with
  | zero =>
      rw [rayOdd_zero]
      exact seed_mem_complementComponent _ _
  | succ n ih =>
      exact Relation.EqvGen.trans _ _ _ ih
        (Relation.EqvGen.rel _ _ (oddOpenStep_ray hseed n))

/-- The literal component at every odd seed is infinite in this height. -/
theorem infinite_complementComponent {seed : ℤ × ℤ} (hseed : OddFace seed) :
    (complementComponent (infiniteComponentHeight seed) seed).Infinite := by
  exact Set.infinite_of_injective_forall_mem (rayOdd_injective seed)
    (rayOdd_mem_complementComponent hseed)

/-- The square-ice environment determined by the explicit height. -/
noncomputable def infiniteComponentEnvironment {seed : ℤ × ℤ}
    (hseed : OddFace seed) : Environment :=
  arrowOfHeight (infiniteComponentHeight seed)
    (infiniteComponentHeight_oneLipschitz hseed)

@[simp] theorem normalizedHeight_infiniteComponentEnvironment {seed : ℤ × ℤ}
    (hseed : OddFace seed) :
    normalizedHeight (infiniteComponentEnvironment hseed) =
      infiniteComponentHeight seed := by
  symm
  apply normalizedHeight_unique (infiniteComponentHeight_zero hseed)
  exact arrowOfHeight_rep _ _

/-- There is an actual ice environment whose component at `seed` is infinite. -/
theorem exists_environment_infinite_complementComponent {seed : ℤ × ℤ}
    (hseed : OddFace seed) :
    ∃ ω : Environment, (complementComponent (normalizedHeight ω) seed).Infinite := by
  refine ⟨infiniteComponentEnvironment hseed, ?_⟩
  rw [normalizedHeight_infiniteComponentEnvironment]
  exact infinite_complementComponent hseed

/-- The strong all-environment `ActualBandData` interface has no marked index.
Consequently every theorem quantifying over such a datum is vacuous for
nonempty indices; the almost-everywhere interface is a different assertion. -/
theorem actualBandData_no_index {ι : Type*} (B : ActualBandData ι) (i : ι) : False := by
  obtain ⟨ω, hω⟩ := exists_environment_infinite_complementComponent (B.oddSeed i)
  exact hω (B.finiteComponent ω i)

/-- Package the previous result as `IsEmpty`, with no change to any definition. -/
theorem actualBandData_isEmpty {ι : Type*} (B : ActualBandData ι) : IsEmpty ι :=
  ⟨actualBandData_no_index B⟩

end SquareIce.ComponentBandBridge.InfiniteComponentWitness
