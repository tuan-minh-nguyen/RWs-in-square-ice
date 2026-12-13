import SquareIce.RaySpinka.Estimates.SelectedZero

set_option autoImplicit false
set_option warningAsError true

/-!
# Reflection inside an essential boundary in an annulus

We prove the sign estimate in Ray–Spinka, Corollary 4.2, directly on
uniform heights. When two successive boundary levels avoid multiples
of six, we reflect inside the first boundary. We preserve all previous
choices and change the second level to a multiple of six.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel MaximalEvenDomain MaximalDomainSelectionFibre Coupling
open scoped Classical

variable {E D F J B : Finset Lattice} {x y : Height01 E} {L K H : ℤ} {q u n : ℕ}

/-- Each step is the largest admissible domain at absolute height
difference two from the previous boundary. -/
structure Next (x : Height01 E) (D : Finset Lattice) (L : ℤ)
    (J : Finset Lattice) (K : ℤ) : Prop where
  parent : FiniteSimplyConnected D
  even : Even K
  jump : |K - L| = 2
  level : Admissible D 0 (fun v => extendHeight E x v = K) J
  largest : ∀ I, Admissible D 0 (fun v => |extendHeight E x v - L| = 2) I → I ⊆ J

private theorem Next.adm (s : Next x D L J K) :
    Admissible D 0 (fun v => |extendHeight E x v - L| = 2) J := by
  have h := s.level
  refine ⟨h.1, h.2.1, h.2.2.1, fun v hv => ⟨(h.2.2.2 v hv).1, ?_⟩⟩
  dsimp only
  rw [(h.2.2.2 v hv).2, s.jump]

theorem Next.unique (s : Next x D L J K) (t : Next x D L F H) :
    J = F ∧ K = H := by
  have he := Finset.Subset.antisymm (t.largest _ s.adm) (s.largest _ t.adm)
  subst F
  obtain ⟨v, hv⟩ := internalBoundary_nonempty s.adm.2.2.1.domain.1
  have hb : v.1 ∈ bd J := Finset.mem_image.mpr ⟨v, hv, rfl⟩
  exact ⟨rfl, (s.level.2.2.2 _ hb).2.symm.trans (t.level.2.2.2 _ hb).2⟩

def Agrees (x y : Height01 E) (J : Finset Lattice) : Prop :=
  ∀ v, v ∉ J ∨ v ∈ bd J → extendHeight E y v = extendHeight E x v

theorem Agrees.mono (h : Agrees x y J) (hs : J ⊆ D) : Agrees x y D := by
  rintro v (hv | hv)
  · exact h _ (Or.inl fun he => hv (hs he))
  · exact h _ (query_preserves_interior hs hv)

/-- If we change only the interior of $J$, we retain maximality by
taking the filled union of $J$ and any new candidate. -/
theorem Next.stable (s : Next x D L J K) (h : Agrees x y J) : Next y D L J K := by
  obtain ⟨a, ha⟩ := s.parent.complement.1
  have he : Admissible D 0 (fun v => extendHeight E y v = K) J := by
    have t := s.level
    exact ⟨t.1, t.2.1, t.2.2.1, fun v hv =>
      ⟨(t.2.2.2 v hv).1, (h v (Or.inr hv)).trans (t.2.2.2 v hv).2⟩⟩
  refine ⟨s.parent, s.even, s.jump, he, fun I hi => ?_⟩
  have hj : Admissible D 0 (fun v => |extendHeight E y v - L| = 2) J := by
    refine ⟨he.1, he.2.1, he.2.2.1, fun v hv => ⟨(he.2.2.2 v hv).1, ?_⟩⟩
    dsimp only
    rw [(he.2.2.2 v hv).2, s.jump]
  obtain ⟨ht, hI, hJ⟩ := admissible_filled_union s.parent ha hi hj
  refine hI.trans (s.largest _ ⟨ht.1, ht.2.1, ht.2.2.1, fun v hv => ⟨(ht.2.2.2 v hv).1, ?_⟩⟩)
  dsimp only
  rw [← h v (query_preserves_interior hJ hv)]
  exact (ht.2.2.2 v hv).2

/-- We skip the maximal domains outside $B$ until the first one inside $B$. -/
inductive Entry (x : Height01 E) (B : Finset Lattice) :
    Finset Lattice → ℤ → Finset Lattice → ℤ → Prop
  | hit {D J : Finset Lattice} {L K : ℤ} : Next x D L J K → J ⊆ B → Entry x B D L J K
  | skip {D J F : Finset Lattice} {L K H : ℤ} :
    Next x D L J K → ¬ J ⊆ B → Entry x B J K F H → Entry x B D L F H

private theorem Entry.unique (s : Entry x B D L J K) (t : Entry x B D L F H) :
    J = F ∧ K = H := by
  induction s with
  | hit s hs =>
    cases t with
    | hit t _ => exact s.unique t
    | skip t ht _ => obtain ⟨rfl, rfl⟩ := s.unique t; contradiction
  | skip s hs _ ih =>
    cases t with
    | hit t ht => obtain ⟨rfl, rfl⟩ := s.unique t; contradiction
    | skip t _ ht => obtain ⟨rfl, rfl⟩ := s.unique t; exact ih ht

private theorem Entry.spec (s : Entry x B D L J K) :
    J ⊆ B ∧ Even K ∧ Admissible D 0 (fun v => extendHeight E x v = K) J ∧
      (Agrees x y J → Entry y B D L J K) := by
  induction s with
  | hit s hs =>
    exact ⟨hs, s.even, s.level, fun h => .hit (s.stable h) hs⟩
  | skip s hs _ ih =>
    obtain ⟨hb, he, hg, hh⟩ := ih
    exact ⟨hb, he, ⟨hg.1.trans s.adm.1, hg.2⟩,
      fun h => .skip (s.stable (h.mono hg.1)) hs (hh h)⟩

/-- We record the $(n+1)$-st domain after entering the outer box.
Each recorded domain encloses the inner box and has level satisfying $P$. -/
inductive AnnulusPath (q u : ℕ) (x : Height01 E) (P : ℤ → Prop) :
    ℕ → Finset Lattice → ℤ → Prop
  | first {J : Finset Lattice} {K : ℤ} :
    Entry x (vertexBox 0 (2 ^ (q + u))) E 0 J K → vertexBox 0 (2 ^ q) ⊆ J → P K →
    AnnulusPath q u x P 0 J K
  | succ {n : ℕ} {D J : Finset Lattice} {L K : ℤ} :
    AnnulusPath q u x P n D L → Next x D L J K → vertexBox 0 (2 ^ q) ⊆ J → P K →
    AnnulusPath q u x P (n + 1) J K

variable {P : ℤ → Prop}

private theorem AnnulusPath.unique (s : AnnulusPath q u x P n J K) (t : AnnulusPath q u x P n F H) :
    J = F ∧ K = H := by
  induction s generalizing F H with
  | first s _ _ => cases t with | first t _ _ => exact s.unique t
  | succ _ s _ _ ih =>
    cases t with
    | succ t z _ _ => obtain ⟨rfl, rfl⟩ := ih t; exact s.unique z

private theorem AnnulusPath.spec (s : AnnulusPath q u x P n J K) :
    J ⊆ vertexBox 0 (2 ^ (q + u)) ∧ Even K ∧
    Admissible E 0 (fun v => extendHeight E x v = K) J ∧ P K ∧
    (Agrees x y J → AnnulusPath q u y P n J K) := by
  induction s with
  | first s hi hp =>
    obtain ⟨hb, he, hg, hh⟩ := s.spec (y := y)
    exact ⟨hb, he, hg, hp, fun h => .first (hh h) hi hp⟩
  | succ _ s hi hp ih =>
    obtain ⟨hb, _, hg, _, hh⟩ := ih
    exact ⟨s.adm.1.trans hb, s.even, ⟨s.adm.1.trans hg.1, s.level.2⟩, hp,
      fun h => .succ (hh (h.mono s.adm.1)) (s.stable h) hi hp⟩

/-- We count $n$ consecutive maximal essential boundaries between the
boxes of radii $2^q$ and $2^{q+u}$, beginning at first entry. -/
def InAnnulus (q u n : ℕ) (x : Height01 E) : Prop :=
  match n with
  | 0 => True
  | j + 1 => ∃ D L, AnnulusPath q u x (fun _ => True) j D L

private def avoid (q u n : ℕ) : Set (Height01 E) :=
  {x | ∃ D L, AnnulusPath q u x (fun K => ¬ 6 ∣ K) n D L}

private theorem avoid_of_miss (hm : NestedLoss.miss q u x) (h : InAnnulus q u (n + 1) x) :
    x ∈ avoid q u n := by
  have hn {i : ℕ} {J : Finset Lattice} {K : ℤ} (s : AnnulusPath q u x (fun _ => True) i J K)
      (hi : vertexBox 0 (2 ^ q) ⊆ J) : ¬6 ∣ K := by
    intro hk
    obtain ⟨ho, _, hg, _⟩ := s.spec (y := x)
    refine hm ⟨J, ⟨ho, hg.2.1, hg.2.2.1, fun v hv => ⟨(hg.2.2.2 v hv).1, ?_⟩⟩, hi⟩
    have hvE := hg.1 (bd_subset J hv)
    have hb := (hg.2.2.2 v hv).2
    rw [heightGood, dif_pos hvE, dvd_abs]
    change extendHeight E x v = K at hb
    rw [extendHeight, dif_pos hvE] at hb
    rwa [hb]
  obtain ⟨D, L, s⟩ := h
  refine ⟨D, L, ?_⟩
  induction s with
  | first t hi hp => exact .first t hi (hn (.first t hi hp) hi)
  | succ p t hi hp ih => exact .succ ih t hi (hn (.succ p t hi hp) hi)

private def Mirror (x y : Height01 E) (D : Finset Lattice) (L : ℤ) : Prop :=
  ∀ v, extendHeight E y v = if v ∈ D then 2 * L - extendHeight E x v else extendHeight E x v

private theorem reflected (h : Admissible E 0 (fun v => extendHeight E x v = L) D) :
    ∃ y, Mirror x y D L ∧ Agrees x y D := by
  let f := fun v : E => if v.1 ∈ D then 2 * L - x.1 v else x.1 v
  have hb (v : E) (hv : v.1 ∈ bd D) : f v = x.1 v := by
    have he : extendHeight E x v.1 = L := (h.2.2.2 _ hv).2
    rw [extendHeight, dif_pos v.2] at he
    simp only [f, he]
    split <;> omega
  have hf (v : E) (hv : v.1 ∉ D) : f v = x.1 v := if_neg hv
  have he (v w : E) (e : ColoringAdjacent v.1 w.1) : |f v - f w| = 1 := by
    have hs := x.2.1 _ _ e
    by_cases hv : v.1 ∈ D <;> by_cases hw : w.1 ∈ D
    · simpa only [f, if_pos hv, if_pos hw, sub_sub_sub_cancel_left, abs_sub_comm] using hs
    · rwa [hb v (mem_bd_iff.mpr ⟨hv, _, hw, e⟩), hf w hw]
    · rwa [hf v hv, hb w (mem_bd_iff.mpr ⟨hw, _, hv, coloringAdjacent_symm e⟩)]
    · rwa [hf v hv, hf w hw]
  let y : Height01 E := ⟨f, he, fun v hv => by
    have bv : v.1 ∈ bd E := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    rcases query_preserves_interior h.1 bv with hn | hn
    · exact (hf v hn).trans (x.2.2 v hv)
    · exact (hb v hn).trans (x.2.2 v hv)⟩
  have hm : Mirror x y D L := by
    intro v
    by_cases hv : v ∈ E
    · rw [extendHeight, dif_pos hv, extendHeight, dif_pos hv]
    · rw [extendHeight, dif_neg hv, extendHeight, dif_neg hv, if_neg (mt (fun h' => h.1 h') hv)]
  refine ⟨y, hm, ?_⟩
  rintro v (hv | hv)
  · rw [hm, if_neg hv]
  · rw [hm, if_pos (bd_subset D hv), (h.2.2.2 v hv).2]
    omega

private theorem Next.mirror (s : Next x D L J K) (h : Mirror x y D L) :
    Next y D L J (2 * L - K) := by
  have he := s.even
  have hj := s.jump
  rw [Int.even_iff] at he
  rw [abs_eq (by decide : (0 : ℤ) ≤ 2)] at hj
  refine ⟨s.parent, by rw [Int.even_iff]; omega, by rw [abs_eq (by decide : (0 : ℤ) ≤ 2)]; omega,
    ⟨s.adm.1, s.adm.2.1, s.adm.2.2.1, fun v hv => ⟨(s.adm.2.2.2 v hv).1, ?_⟩⟩, ?_⟩
  · dsimp only
    rw [h, if_pos (s.adm.1 (bd_subset J hv)), (s.level.2.2.2 v hv).2]
  · intro I hi
    refine s.largest _ ⟨hi.1, hi.2.1, hi.2.2.1, fun v hv => ⟨(hi.2.2.2 v hv).1, ?_⟩⟩
    have hz : |extendHeight E y v - L| = 2 := (hi.2.2.2 v hv).2
    rw [h, if_pos (hi.1 (bd_subset I hv)), abs_eq (by decide : (0 : ℤ) ≤ 2)] at hz
    dsimp only
    rw [abs_eq (by decide : (0 : ℤ) ≤ 2)]
    omega

/-- Given $n+2$ successive levels avoiding multiples of six, we reflect
inside boundary $n+1$. We keep the first $n+1$ levels and change the last
level $K$ to $2L-K$, where $L$ is the penultimate level. -/
private theorem avoid_reflect (hx : x ∈ avoid q u (n + 1)) :
    ∃ y ∈ avoid q u n \ avoid q u (n + 1),
      ∃ D L, AnnulusPath q u y (fun K => ¬ 6 ∣ K) n D L ∧ Mirror x y D L := by
  obtain ⟨J, K, ht⟩ := hx
  cases ht with
  | @succ _ D _ L _ p s _ hk =>
    obtain ⟨_, he, hg, hl, _⟩ := p.spec (y := x)
    obtain ⟨y, hm, ha⟩ := reflected hg
    have hy := (p.spec (y := y)).2.2.2.2 ha
    refine ⟨y, ⟨⟨D, L, hy⟩, ?_⟩, D, L, hy, hm⟩
    rintro ⟨F, H, hh⟩
    cases hh with
    | succ t z _ hz =>
      obtain ⟨rfl, rfl⟩ := hy.unique t
      have heq := ((s.mirror hm).unique z).2
      have hj := s.jump
      rw [abs_eq (by decide : (0 : ℤ) ≤ 2)] at hj
      rw [Int.even_iff] at he
      omega

/-- From the image we recover the same penultimate domain and level.
Reflecting again, we recover the original height. -/
private theorem avoid_half [Fintype (Height01 E)] :
    2 * (avoid (E := E) q u (n + 1)).ncard ≤ (avoid (E := E) q u n).ncard := by
  let A : Set (Height01 E) := avoid q u (n + 1)
  let B : Set (Height01 E) := avoid q u n
  have hsub : A ⊆ B := by
    rintro x ⟨J, K, h⟩
    cases h with
    | succ t _ _ _ => exact ⟨_, _, t⟩
  have h (x : A) : ∃ y : ↥(B \ A),
      ∃ D L, AnnulusPath q u y.1 (fun K => ¬ 6 ∣ K) n D L ∧ Mirror x.1 y.1 D L := by
    obtain ⟨y, hy, ht⟩ := avoid_reflect x.2
    exact ⟨⟨y, hy⟩, ht⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro x z hz
    obtain ⟨D, L, hs, hm⟩ := hf x
    obtain ⟨F, H, ht, hn⟩ := hf z
    rw [hz] at hs hm
    obtain ⟨rfl, rfl⟩ := hs.unique ht
    apply Subtype.ext
    apply Subtype.ext
    funext v
    have he := (hm v.1).symm.trans (hn v.1)
    rw [extendHeight, dif_pos v.2, extendHeight, dif_pos v.2] at he
    by_cases hv : v.1 ∈ D
    · rw [if_pos hv, if_pos hv] at he
      exact sub_right_injective he
    · rwa [if_neg hv, if_neg hv] at he
  have hcard : A.ncard ≤ (B \ A).ncard := Nat.card_le_card_of_injective f hi
  change 2 * A.ncard ≤ B.ncard
  have := Set.ncard_sdiff_add_ncard_of_subset hsub
  omega

private theorem prob_card {X : Type} [Fintype X] [Nonempty X] (A : Set X) :
    probability (PMF.uniformOfFintype X) A = (A.ncard : ℝ) / Fintype.card X := by
  rw [probability_eq_toOuterMeasure_toReal, PMF.toOuterMeasure_uniformOfFintype_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Set.fintypeCard_eq_ncard]

private theorem avoid_le [Fintype (Height01 E)] [Nonempty (Height01 E)] (n : ℕ) :
    probability (PMF.uniformOfFintype (Height01 E)) (avoid q u n) ≤ 1 / (2 ^ n : ℝ) := by
  induction n with
  | zero => simpa using probability_le_one (PMF.uniformOfFintype (Height01 E)) (avoid q u 0)
  | succ n ih =>
    rw [pow_succ, ← div_div, le_div_iff₀ (by norm_num)]
    refine le_trans ?_ ih
    rw [prob_card, prob_card, div_mul_eq_mul_div, mul_comm]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (avoid_half (E := E) (q := q)
      (u := u) (n := n))) (by positivity)

/-- A missing boundary at a multiple of six requires either too few
essential boundaries in the annulus or avoidance of all multiples of six
by the first $n+1$ such boundary levels. -/
theorem probability_miss_le [Fintype (Height01 E)] [Nonempty (Height01 E)] (q u n : ℕ) :
    probability (PMF.uniformOfFintype (Height01 E)) {x | NestedLoss.miss q u x} ≤
      probability (PMF.uniformOfFintype (Height01 E)) {x | ¬ InAnnulus q u (n + 1) x} +
        1 / (2 ^ n : ℝ) := by
  let A := {x : Height01 E | ¬ InAnnulus q u (n + 1) x}
  have h : {x : Height01 E | NestedLoss.miss q u x} ⊆ A ∪ avoid q u n :=
    fun _ hm => or_iff_not_imp_left.mpr fun h => avoid_of_miss hm (not_not.mp h)
  refine le_trans ?_ (add_le_add le_rfl (avoid_le (E := E) (q := q) (u := u) n))
  rw [prob_card, prob_card, prob_card, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast
    ((Set.ncard_le_ncard h).trans (Set.ncard_union_le _ _))) (by positivity)

private def staysSmall (q u n : ℕ) : Set (Height01 E) :=
  {x | ∃ D L, AnnulusPath q u x (fun K => |K| ≤ 2) n D L}

private theorem reflect_small_step
    (p : AnnulusPath q u x (fun K => |K| ≤ 2) n D L) (hL : L ≠ 0)
    (s : Next x D L J K) (hK : |K| ≤ 2) :
    ∃ y, AnnulusPath q u y (fun K => |K| ≤ 2) n D L ∧
      y ∉ staysSmall q u (n + 1) ∧ Mirror x y D L := by
  obtain ⟨_, he, hg, hl, _⟩ := p.spec (y := x)
  have heK := s.even
  have hstep := s.jump
  rw [Int.even_iff] at he heK
  rw [abs_le] at hl hK
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)] at hstep
  have hKzero : K = 0 := by omega
  obtain ⟨y, hm, ha⟩ := reflected hg
  have hy := (p.spec (y := y)).2.2.2.2 ha
  refine ⟨y, hy, ?_, hm⟩
  rintro ⟨F, H, ht⟩
  cases ht with
  | succ t u _ hH =>
    obtain ⟨rfl, rfl⟩ := hy.unique t
    have hlevel := ((s.mirror hm).unique u).2
    rw [abs_le] at hH
    omega

/-- Among two successive steps staying in the interval $[-2,2]$ one
starts at a nonzero level. Reflection there takes the walk out of the interval. -/
private theorem staysSmall_half [Fintype (Height01 E)] :
    2 * (staysSmall (E := E) q u (n + 2)).ncard ≤ (staysSmall (E := E) q u n).ncard := by
  let A : Set (Height01 E) := staysSmall q u (n + 2)
  let B : Set (Height01 E) := staysSmall q u n
  let C : Set (Height01 E) := staysSmall q u (n + 1)
  have hAC : A ⊆ C := by
    rintro x ⟨J, K, p⟩
    cases p with | succ p _ _ _ => exact ⟨_, _, p⟩
  have hCB : C ⊆ B := by
    rintro x ⟨J, K, p⟩
    cases p with | succ p _ _ _ => exact ⟨_, _, p⟩
  have himage (x : A) : ∃ y : ↥(B \ A), ∃ D L,
      Mirror x.1 y.1 D L ∧
      ((y.1 ∈ C ∧ AnnulusPath q u y.1 (fun K => |K| ≤ 2) (n + 1) D L) ∨
        (y.1 ∉ C ∧ AnnulusPath q u y.1 (fun K => |K| ≤ 2) n D L)) := by
    obtain ⟨J, K, p⟩ := x.2
    cases p with
    | @succ _ F _ H _ p s _ hK =>
      by_cases hH : H = 0
      · cases p with
        | @succ _ G _ H' _ p s' _ hHsmall =>
          have hj := s'.jump
          have hn : H' ≠ 0 := by
            intro he
            rw [hH, he, sub_zero, abs_zero] at hj
            omega
          obtain ⟨y, hy, hyC, hm⟩ := reflect_small_step p hn s' hHsmall
          exact ⟨⟨y, ⟨⟨_, _, hy⟩, fun h => hyC (hAC h)⟩⟩, _, _, hm, Or.inr ⟨hyC, hy⟩⟩
      · obtain ⟨y, hy, hyA, hm⟩ := reflect_small_step p hH s hK
        exact ⟨⟨y, ⟨hCB ⟨_, _, hy⟩, hyA⟩⟩, _, _, hm, Or.inl ⟨⟨_, _, hy⟩, hy⟩⟩
  choose f hf using himage
  have hi : Function.Injective f := by
    intro x z hz
    obtain ⟨D, L, hm, hp⟩ := hf x
    obtain ⟨F, H, hn, hq⟩ := hf z
    rw [hz] at hm hp
    have heq : D = F ∧ L = H := by
      rcases hp with ⟨hp, hs⟩ | ⟨hp, hs⟩ <;> rcases hq with ⟨hq, ht⟩ | ⟨hq, ht⟩
      · exact hs.unique ht
      · exact (hq hp).elim
      · exact (hp hq).elim
      · exact hs.unique ht
    obtain ⟨rfl, rfl⟩ := heq
    apply Subtype.ext
    apply Subtype.ext
    funext v
    have he := (hm v.1).symm.trans (hn v.1)
    rw [extendHeight, dif_pos v.2, extendHeight, dif_pos v.2] at he
    by_cases hv : v.1 ∈ D
    · rw [if_pos hv, if_pos hv] at he
      exact sub_right_injective he
    · rwa [if_neg hv, if_neg hv] at he
  have hcard : A.ncard ≤ (B \ A).ncard := Nat.card_le_card_of_injective f hi
  change 2 * A.ncard ≤ B.ncard
  have := Set.ncard_sdiff_add_ncard_of_subset (hAC.trans hCB)
  omega

private theorem staysSmall_le [Fintype (Height01 E)] [Nonempty (Height01 E)] (m : ℕ) :
    probability (PMF.uniformOfFintype (Height01 E)) (staysSmall q u (2 * m)) ≤
      1 / (2 ^ m : ℝ) := by
  induction m with
  | zero => simpa using probability_le_one (PMF.uniformOfFintype (Height01 E)) (staysSmall q u 0)
  | succ m ih =>
    rw [Nat.mul_succ, pow_succ, ← div_div, le_div_iff₀ (by norm_num)]
    refine le_trans ?_ ih
    rw [prob_card, prob_card, div_mul_eq_mul_div, mul_comm]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (staysSmall_half (E := E)
      (q := q) (u := u) (n := 2 * m))) (by positivity)

/-- Using the number of essential boundaries, we bound the probability that
every surrounding boundary has height in $[-2,2]$. -/
theorem probability_no_large_boundary_le [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (q u m : ℕ) :
    probability (PMF.uniformOfFintype (Height01 E)) {x |
      ¬ ∃ D L, Admissible E 0 (fun v => extendHeight E x v = L) D ∧
        vertexBox 0 (2 ^ q) ⊆ D ∧ 4 ≤ |L|} ≤
      probability (PMF.uniformOfFintype (Height01 E)) {x | ¬ InAnnulus q u (2 * m + 1) x} +
        1 / (2 ^ m : ℝ) := by
  let A : Set (Height01 E) := {x | ¬ InAnnulus q u (2 * m + 1) x}
  have hsub : {x : Height01 E |
      ¬ ∃ D L, Admissible E 0 (fun v => extendHeight E x v = L) D ∧
        vertexBox 0 (2 ^ q) ⊆ D ∧ 4 ≤ |L|} ⊆ A ∪ staysSmall q u (2 * m) := by
    rintro x hx
    by_cases hA : x ∈ A
    · exact Or.inl hA
    obtain ⟨D, L, p⟩ := not_not.mp hA
    have hsmall {j : ℕ} {J : Finset Lattice} {K : ℤ}
        (s : AnnulusPath q u x (fun _ => True) j J K)
        (hJ : vertexBox 0 (2 ^ q) ⊆ J) : |K| ≤ 2 := by
      obtain ⟨_, he, hg, _, _⟩ := s.spec (y := x)
      have hn : ¬ 4 ≤ |K| := fun h => hx ⟨J, K, hg, hJ, h⟩
      have hlt := abs_lt.mp (lt_of_not_ge hn)
      rw [Int.even_iff] at he
      rw [abs_le]
      omega
    have hpath {j : ℕ} {J : Finset Lattice} {K : ℤ}
        (s : AnnulusPath q u x (fun _ => True) j J K) :
        AnnulusPath q u x (fun K => |K| ≤ 2) j J K := by
      induction s with
      | first s hJ _ => exact .first s hJ (hsmall (.first s hJ trivial) hJ)
      | succ p s hJ _ ih => exact .succ ih s hJ (hsmall (.succ p s hJ trivial) hJ)
    exact Or.inr ⟨D, L, hpath p⟩
  refine le_trans ?_ (add_le_add le_rfl (staysSmall_le (E := E) (q := q) (u := u) m))
  rw [prob_card, prob_card, prob_card, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast
    ((Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _))) (by positivity)

end SquareIce.RaySpinka.SelectedZero
