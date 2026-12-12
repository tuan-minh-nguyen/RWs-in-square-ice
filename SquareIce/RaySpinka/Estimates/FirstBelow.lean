import SquareIce.RaySpinka.Estimates.AnnulusEntry

set_option autoImplicit false
set_option warningAsError true

/-!
# A restart at a prescribed dyadic scale

We follow Step 3 of Ray–Spinka, Proposition 4.1, (4.2). We retain the
first maximal domain missing part of the box of radius $2^{s+1}$.
For the deterministic comparison we choose the smallest available $s$
above the middle scale. Only the first entrance at fixed $s$ is used
when conditioning on the exterior.
-/

open SquareIce InfiniteVolume
namespace SquareIce.RaySpinka.SelectedZero
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel MaximalEvenDomain DiagonalLoop EvenDomainPadding

variable {D I B F G A : Finset Lattice} {x y : Height01 D} {L K H : ℤ}
variable {q u t s i n m : ℕ}

/-- We may start at any maximal domain and at its current boundary level. -/
inductive FirstBelowFrom (x : Height01 D) (s : ℕ) :
    Finset Lattice → ℤ → Finset Lattice → ℤ → Prop
  | here {I : Finset Lattice} {L : ℤ} :
      ¬ vertexBox 0 (2 ^ (s + 1)) ⊆ I → FirstBelowFrom x s I L I L
  | step {I B F : Finset Lattice} {L H K : ℤ} :
      vertexBox 0 (2 ^ (s + 1)) ⊆ I → Next x I L B H →
      FirstBelowFrom x s B H F K → FirstBelowFrom x s I L F K

/-- The initial domain at level zero is also a possible stopping domain. -/
def FirstBelow (x : Height01 D) (s : ℕ) (F : Finset Lattice) (K : ℤ) : Prop :=
  FirstBelowFrom x s D 0 F K

private theorem FirstBelowFrom.unique (h : FirstBelowFrom x s I L F K)
    (g : FirstBelowFrom x s I L G H) : F = G ∧ K = H := by
  induction h with
  | here hn =>
    cases g with
    | here => exact ⟨rfl, rfl⟩
    | step => contradiction
  | step _ a _ ih =>
    cases g with
    | here => contradiction
    | step _ b hb =>
      obtain ⟨rfl, rfl⟩ := a.unique b
      exact ih hb

theorem FirstBelow.unique (h : FirstBelow x s F K) (g : FirstBelow x s G H) :
    F = G ∧ K = H :=
  FirstBelowFrom.unique h g

private theorem FirstBelowFrom.spec (h : FirstBelowFrom x s I L F K) :
    F ⊆ I ∧ ¬ vertexBox 0 (2 ^ (s + 1)) ⊆ F ∧ (Even L → Even K) ∧
    (Admissible D 0 (fun v => extendHeight D x v = L) I →
      Admissible D 0 (fun v => extendHeight D x v = K) F) ∧
    (∀ y, Agrees x y F → FirstBelowFrom y s I L F K) := by
  induction h with
  | here hn => exact ⟨Finset.Subset.refl _, hn, id, id, fun _ _ => .here hn⟩
  | step hb a _ ih =>
    obtain ⟨hf, hn, he, ha, hs⟩ := ih
    exact ⟨hf.trans a.level.1, hn, fun _ => he a.even,
      fun hi => ha ⟨a.level.1.trans hi.1, a.level.2⟩,
      fun y hy => .step hb (a.stable (hy.mono hf)) (hs y hy)⟩

theorem FirstBelow.missing (h : FirstBelow x s F K) : ¬ vertexBox 0 (2 ^ (s + 1)) ⊆ F :=
  (FirstBelowFrom.spec h).2.1

theorem FirstBelow.even (h : FirstBelow x s F K) : Even K :=
  (FirstBelowFrom.spec h).2.2.1 Even.zero

theorem FirstBelow.stable (h : FirstBelow x s F K) (ha : Agrees x y F) : FirstBelow y s F K :=
  (FirstBelowFrom.spec h).2.2.2.2 y ha

theorem FirstBelow.admissible (h : FirstBelow x s F K)
    (hD : FiniteSimplyConnected D) (he : EvenBoundary D) (ho : (0 : Lattice) ∈ D) :
    Admissible D 0 (fun v => extendHeight D x v = K) F := by
  apply (FirstBelowFrom.spec h).2.2.2.1
  refine ⟨Finset.Subset.refl _, ho, hD, ?_⟩
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  refine ⟨he _ hw, ?_⟩
  change extendHeight D x w.1 = 0
  rw [extendHeight, dif_pos w.2]
  exact height_boundary_zero he x w hw

private theorem box_mono {a b : ℕ} (hab : a ≤ b) :
    vertexBox 0 (2 ^ a) ⊆ vertexBox 0 (2 ^ b) :=
  vertexBox_subset_vertexBox _ (Nat.pow_le_pow_right (by decide) hab)

/-- We can restart at the first entrance for $s$ before testing a smaller scale. -/
private theorem FirstBelowFrom.append (h : FirstBelowFrom x s I L F K) (hi : i ≤ s)
    (g : FirstBelowFrom x i F K G H) : FirstBelowFrom x i I L G H := by
  induction h with
  | here => exact g
  | step hb a _ ih => exact .step ((box_mono (Nat.succ_le_succ hi)).trans hb) a (ih g)

private theorem exact_scale (h : vertexBox 0 (2 ^ t) ⊆ I) :
    ∃ i ≥ t, vertexBox 0 (2 ^ i) ⊆ I ∧ ¬ vertexBox 0 (2 ^ (i + 1)) ⊆ I := by
  refine ⟨enclosedDyadicExponent I 0, le_enclosedDyadicExponent h,
    vertexBox_enclosedDyadicExponent ((box_mono (Nat.zero_le _)).trans h), ?_⟩
  exact fun h' => (Nat.not_succ_le_self _) (le_enclosedDyadicExponent h')

/-- If no smaller scale between $t$ and $s$ occurs, every subsequent
domain still enclosing the box at scale $t$ encloses the one at $s$. -/
private theorem retain_scale (hbox : vertexBox 0 (2 ^ s) ⊆ F)
    (hmin : ∀ i, t ≤ i → i < s → ∀ G H, FirstBelowFrom x i F K G H →
      ¬ vertexBox 0 (2 ^ i) ⊆ G)
    (h : HasEssentialBoundaries t x (m + n) F K) :
    HasEssentialBoundaries s x m F K := by
  induction m generalizing F K with
  | zero => exact hbox
  | succ m ih =>
    rw [Nat.succ_add] at h
    obtain ⟨B, H, a, ht⟩ := h
    obtain ⟨i, hi, hb, hn⟩ := exact_scale (contains_box ht)
    have hsi : s ≤ i := by
      by_contra! hlt
      exact hmin i hi hlt B H (.step ((box_mono hlt).trans hbox) a (.here hn)) hb
    refine ⟨B, H, a, ih ((box_mono hsi).trans hb) ?_ ht⟩
    exact fun j hj hj' G L hg => hmin j hj hj' G L (.step ((box_mono hj').trans hbox) a hg)

private theorem enlarge {r R T : ℕ} (h : CountAtLeast (Contained r R) x n F K)
    (ht : R ≤ T) : CountAtLeast (Contained r T) x n F K := by
  exact h.mono le_rfl (fun _ hp z hz =>
    ⟨vertexBox_subset_vertexBox _ ht (hp z hz).1, (hp z hz).2⟩)

/-- We count intersections in the stopping domain. For the other
alternative we prepend all the earlier outermost loops without
counting them. -/
private theorem count_at_entry (e : FirstBelowFrom x s I L F K)
    (h : HasEssentialBoundaries (q + 1) x (m + n) F K)
    (had : A ⊆ I) (ha : ∀ B H, Next x I L B H → B ⊆ A) :
    CountAtLeast (Intersects (2 ^ (s - 1)) (2 ^ (s + 1))) x m F K ∨
      CountAtLeast (Contained (2 ^ q) (2 ^ (s - 1))) x n A L := by
  induction e generalizing A with
  | here hn =>
    exact count_split (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self q))
      (Nat.pow_lt_pow_right (by decide) (by omega)) hn h (by omega)
      (Finset.Subset.refl _) (fun _ _ a => a.level.1) had ha
  | step _ a g ih =>
    have hb := (box_mono (Nat.zero_le _)).trans ((contains_box h).trans g.spec.1)
    obtain ⟨γ, ho, hγ, hs⟩ := exists_outermost a (ha _ _ a) had hb
    rcases ih h hγ (fun _ _ b => next_inside a b ho.1.origin hs) with hm | hn
    · exact Or.inl hm
    · exact Or.inr (.skip ho hn)

/-- On the lower-tail event, at a suitable fixed entrance either few
maximal domains surround the indicated inner box or many outermost
simple loops intersect an annulus of width two dyadic scales. -/
theorem bad_count_entry (m : ℕ → ℕ) (hu : 4 ≤ u)
    (hbox : vertexBox 0 (2 ^ (q + u)) ⊆ D)
    (hbad : ¬ CountAtLeast (Contained (2 ^ q) (2 ^ (q + u))) x n D 0) :
    ∃ s ≥ q + u / 2, ∃ F K, FirstBelow x s F K ∧ vertexBox 0 (2 ^ s) ⊆ F ∧
      (¬ HasEssentialBoundaries (if s ≤ q + u then q + 1 else q + u / 2)
          x (m (s - q) + n) F K ∨
        CountAtLeast (Intersects (2 ^ (s - 1)) (2 ^ (s + 1))) x (m (s - q)) F K) := by
  classical
  let t := q + u / 2
  let P := fun s => t ≤ s ∧ ∃ F K, FirstBelow x s F K ∧ vertexBox 0 (2 ^ s) ⊆ F
  have he : ∃ s, P s := by
    obtain ⟨s, hs, hb, hn⟩ := exact_scale hbox
    exact ⟨s, by unfold t; omega, D, 0, FirstBelowFrom.here hn, hb⟩
  let s := Nat.find he
  obtain ⟨hs, F, K, hf, hb⟩ := (show P s from Nat.find_spec he)
  refine ⟨s, hs, F, K, hf, hb, or_iff_not_imp_right.mpr ?_⟩
  intro hn h
  split at h
  next hle =>
    rcases count_at_entry hf h (Finset.Subset.refl _) (fun _ _ a => a.level.1) with hm | hc
    · exact hn hm
    · exact hbad (enlarge hc (Nat.pow_le_pow_right (by decide) (by omega)))
  next hgt =>
    have ha : HasEssentialBoundaries s x (m (s - q)) F K := by
      apply retain_scale hb _ h
      intro i hi hlt G H g hg
      exact (Nat.find_min he hlt) ⟨hi, G, H, FirstBelowFrom.append hf hlt.le g, hg⟩
    have hp : 2 ^ 2 * 2 ^ (s - 1) = (2 : ℕ) ^ (s + 1) := by
      rw [← pow_add, show 2 + (s - 1) = s + 1 by omega]
    apply hn
    rw [← hp]
    exact essentialIntersections_of_boundaries (Nat.pow_lt_pow_right (by decide) (by omega))
      (hp.symm ▸ hf.missing) ha

end SquareIce.RaySpinka.SelectedZero
