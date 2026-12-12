import SquareIce.RaySpinka.Estimates.LoopDomain
import SquareIce.RaySpinka.Estimates.FirstBelow

set_option autoImplicit false
set_option warningAsError true

/-!
# Successive essential domains meeting the exterior of a box

For the upper bound in Ray–Spinka, Proposition 4.1, we compare the number
of essential loops meeting an annulus with the number of successive maximal
domains whose outermost loops reach outside the inner box.
-/

open SquareIce InfiniteVolume
namespace SquareIce.RaySpinka.SelectedZero
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel MaximalEvenDomain EvenDomainPadding DiagonalLoop

variable {D E A : Finset Lattice} {x : Height01 D} {k R n r : ℕ} {L K : ℤ}

/-- At each of the first $n$ steps, the boundary of the maximal domain
contains a simple diagonal loop enclosing a vertex outside the box of radius $k$. -/
def Reaches (k : ℕ) {D : Finset Lattice} (x : Height01 D) : ℕ → Finset Lattice → ℤ → Prop
  | 0, _, _ => True
  | n + 1, A, L => ∃ F K, Next x A L F K ∧
      (∃ γ : DiagonalLoop, Eligible x A L γ K ∧ ¬ γ.enclosed ⊆ vertexBox 0 k ∧
        ∀ z ∈ γ.walk.support, corner z ∈ bd F) ∧ Reaches k x n F K

private theorem inward {z : Lattice} (hz : z ≠ 0) :
    ∃ v, ColoringAdjacent v z ∧ v.1.natAbs + v.2.natAbs < z.1.natAbs + z.2.natAbs := by
  obtain ⟨a, b⟩ := z
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact ⟨(a + 1, b), Or.inr (Or.inl rfl), by dsimp; omega⟩
  · have hb : b ≠ 0 := fun h => hz (Prod.ext ha h)
    rcases hb.lt_or_gt with hb | hb
    · exact ⟨(a, b + 1), Or.inr (Or.inr (Or.inr rfl)), by dsimp; omega⟩
    · exact ⟨(a, b - 1), Or.inr (Or.inr (Or.inl (by simp [north]))), by dsimp; omega⟩
  · exact ⟨(a - 1, b), Or.inl (by simp [east]), by dsimp; omega⟩

/-- The origin is strictly inside the loop. Its neighbours have odd
parity, so none of them belongs to the internal boundary either. -/
private theorem first_box {γ : DiagonalLoop} (h : Eligible x A L γ K) :
    vertexBox 0 1 ⊆ γ.enclosed := by
  have neighbour {v : Lattice} (e : ColoringAdjacent 0 v) : v ∈ γ.enclosed := by
    by_contra hn
    have hb : 0 ∈ bd γ.enclosed := mem_bd_iff.mpr ⟨h.origin, v, hn, e⟩
    have h0 : corner 0 = 0 := by simp [corner]
    exact h.strict ((γ.support_iff 0).mpr (h0.symm ▸ hb))
  intro z hz
  by_cases h0 : z = 0
  · exact h0.symm ▸ h.origin
  obtain ⟨w, e, hw⟩ := inward h0
  by_cases hw0 : w = 0
  · subst w
    exact neighbour e
  obtain ⟨v, f, hv⟩ := inward hw0
  have hv0 : v = 0 := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero] at hz ⊢
    omega
  subst v
  by_contra hn
  obtain ⟨a, _, he⟩ := γ.boundary (mem_bd_iff.mpr ⟨neighbour f, z, hn, e⟩)
  exact (evenVertex_iff_not_of_adjacent f).mp (by simp [EvenVertex]) (he.symm ▸ corner_even a)

/-- We fill the loop in the current parent, keeping the height defined
on the original domain. -/
private theorem filled {γ : DiagonalLoop} (hE : FiniteSimplyConnected E)
    (h : Eligible x E L γ K) :
    ∃ G, Admissible E 0 (fun v => extendHeight D x v = K) G ∧ γ.enclosed ⊆ G := by
  obtain ⟨a, ha⟩ := hE.complement.1
  exact ⟨_, admissible_fill hE ha h.sub h.origin (fill_subset _ _ _) h.level, subset_fill h.sub a⟩

/-- While the count is positive, the first enclosure reaches outside
the inner box, even if the first loop was skipped. -/
private theorem first_reaching (hc : CountAtLeast (Intersects k R) x n A L) (hn : 0 < n) :
    ∃ γ K, Outermost x A L γ K ∧ ¬ γ.enclosed ⊆ vertexBox 0 k ∧
      CountAtLeast (Intersects k R) x (n - 1) γ.enclosed K := by
  induction hc with
  | zero => omega
  | @take _ _ _ _ γ ho hi ht _ =>
    obtain ⟨z, hz, _, hout⟩ := hi
    exact ⟨_, _, ho, fun h => hout (h (bd_subset _ ((γ.support_iff z).mp hz))), ht⟩
  | skip ho _ ih =>
    obtain ⟨_, _, hd, hout, ht⟩ := ih hn
    exact ⟨_, _, ho, fun h => hout (hd.1.sub.trans h), .skip hd ht⟩

/-- Given an outermost loop in an intermediate set $A$, we identify its
level and vertices on the boundary of the next maximal domain in $E$. -/
private theorem outermost_next {γ : DiagonalLoop} (ho : Outermost x A L γ K)
    (hE : FiniteSimplyConnected E) (hed : E ⊆ D) (hl : Even L)
    (hb : ∀ v ∈ bd E, extendHeight D x v = L) (hae : A ⊆ E)
    (hcap : ∀ B H, Next x E L B H → B ⊆ A) :
    ∃ F, Next x E L F K ∧ γ.enclosed ⊆ F ∧ ∀ z ∈ γ.walk.support, corner z ∈ bd F := by
  have hγ : Eligible x E L γ K := { ho.1 with sub := ho.1.sub.trans hae }
  obtain ⟨G, hg, hi⟩ := filled hE hγ
  obtain ⟨F, H, s, hf⟩ := next_enclosing hE hed hl hb hg hγ.jump.ge
  have hgf := hi.trans hf
  obtain ⟨δ, hd, _, hs⟩ := exists_outermost s (hcap _ _ s) hae ((first_box hγ).trans hgf)
  obtain ⟨_, rfl, he⟩ := ho.unique hd
  exact ⟨F, s, hgf, fun z hz => hs z ((he z).mp hz)⟩

private theorem reaches_in_parent (hc : CountAtLeast (Intersects k R) x n A L)
    (hE : FiniteSimplyConnected E) (hed : E ⊆ D) (hl : Even L)
    (hb : ∀ v ∈ bd E, extendHeight D x v = L) (hae : A ⊆ E)
    (hcap : ∀ B H, Next x E L B H → B ⊆ A) : Reaches k x n E L := by
  induction n generalizing E A L with
  | zero => trivial
  | succ n ih =>
    obtain ⟨γ, K, ho, hout, ht⟩ := first_reaching hc (Nat.succ_pos _)
    obtain ⟨F, s, hgf, hbd⟩ := outermost_next ho hE hed hl hb hae hcap
    have hγ : Eligible x E L γ K := { ho.1 with sub := ho.1.sub.trans hae }
    exact ⟨F, K, s, ⟨γ, hγ, hout, hbd⟩, ih ht s.level.2.2.1 (s.level.1.trans hed) s.even
      (fun v hv => (s.level.2.2.2 v hv).2) hgf (fun _ _ t => next_inside s t hγ.origin hbd)⟩

theorem reaches_of_count (hD : FiniteSimplyConnected D) (he : EvenBoundary D)
    (hc : CountAtLeast (Intersects k R) x n D 0) : Reaches k x n D 0 := by
  refine reaches_in_parent hc hD (Finset.Subset.refl _) Even.zero ?_
    (Finset.Subset.refl _) (fun _ _ s => s.level.1)
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  rw [extendHeight, dif_pos w.2]
  exact height_boundary_zero he x w hw

/-- Along a nearest-neighbour path to a point outside the parent, we
must leave each successive domain at a different step. In the last
domain even the four neighbours of the origin are still inside. -/
private theorem outside_distance {z : Lattice} (h : Reaches k x n A L) (hn : 0 < n)
    (hz : z ∉ A) (hb : ∀ v ∈ bd A, extendHeight D x v = L) :
    n + 2 ≤ z.1.natAbs + z.2.natAbs := by
  induction n generalizing z A L with
  | zero => omega
  | succ n ih =>
    obtain ⟨F, K, s, ⟨γ, hγ, _, _⟩, ht⟩ := h
    have hz0 : z ≠ 0 := fun he => hz (he.symm ▸ s.level.1 s.level.2.1)
    obtain ⟨v, e, hv⟩ := inward hz0
    have hnot : v ∉ F := by
      intro hf
      have hfa := mem_bd_iff.mpr ⟨s.level.1 hf, z, hz, e⟩
      have hff : v ∈ bd F := mem_bd_iff.mpr ⟨hf, z, fun h => hz (s.level.1 h), e⟩
      have he := (s.level.2.2.2 v hff).2.symm.trans (hb v hfa)
      have hj := s.jump
      rw [he, sub_self, abs_zero] at hj
      contradiction
    by_cases hn' : 0 < n
    · have hd := ih ht hn' hnot (fun w hw => (s.level.2.2.2 w hw).2)
      omega
    obtain ⟨G, hg, hi⟩ := filled s.parent hγ
    have hgf : G ⊆ F := by
      refine s.largest _ ⟨hg.1, hg.2.1, hg.2.2.1, fun w hw => ⟨(hg.2.2.2 w hw).1, ?_⟩⟩
      dsimp only
      rw [(hg.2.2.2 w hw).2, s.jump]
    have hout : v ∉ vertexBox 0 1 := fun h => hnot (hgf (hi (first_box hγ h)))
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero, Prod.snd_zero] at hout
    omega

/-- If the box of radius $r+1$ is not contained in the parent domain,
we can take at most $2r$ successive essential steps. -/
theorem Reaches.le_of_missing (h : Reaches k x n A L) (hm : ¬ vertexBox 0 (r + 1) ⊆ A)
    (hb : ∀ v ∈ bd A, extendHeight D x v = L) : n ≤ 2 * r := by
  by_cases hn : 0 < n
  · obtain ⟨z, hz, hz'⟩ := Finset.not_subset.mp hm
    have hd := outside_distance h hn hz' hb
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero, Prod.snd_zero] at hz
    omega
  · omega

variable {s T : ℕ}

private theorem Reaches.pred (h : Reaches k x n A L) : Reaches k x (n - 1) A L := by
  induction n generalizing A L with
  | zero => exact h
  | succ n ih =>
    cases n with
    | zero => trivial
    | succ n =>
      obtain ⟨F, K, a, hγ, ht⟩ := h
      exact ⟨F, K, a, hγ, ih ht⟩

/-- While the box is contained in the current domain, we follow all
successive outermost loops. A counted vertex on the next boundary
forces entry at that step. -/
private theorem entry_in_parent (ht : T < 2 ^ (s + 1))
    (hc : CountAtLeast (Intersects k T) x n A L) (hn : 0 < n)
    (hE : FiniteSimplyConnected E) (hed : E ⊆ D) (hl : Even L)
    (hb : ∀ v ∈ bd E, extendHeight D x v = L) (hae : A ⊆ E)
    (hcap : ∀ B H, Next x E L B H → B ⊆ A) (hbox : vertexBox 0 (2 ^ (s + 1)) ⊆ E) :
    ∃ F K, FirstBelowFrom x s E L F K ∧ Reaches k x (n - 1) F K := by
  induction hc generalizing E with
  | zero => omega
  | take ho hi h _ =>
    obtain ⟨F, a, hγ, hs⟩ := outermost_next ho hE hed hl hb hae hcap
    obtain ⟨z, hz, hzt, _⟩ := hi
    have hm : ¬ vertexBox 0 (2 ^ (s + 1)) ⊆ F :=
      fun hF => outside_inner_box (hs z hz) ((vertexBox_subset_vertexBox 0 ht).trans hF) hzt
    exact ⟨F, _, .step hbox a (.here hm), reaches_in_parent h a.level.2.2.1
      (a.level.1.trans hed) a.even (fun v hv => (a.level.2.2.2 v hv).2) hγ
      (fun _ _ b => next_inside a b ho.1.origin hs)⟩
  | @skip m A L K γ ho h ih =>
    obtain ⟨F, a, hγ, hs⟩ := outermost_next ho hE hed hl hb hae hcap
    have hfd := a.level.1.trans hed
    have hbf (v) (hv : v ∈ bd F) := (a.level.2.2.2 v hv).2
    have hnext (B H) (b : Next x F K B H) := next_inside a b ho.1.origin hs
    by_cases hf : vertexBox 0 (2 ^ (s + 1)) ⊆ F
    · obtain ⟨G, H, e, hr⟩ := ih hn a.level.2.2.1 hfd a.even hbf hγ hnext hf
      exact ⟨G, H, .step hbox a e, hr⟩
    · exact ⟨F, K, .step hbox a (.here hf),
        (reaches_in_parent h a.level.2.2.1 hfd a.even hbf hγ hnext).pred⟩

/-- Of $n+1$ counted loops, at least $n$ successive loops still reach
outside the inner box after the first entry. -/
theorem reaches_at_entry (hD : FiniteSimplyConnected D) (he : EvenBoundary D)
    (ht : T < 2 ^ (s + 1)) (h : CountAtLeast (Intersects k T) x (n + 1) D 0) :
    ∃ F K, FirstBelow x s F K ∧ Reaches k x n F K := by
  by_cases hbox : vertexBox 0 (2 ^ (s + 1)) ⊆ D
  · refine entry_in_parent ht h (Nat.succ_pos _) hD (Finset.Subset.refl _) Even.zero ?_
      (Finset.Subset.refl _) (fun _ _ a => a.level.1) hbox
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rw [extendHeight, dif_pos w.2]
    exact height_boundary_zero he x w hw
  · exact ⟨D, 0, FirstBelowFrom.here hbox, (reaches_of_count hD he h).pred⟩

end SquareIce.RaySpinka.SelectedZero
