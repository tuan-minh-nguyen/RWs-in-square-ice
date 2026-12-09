import SquareIce.SixVertexCylinderAlternatingExploration

/-!
# Separation of the high crossings after revealing low clusters

We raise the other low faces above the interface while preserving unit
increments and all prescribed crossings. The two signed cylinder paths in
the intervening bottom arcs separate the high starts. Using this separation,
we identify distinct unrevealed components for the high crossings and
write the conditional probability as a product indexed by their starts.
Counting component faces on the given rows proves the corresponding
small-width selection. We also lift the unrevealed faces and the adjacent
fixed faces to the planar lattice, preserving rows and edge adjacency.
The component height law has height two on its edge boundary.

We use the exploration of Duminil-Copin, Karrila, Manolescu and Oulamara,
DOI 10.4171/JEMS/1436, Section 4.2 and Lemma 4.3.
-/

set_option autoImplicit false
set_option warningAsError true

open Finset
open SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

open CylinderHalfEdge
open scoped Classical

noncomputable section
variable {N m k : ℕ}

private def raiseLow (z : ℤ) : ℤ :=
  if z ≤ 1 then 2 + z % 2 else z

private theorem raiseLow_step {x y : ℤ} (h : |x - y| = 1) :
    |raiseLow x - raiseLow y| = 1 := by
  have hd := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h
  rw [abs_eq (by decide : (0 : ℤ) ≤ 1)]
  unfold raiseLow
  split_ifs <;> rcases hd with hd | hd <;> omega

private def raiseOutsideLowerCluster (f : Fin (N + 1) → Fin (m + 2) → ℤ)
    (R : Finset (Fin (N + 1) × Fin (m + 2))) :
    Fin (N + 1) → Fin (m + 2) → ℤ :=
  fun i j => if (i, j) ∈ cylinderLowerCluster f 1 R then f i j else raiseLow (f i j)

private theorem raiseOutsideLowerCluster_isCylinderHeight
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : IsCylinderHeight f)
    (R : Finset (Fin (N + 1) × Fin (m + 2))) :
    IsCylinderHeight (raiseOutsideLowerCluster f R) := by
  let X := cylinderLowerCluster f 1 R
  have hout {u v : Fin (N + 1) × Fin (m + 2)} (hu : u ∈ X) (hv : v ∉ X)
      (hadj : CylinderFaceAdjacent u v) : f v.1 v.2 = 2 :=
    cylinderClosedLowerCluster_boundary_height hf 1 R
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, hu, hadj⟩⟩) hv
  have hu (u v : Fin (N + 1) × Fin (m + 2)) (h : CylinderFaceAdjacent u v) :
      |raiseOutsideLowerCluster f R u.1 u.2 - raiseOutsideLowerCluster f R v.1 v.2| = 1 := by
    have hunit := cylinderHeight_adjacent_unit hf h
    change |(if u ∈ X then f u.1 u.2 else raiseLow (f u.1 u.2)) -
      (if v ∈ X then f v.1 v.2 else raiseLow (f v.1 v.2))| = 1
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
    · simpa only [if_pos hu, if_pos hv] using hunit
    · have he := hout hu hv h
      simpa only [if_pos hu, if_neg hv, he,
        show raiseLow 2 = 2 by decide] using hunit
    · have he := hout hv hu (cylinderFaceAdjacent_symm h)
      simpa only [if_neg hu, if_pos hv, he,
        show raiseLow 2 = 2 by decide] using hunit
    · simpa only [if_neg hu, if_neg hv] using raiseLow_step hunit
  exact ⟨fun i j => hu (nxt i, j) (i, j) (Or.inl ⟨rfl, Or.inl rfl⟩),
    fun i j => hu (i, j.succ) (i, j.castSucc) (Or.inr ⟨rfl, Or.inr rfl⟩)⟩

private theorem exists_raisedExteriorConfig (hhalf : 2 * k = N + 1)
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : IsCylinderHeight f)
    (R : Finset (Fin (N + 1) × Fin (m + 2))) :
    ∃ (ω : {ω : CylinderSectorConfig (N + 1) (m + 1) k // ω.IceRule}) (e : ℤ),
      (∀ v : Fin (N + 1) × Fin (m + 2), v ∉ cylinderLowerCluster f 1 R →
        1 - e < ω.1.heightFunction v.1 v.2) ∧
      (∀ i, (i, 0) ∈ R → HasRootedVerticalLevelCrossing f i 0 →
        HasRootedVerticalLevelCrossing ω.1.heightFunction i (-e)) ∧
      (∀ i H, 2 < H → HasRootedVerticalLevelCrossing f i H →
        HasRootedVerticalLevelCrossing ω.1.heightFunction i (H - e)) := by
  let X := cylinderLowerCluster f 1 R
  let g := raiseOutsideLowerCluster f R
  let e := g 0 0
  let F (i : Fin (N + 1)) (j : Fin (m + 2)) := g i j - e
  have hg := raiseOutsideLowerCluster_isCylinderHeight hf R
  have hF : F ∈ cylinderHeightFinset N (m + 1) k 0 := by
    refine (mem_cylinderHeightFinset_iff hhalf 0).mpr ⟨sub_self _, ?_, ?_⟩
    · intro i j
      dsimp only [F]
      rw [sub_sub_sub_cancel_right]
      exact hg.1 i j
    · intro i j
      dsimp only [F]
      rw [sub_sub_sub_cancel_right]
      exact hg.2 i j
  have hhigh (i : Fin (N + 1)) (H : ℤ) (hH : 2 < H)
      (hi : HasRootedVerticalLevelCrossing f i H) :
      HasRootedVerticalLevelCrossing F i (H - e) := by
    obtain ⟨l, v, h0, htop, hlevel, hstep⟩ := hi
    refine ⟨l, v, h0, htop, ?_, hstep⟩
    intro j
    simp only [F, g, raiseOutsideLowerCluster, hlevel j, raiseLow,
      if_neg (show ¬ H ≤ 1 by omega), ite_self]
  have hlow (i : Fin (N + 1)) (hRi : (i, 0) ∈ R)
      (hi : HasRootedVerticalLevelCrossing f i 0) :
      HasRootedVerticalLevelCrossing F i (-e) := by
    obtain ⟨l, v, h0, htop, hlevel, hstep⟩ := hi
    refine ⟨l, v, h0, htop, ?_, hstep⟩
    intro j
    have hX : v j ∈ X := cylinderLowerCluster_constant_walk hf (by decide : (0 : ℤ) + 1 ≤ 1)
      R v (by rwa [h0]) hlevel hstep j
    change (if v j ∈ X then f (v j).1 (v j).2 else raiseLow (f (v j).1 (v j).2)) - e = -e
    simp only [if_pos hX, hlevel j, zero_sub]
  obtain ⟨ω, _, hωF⟩ := Finset.mem_image.mp hF
  have heq : ω.1.heightFunction = F := by simpa only [zero_add] using hωF
  refine ⟨ω, e, ?_, ?_, ?_⟩
  · intro u hu
    rw [heq]
    change 1 - e < (if u ∈ X then f u.1 u.2 else raiseLow (f u.1 u.2)) - e
    rw [if_neg hu]
    unfold raiseLow
    split <;> omega
  · intro i hr h
    rw [heq]
    exact hlow i hr h
  · intro i H hH h
    rw [heq]
    exact hhigh i H hH h

/-- The two high crossings on opposite sides of the revealed low crossings
belong to different components of the complement of the revealed clusters. -/
theorem not_reachable_outside_cylinderLowerCluster_of_interlaced (hhalf : 2 * k = N + 1)
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : IsCylinderHeight f)
    (R : Finset (Fin (N + 1) × Fin (m + 2))) {a b c d K : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + (N + 1 : ℕ))
    (hK : 2 < K) (hRb : (cylinderColumn (N + 1) b, 0) ∈ R)
    (hRd : (cylinderColumn (N + 1) d, 0) ∈ R)
    (ha : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) a) K)
    (hb : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) b) 0)
    (hc : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) c) K)
    (hd : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) d) 0) :
    ¬ Relation.ReflTransGen (fun u v : Fin (N + 1) × Fin (m + 2) =>
      CylinderFaceAdjacent u v ∧ u ∉ cylinderLowerCluster f 1 R ∧ v ∉ cylinderLowerCluster f 1 R)
        (cylinderColumn (N + 1) a, 0) (cylinderColumn (N + 1) c, 0) := by
  obtain ⟨ω, e, hAt, hlow, hhigh⟩ := exists_raisedExteriorConfig hhalf hf R
  have hnot := not_reachable_above_of_interlaced_crossings ω.2 hhalf (1 - e)
    hab hbc hcd hda (show -e < 1 - e by omega) (show 1 - e + 1 < K - e by omega)
    (hhigh _ K hK ha) (hlow _ hRb hb) (hhigh _ K hK hc) (hlow _ hRd hd)
  have hLift {u v : Fin (N + 1) × Fin (m + 2)}
      (h : Relation.ReflTransGen (fun u v => CylinderFaceAdjacent u v ∧
        u ∉ cylinderLowerCluster f 1 R ∧ v ∉ cylinderLowerCluster f 1 R) u v) :
      Relation.ReflTransGen (fun u v => CylinderFaceAdjacent u v ∧
        1 - e < ω.1.heightFunction u.1 u.2 ∧ 1 - e < ω.1.heightFunction v.1 v.2) u v := by
    induction h with
    | refl => exact .refl
    | @tail u v hpre hnext ih => exact ih.tail ⟨hnext.1, hAt u hnext.2.1, hAt v hnext.2.2⟩
  exact fun hreach => hnot (hLift hreach)

/-- The unexplored faces and their adjacent fixed faces have a common
planar lift preserving and reflecting edge adjacency. -/
theorem exists_planarEmbedding_outside_cylinderLowerCluster (hhalf : 2 * k = N + 1)
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : IsCylinderHeight f)
    (R : Finset (Fin (N + 1) × Fin (m + 2))) {a b K : ℤ} (hab : a < b)
    (hK : 2 < K) (hRb : (cylinderColumn (N + 1) b, 0) ∈ R)
    (ha : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) a) K)
    (hb : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) b) 0) :
    let D := (cylinderLowerCluster f 1 R)ᶜ
    ∃ e : D ↪ (ℤ × ℤ),
      (∀ u : D, cylinderColumn (N + 1) (e u).1 = u.1.1 ∧ (e u).2 = (u.1.2.val : ℤ)) ∧
      ∀ u v : D, CylinderFaceAdjacent u.1 v.1 ↔
        ((e u).2 = (e v).2 ∧ ((e u).1 = (e v).1 + 1 ∨ (e v).1 = (e u).1 + 1)) ∨
        ((e u).1 = (e v).1 ∧ ((e u).2 + 1 = (e v).2 ∨ (e v).2 + 1 = (e u).2)) := by
  let D := (cylinderLowerCluster f 1 R)ᶜ
  obtain ⟨ω, e, hAt, hlow, hhigh⟩ := exists_raisedExteriorConfig hhalf hf R
  obtain ⟨F, hFcoords, hF⟩ := exists_planarEmbedding_above_levelInterface ω.2 hhalf (1 - e) hab
    (show 1 - e + 1 < K - e by omega) (show -e < 1 - e by omega)
    (hhigh _ K hK ha) (hlow _ hRb hb)
  let inAbove : D ↪ {v : Fin (N + 1) × Fin (m + 2) // 1 - e < ω.1.heightFunction v.1 v.2} :=
    ⟨fun u => ⟨u.1, hAt u.1 (Finset.mem_compl.mp u.2)⟩, by
      intro u v h
      exact Subtype.ext (congrArg
        (fun w : {v : Fin (N + 1) × Fin (m + 2) // 1 - e < ω.1.heightFunction v.1 v.2} =>
          w.1) h)⟩
  exact ⟨inAbove.trans F, fun u => hFcoords (inAbove u), fun u v => hF (inAbove u) (inAbove v)⟩

/-- A prescribed alternating family gives the planar lift of the entire
exterior of its revealed zero-crossing clusters. -/
theorem exists_planarEmbedding_alternatingExterior (hhalf : 2 * k = N + 1)
    {n : ℕ} (hn : 0 < n) {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ} (hK : 2 < K)
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt f K n S) :
    let D := (cylinderLowerCluster f 1 (cylinderAlternatingZeroStarts S))ᶜ
    ∃ e : D ↪ (ℤ × ℤ),
      (∀ u : D, cylinderColumn (N + 1) (e u).1 = u.1.1 ∧ (e u).2 = (u.1.2.val : ℤ)) ∧
      ∀ u v : D, CylinderFaceAdjacent u.1 v.1 ↔
        ((e u).2 = (e v).2 ∧ ((e u).1 = (e v).1 + 1 ∨ (e v).1 = (e u).1 + 1)) ∨
        ((e u).1 = (e v).1 ∧ ((e u).2 + 1 = (e v).2 ∨ (e v).2 + 1 = (e u).2)) := by
  obtain ⟨s, _, hw, hs, hc⟩ := hA
  have hN : NeZero (2 * n) := ⟨by omega⟩
  let i : Fin (2 * n) := ⟨1, by omega⟩
  let j : Fin (2 * n) := 0
  let R := cylinderAlternatingZeroStarts (m := m) S
  have hel : j.val % 2 = 0 := by change 0 % 2 = 0; decide
  have ho : i.val % 2 ≠ 0 := by change 1 % 2 ≠ 0; decide
  have hlow : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) (s j + (N + 1 : ℕ))) 0 := by
    rw [cylinderColumn_period, ← hs j]
    simpa only [if_pos hel] using hc j
  have hhigh : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) (s i)) K := by
    rw [← hs i]
    simpa only [if_neg ho] using hc i
  have hR : (cylinderColumn (N + 1) (s j + (N + 1 : ℕ)), 0) ∈ R := by
    rw [cylinderColumn_period, ← hs j]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hel⟩, rfl⟩
  exact exists_planarEmbedding_outside_cylinderLowerCluster hhalf
    ((mem_cylinderHeightFinset_iff hhalf 0).mp hf).2 R (hw i j) hK hR hhigh hlow


/-- At an edge from an unrevealed component to its fixed exterior, the
exterior height is two. The component restrictions are exactly the unit
height functions with these boundary values and the original anchor. -/
theorem mem_cylinderRevealedComponentHeights_iff (hhalf : 2 * k = N + 1)
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (R : Finset (Fin (N + 1) × Fin (m + 2)))
    (c : (cylinderFaceGraph (cylinderClosedLowerCluster f 1 R)ᶜ).ConnectedComponent)
    (g : c.supp → ℤ) :
    let D := (cylinderClosedLowerCluster f 1 R)ᶜ
    g ∈ cylinderComponentHeights N (m + 1) k 0 D f c ↔
      (∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 → |g u - g v| = 1) ∧
      (∀ (u : c.supp) (v : Fin (N + 1) × Fin (m + 2)), v ∉ D →
        CylinderFaceAdjacent u.1.1 v → |g u - 2| = 1) ∧
      (∀ u : c.supp, u.1.1 = (0, 0) → g u = 0) := by
  let D := (cylinderClosedLowerCluster f 1 R)ᶜ
  have hunit := ((mem_cylinderHeightFinset_iff hhalf 0).mp hf).2
  have hboundary (u : c.supp) (v : Fin (N + 1) × Fin (m + 2)) (hv : v ∉ D)
      (hAdj : CylinderFaceAdjacent u.1.1 v) : f v.1 v.2 = 2 :=
    cylinderClosedLowerCluster_exterior_height hunit 1 R
      (by simpa only [D, Finset.mem_compl, not_not] using hv)
      (Finset.mem_compl.mp u.1.2) (cylinderFaceAdjacent_symm hAdj)
  constructor
  · intro hg
    obtain ⟨h₁, h₂, h₃⟩ := (mem_cylinderComponentHeights_iff hhalf 0 D hf c g).mp hg
    refine ⟨h₁, ?_, h₃⟩
    intro u v hv hAdj
    rw [← hboundary u v hv hAdj]
    exact h₂ u v hv hAdj
  · rintro ⟨h₁, h₂, h₃⟩
    apply (mem_cylinderComponentHeights_iff hhalf 0 D hf c g).mpr
    refine ⟨h₁, ?_, h₃⟩
    intro u v hv hAdj
    rw [hboundary u v hv hAdj]
    exact h₂ u v hv hAdj

theorem alternatingHighStart_mem_unrevealed
    (hhalf : 2 * k = N + 1) {n : ℕ} {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ}
    (hK : 2 < K) {f : Fin (N + 1) → Fin (m + 2) → ℤ}
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt f K n S)
    (i : Fin (2 * n)) (hi : i.val % 2 ≠ 0) :
    (S i, 0) ∈ (cylinderClosedLowerCluster f 1 (cylinderAlternatingZeroStarts S))ᶜ := by
  have hheight := ((mem_cylinderHeightFinset_iff hhalf 0).mp hf).2
  have hc := (Exists.choose_spec hA).2.2.2 i
  rw [if_neg hi] at hc
  apply Finset.mem_compl.mpr
  intro hmem
  have h := cylinderClosedLowerCluster_height_le hheight 1 (cylinderAlternatingZeroStarts S) hmem
  change f (S i) 0 ≤ 1 + 1 at h
  rw [hc.height_bottom] at h
  omega

/-- The unrevealed component containing the start of one of the high crossings. -/
def cylinderAlternatingHighComponent
    (hhalf : 2 * k = N + 1) {n : ℕ} {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ}
    (hK : 2 < K) {f : Fin (N + 1) → Fin (m + 2) → ℤ}
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt f K n S)
    (i : {i : Fin (2 * n) // i.val % 2 ≠ 0}) :
    (cylinderFaceGraph (cylinderClosedLowerCluster f 1 (cylinderAlternatingZeroStarts S))ᶜ).ConnectedComponent :=
  (cylinderFaceGraph _).connectedComponentMk
    ⟨(S i.1, 0), alternatingHighStart_mem_unrevealed hhalf hK hf hA i.1 i.2⟩

/-- Different odd starting indices of the alternating event belong to
different connected components of the unrevealed faces. -/
theorem cylinderAlternatingHighComponent_injective
    (hhalf : 2 * k = N + 1) {n : ℕ} {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ}
    (hK : 2 < K) {f : Fin (N + 1) → Fin (m + 2) → ℤ}
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt f K n S) :
    Function.Injective (cylinderAlternatingHighComponent hhalf hK hf hA) := by
  let R := cylinderAlternatingZeroStarts (m := m) S
  let D := (cylinderClosedLowerCluster f 1 R)ᶜ
  let G := cylinderFaceGraph D
  let col := cylinderColumn (N + 1)
  have hξ := ((mem_cylinderHeightFinset_iff hhalf 0).mp hf).2
  have hn {u : D} : u.1 ∉ cylinderLowerCluster f 1 R :=
    fun h => (Finset.mem_compl.mp u.2) (cylinderLowerCluster_subset_closed f 1 R h)
  let rel (u v : Fin (N + 1) × Fin (m + 2)) :=
    CylinderFaceAdjacent u v ∧ u ∉ cylinderLowerCluster f 1 R ∧ v ∉ cylinderLowerCluster f 1 R
  have hmap {u v : D} (hr : Relation.ReflTransGen G.Adj u v) :
      Relation.ReflTransGen rel u.1 v.1 := by
    induction hr with
    | refl => exact .refl
    | @tail u v hpre hstep ih => exact ih.tail ⟨hstep.2, hn, hn⟩
  have hneq (i j : {i : Fin (2 * n) // i.val % 2 ≠ 0}) (hij : i.1 < j.1) :
      cylinderAlternatingHighComponent hhalf hK hf hA i ≠
        cylinderAlternatingHighComponent hhalf hK hf hA j := by
    have hi := i.2
    have hj := j.2
    have hA' := hA
    obtain ⟨s, hs, hW, hcol, hcross⟩ := hA'
    let b : Fin (2 * n) := ⟨i.1.val + 1, by
      have hj := j.1.isLt
      change i.1.val < j.1.val at hij
      omega⟩
    have hib : i.1 < b := by change i.1.val < i.1.val + 1; omega
    have hbj : b < j.1 := by
      change i.1.val + 1 < j.1.val
      change i.1.val < j.1.val at hij
      omega
    have hzero (l : Fin (2 * n)) (hl : l.val % 2 = 0) :
        (col (s l), 0) ∈ R ∧ HasRootedVerticalLevelCrossing f (col (s l)) 0 := by
      have hsl : S l = col (s l) := hcol l
      rw [← hsl]
      exact ⟨Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩,
        by simpa only [if_pos hl] using hcross l⟩
    have hb := hzero b (by change (i.1.val + 1) % 2 = 0; omega)
    obtain ⟨d, hjd, hdW, hdR, hd⟩ : ∃ d : ℤ, s j.1 < d ∧ d < s i.1 + (N + 1 : ℕ) ∧
        (col d, 0) ∈ R ∧ HasRootedVerticalLevelCrossing f (col d) 0 := by
      by_cases hlast : j.1.val + 1 < 2 * n
      · let l : Fin (2 * n) := ⟨j.1.val + 1, hlast⟩
        have hl : j.1 < l := by change j.1.val < j.1.val + 1; omega
        exact ⟨s l, hs hl, hW l i.1, hzero l (by change (j.1.val + 1) % 2 = 0; omega)⟩
      · have hn : NeZero (2 * n) := ⟨by have := j.1.isLt; omega⟩
        let l : Fin (2 * n) := 0
        have hi0 : l < i.1 := by change 0 < i.1.val; omega
        have hper : col (s l + (N + 1 : ℕ)) = col (s l) := cylinderColumn_period (s l)
        refine ⟨s l + (N + 1 : ℕ), hW j.1 l, ?_, ?_⟩
        · have h := hs hi0; omega
        · rw [hper]
          exact hzero l (by change 0 % 2 = 0; decide)
    have hai : HasRootedVerticalLevelCrossing f (col (s i.1)) K := by
      have hsi : S i.1 = col (s i.1) := hcol i.1
      rw [← hsi]
      simpa only [if_neg hi] using hcross i.1
    have haj : HasRootedVerticalLevelCrossing f (col (s j.1)) K := by
      have hsj : S j.1 = col (s j.1) := hcol j.1
      rw [← hsj]
      simpa only [if_neg hj] using hcross j.1
    have hnot := not_reachable_outside_cylinderLowerCluster_of_interlaced hhalf hξ R
      (hs hib) (hs hbj) hjd hdW hK hb.1 hdR hai hb.2 haj hd
    intro he
    let u : D := ⟨(S i.1, 0), alternatingHighStart_mem_unrevealed hhalf hK hf hA i.1 hi⟩
    let v : D := ⟨(S j.1, 0), alternatingHighStart_mem_unrevealed hhalf hK hf hA j.1 hj⟩
    have he' : G.connectedComponentMk u = G.connectedComponentMk v := he
    have hr := SimpleGraph.ConnectedComponent.exact he'
    have hw := hmap ((G.reachable_iff_reflTransGen _ _).mp hr)
    change Relation.ReflTransGen rel (S i.1, 0) (S j.1, 0) at hw
    rw [hcol i.1, hcol j.1] at hw
    exact hnot hw
  intro i j he
  by_contra hn
  have he' : i.1 ≠ j.1 := fun h => hn (Subtype.ext h)
  rcases lt_or_gt_of_ne he' with hlt | hlt
  · exact hneq i j hlt he
  · exact hneq j i hlt he.symm


/-- The conditional probability is a product with exactly one factor for each
prescribed high crossing. Components containing no prescribed start impose
no further event. -/
theorem alternatingClusterRevelation_probability_eq_prod_highCrossings
    (hhalf : 2 * k = N + 1) {n : ℕ} {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ}
    (hK : 3 < K) {f : Fin (N + 1) → Fin (m + 2) → ℤ}
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt f K n S) :
    let R := cylinderAlternatingZeroStarts (m := m) S
    let D := (cylinderClosedLowerCluster f 1 R)ᶜ
    let B := cylinderClusterRevelation N (m + 1) k f 1 R
    ((B.filter (fun g => HasCylinderAlternatingCrossingsAt g K n S)).card : ℝ) / B.card =
      ∏ i : {i : Fin (2 * n) // i.val % 2 ≠ 0},
        let c := cylinderAlternatingHighComponent hhalf (show 2 < K by omega) hf hA i
        let A := cylinderComponentHeights N (m + 1) k 0 D f c
        ((A.filter (fun g => HasComponentVerticalLevelCrossing c g (S i.1) K)).card : ℝ) / A.card := by
  let R := cylinderAlternatingZeroStarts (m := m) S
  let D := (cylinderClosedLowerCluster f 1 R)ᶜ
  let B := cylinderClusterRevelation N (m + 1) k f 1 R
  let G := cylinderFaceGraph D
  let I := {i : Fin (2 * n) // i.val % 2 ≠ 0}
  let C := G.ConnectedComponent
  let : Fintype C := Fintype.ofFinite _
  have hK' : 2 < K := by omega
  let C₀ : I → C := cylinderAlternatingHighComponent hhalf hK' hf hA
  let E (c : C) := cylinderComponentHeights N (m + 1) k 0 D f c
  let P (c : C) := ((E c).filter (cylinderAlternatingComponentEvent S K c)).card / ((E c).card : ℝ)
  have hinj : Function.Injective C₀ := cylinderAlternatingHighComponent_injective hhalf hK' hf hA
  have htag (i : I) (c : C) (hu : ∃ v : c.supp, v.1.1 = (S i.1, 0)) : C₀ i = c := by
    obtain ⟨v, hv⟩ := hu
    let u : D := ⟨(S i.1, 0), alternatingHighStart_mem_unrevealed hhalf hK' hf hA i.1 i.2⟩
    have he : u = v.1 := Subtype.ext hv.symm
    change G.connectedComponentMk u = c
    exact (congrArg G.connectedComponentMk he).trans v.2
  have hat (i : I) (g : (C₀ i).supp → ℤ) :
      cylinderAlternatingComponentEvent S K (C₀ i) g ↔
        HasComponentVerticalLevelCrossing (C₀ i) g (S i.1) K := by
    constructor
    · intro h
      let u : D := ⟨(S i.1, 0), alternatingHighStart_mem_unrevealed hhalf hK' hf hA i.1 i.2⟩
      exact h i.1 i.2 ⟨⟨u, rfl⟩, rfl⟩
    · intro h j hj hstart
      have hij : (⟨j, hj⟩ : I) = i := hinj (htag ⟨j, hj⟩ (C₀ i) hstart)
      have hji : j = i.1 := congrArg Subtype.val hij
      rwa [hji]
  have hout (c : C) (hc : c ∉ (univ : Finset I).image C₀) : P c = 1 := by
    have hall : (E c).filter (cylinderAlternatingComponentEvent S K c) = E c := by
      apply Finset.filter_eq_self.mpr
      intro g _ i hi hv
      exact (hc (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, htag ⟨i, hi⟩ c hv⟩)).elim
    have hcard : (E c).card ≠ 0 := (Finset.card_pos.mpr (cylinderComponentHeights_nonempty 0 D hf c)).ne'
    dsimp only [P]
    rw [hall, div_self (by exact_mod_cast hcard)]
  have hprod := alternatingClusterRevelation_probability_eq_prod hhalf hK hf hA
  change (((B.filter (fun g => HasCylinderAlternatingCrossingsAt g K n S)).card : ℝ) /
    B.card) = ∏ c : C, P c at hprod
  calc
    _ = ∏ c : C, P c := hprod
    _ = ∏ c ∈ (univ : Finset I).image C₀, P c :=
      (Finset.prod_subset (Finset.subset_univ _) (fun c _ hn => hout c hn)).symm
    _ = ∏ i : I, P (C₀ i) := Finset.prod_image hinj.injOn
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      have he : (E (C₀ i)).filter (cylinderAlternatingComponentEvent S K (C₀ i)) =
          (E (C₀ i)).filter (fun g => HasComponentVerticalLevelCrossing (C₀ i) g (S i.1) K) := by
        ext g
        simp only [Finset.mem_filter, hat]
      dsimp only [P]
      rw [he]

/-- The faces of a component in a specified row, indexed by their columns. -/
def cylinderComponentRow {D : Finset (Fin (N + 1) × Fin (m + 2))}
    (c : (cylinderFaceGraph D).ConnectedComponent) (j : Fin (m + 2)) : Finset (Fin (N + 1)) :=
  univ.filter fun i => ∃ v : c.supp, v.1.1 = (i, j)

private theorem cylinderComponentRow_disjoint {D : Finset (Fin (N + 1) × Fin (m + 2))}
    {c d : (cylinderFaceGraph D).ConnectedComponent} (h : c ≠ d) (j : Fin (m + 2)) :
    Disjoint (cylinderComponentRow c j) (cylinderComponentRow d j) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hj).2
  have he : u.1 = v.1 := Subtype.ext (hu.trans hv.symm)
  exact h ((show (cylinderFaceGraph D).connectedComponentMk u.1 = c from u.2).symm.trans
    ((congrArg (cylinderFaceGraph D).connectedComponentMk he).trans v.2))

private theorem card_oddStarts (n : ℕ) :
    Fintype.card {i : Fin (2 * n) // i.val % 2 ≠ 0} = n := by
  let e : Fin n ≃ {i : Fin (2 * n) // i.val % 2 ≠ 0} :=
    { toFun := fun i => ⟨⟨2 * i.val + 1, by have := i.isLt; omega⟩, by
        change (2 * i.val + 1) % 2 ≠ 0
        omega⟩
      invFun := fun i => ⟨i.1.val / 2, by have := i.1.isLt; omega⟩
      left_inv := by intro i; apply Fin.ext; change (2 * i.val + 1) / 2 = i.val; omega
      right_inv := by
        intro i
        apply Subtype.ext
        apply Fin.ext
        change 2 * (i.1.val / 2) + 1 = i.1.val
        have := i.2
        omega }
  simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm

/-- Among the unrevealed high-crossing components, at least half have at most
`12*width/n` faces in each of any six prescribed rows. The statement is
written with the denominator cleared. -/
theorem exists_half_alternatingHighComponents_narrow_rows (hhalf : 2 * k = N + 1)
    {n : ℕ} {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ}
    (hK : 2 < K) {f : Fin (N + 1) → Fin (m + 2) → ℤ}
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt f K n S)
    (J : Finset (Fin (m + 2))) (hJ : J.card ≤ 6) :
    ∃ U : Finset {i : Fin (2 * n) // i.val % 2 ≠ 0}, n ≤ 2 * U.card ∧
      ∀ i ∈ U, ∀ j ∈ J,
        n * (cylinderComponentRow (cylinderAlternatingHighComponent hhalf hK hf hA i) j).card ≤
          12 * (N + 1) := by
  let I := {i : Fin (2 * n) // i.val % 2 ≠ 0}
  let C := cylinderAlternatingHighComponent hhalf hK hf hA
  let X (i : I) (j : Fin (m + 2)) := cylinderComponentRow (C i) j
  let B (j : Fin (m + 2)) : Finset I := univ.filter fun i => 12 * (N + 1) < n * (X i j).card
  let T := J.biUnion B
  have hC := cylinderAlternatingHighComponent_injective hhalf hK hf hA
  have hsum (j : Fin (m + 2)) : (∑ i ∈ B j, (X i j).card) ≤ N + 1 := by
    have h := SquareIce.DCKMOHighHeightCombinatorics.sum_card_le_of_pairwise_disjoint
      (B j) (fun i => X i j) (univ : Finset (Fin (N + 1)))
      (fun _ _ => Finset.subset_univ _) (fun i _ i' _ h => cylinderComponentRow_disjoint
        (fun hEq => h (hC hEq)) j)
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  have hB (j : Fin (m + 2)) : 12 * (B j).card ≤ n := by
    have h := Finset.card_nsmul_le_sum (B j) (fun i => n * (X i j).card) (12 * (N + 1))
      (fun i hi => (Finset.mem_filter.mp hi).2.le)
    rw [nsmul_eq_mul, ← Finset.mul_sum] at h
    have hmul : (12 * (B j).card) * (N + 1) ≤ n * (N + 1) :=
      calc
        _ = (B j).card * (12 * (N + 1)) := by ring
        _ ≤ n * ∑ i ∈ B j, (X i j).card := h
        _ ≤ _ := Nat.mul_le_mul_left n (hsum j)
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hT : 12 * T.card ≤ 6 * n := calc
    _ ≤ 12 * (∑ j ∈ J, (B j).card) := Nat.mul_le_mul_left 12 Finset.card_biUnion_le
    _ = ∑ j ∈ J, 12 * (B j).card := Finset.mul_sum ..
    _ ≤ ∑ _ ∈ J, n := Finset.sum_le_sum fun j _ => hB j
    _ = J.card * n := by simp
    _ ≤ _ := Nat.mul_le_mul_right n hJ
  let U := (univ : Finset I) \ T
  have hcard : U.card = n - T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_oddStarts]
  refine ⟨U, by omega, ?_⟩
  intro i hi j hj
  by_contra! h
  apply (Finset.mem_sdiff.mp hi).2
  exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩


end
end SquareIce.Environment.Torus.SixVertexRowTrace
