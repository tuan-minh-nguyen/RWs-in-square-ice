import SquareIce.SixVertex.Cylinder.RootedLevels

/-!
# Intermediate level crossings of the balanced cylinder

For a fixed height level, we reverse the paired arrow paths which start and
end at the bottom and have the two interface heights on their sides. The
induced height difference is constant at the top and along every crossing
whose height avoids the interface heights. Summing differences along the
bottom interval between two such crossings, we find a through path on the
interface and obtain its left companion crossing.

This is the intermediate crossing step used in Section 4.1 of Duminil-Copin,
Karrila, Manolescu and Oulamara, DOI 10.4171/JEMS/1436. The proof works on
the covering strip and retains the starting face of the new crossing.
We keep the sign of the selected through path. Comparing two upward
paths at the same level, we separate the two high starts when low
crossings start in both intervening bottom arcs.
-/

set_option autoImplicit false
set_option warningAsError true

open Finset
open SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

open CylinderHalfEdge
open scoped Classical

noncomputable section
variable {N m k : ℕ} {ω : CylinderSectorConfig (N + 1) (m + 1) k}

theorem CylinderSectorConfig.heightFunction_sideValuesAgree (hω : ω.IceRule) (hhalf : 2 * k = N + 1) :
    SideValuesAgree ω ω.heightFunction := by
  intro j i
  have hmate := CylinderPort.incoming_mate ((inDegree_eq_two_iff ..).2 (hω j i)) .west
  change CylinderPort.incoming _ _ _ _ (pairedPort ω j i .west) =
    !ω.2 j (prv i) at hmate
  have hn := CylinderSectorConfig.heightFunction_north hω i j
  constructor
  · intro h
    rw [h] at hmate
    have hbit : decide (i ∈ (ω.1 j.succ).1) = ω.2 j (prv i) :=
      by simpa only [CylinderPort.incoming, Bool.not_not] using congrArg Bool.not hmate
    have he := ω.heightFunction_east hhalf i j.succ
    rw [hbit] at he
    omega
  · intro h
    rw [h] at hmate
    have hbit : decide (i ∈ (ω.1 j.castSucc).1) = !ω.2 j (prv i) := hmate
    have he := ω.heightFunction_east hhalf i j.castSucc
    rw [hbit] at he
    have hc : 1 - 2 * toInt (!ω.2 j (prv i)) = 2 * toInt (ω.2 j (prv i)) - 1 := by
      cases ω.2 j (prv i) <;> decide
    rw [hc] at he
    change ω.heightFunction i j.succ = ω.heightFunction (nxt i) j.castSucc
    omega

private def atLevel (t : ℤ) (v : ℤ × ℤ) : Prop :=
  v.1 = t + 1 ∧ v.2 = t

private def bottomReturningStarts (hω : ω.IceRule) (t : ℤ) : Finset (BoundaryStarts ω) :=
  univ.filter fun b => b.isLeft ∧ (exitMatching hω b).isLeft ∧
    atLevel t (edgeSideValues ω ω.heightFunction (startHalfEdge ω b))

private def bottomReturningEdges (hω : ω.IceRule) (t : ℤ) : CylinderEdgeSet (N + 1) (m + 1) where
  vert j := (bottomReturningStarts hω t).biUnion fun b =>
    (pathEdges hω (startHalfEdge_isStart ω b)).vert j
  horiz j := (bottomReturningStarts hω t).biUnion fun b =>
    (pathEdges hω (startHalfEdge_isStart ω b)).horiz j

private theorem bottomReturningEdges_paired (hω : ω.IceRule) (t : ℤ) :
    (bottomReturningEdges hω t).Paired ω := by
  intro j i p
  have hsel (p : CylinderPort) : (bottomReturningEdges hω t).selected j i p = true ↔
      ∃ b ∈ bottomReturningStarts hω t,
        (pathEdges hω (startHalfEdge_isStart ω b)).selected j i p = true := by
    cases p <;> simp only [CylinderEdgeSet.selected, decide_eq_true_eq, bottomReturningEdges,
      Finset.mem_biUnion]
  apply Bool.eq_iff_iff.mpr
  rw [hsel, hsel]
  exact exists_congr fun b => and_congr_right fun _ =>
    Iff.of_eq (congrArg (· = true) (pathEdges_paired hω (startHalfEdge_isStart ω b) j i p))

private theorem bottomReturningEdges_subset (hω : ω.IceRule) (hhalf : 2 * k = N + 1) (t : ℤ) :
    (∀ j, (bottomReturningEdges hω t).vert j ⊆ (sideValueEdges ω ω.heightFunction (atLevel t)).vert j) ∧
    (∀ j, (bottomReturningEdges hω t).horiz j ⊆ (sideValueEdges ω ω.heightFunction (atLevel t)).horiz j) := by
  have hpath (b : BoundaryStarts ω) (hb : b ∈ bottomReturningStarts hω t) :=
    pathEdges_subset_sideValueEdges hω (ω.heightFunction_sideValuesAgree hω hhalf) (atLevel t) b
      (Finset.mem_filter.mp hb).2.2.2
  constructor
  · intro j i hi
    obtain ⟨b, hb, hi⟩ := Finset.mem_biUnion.mp hi
    exact (hpath b hb).1 j hi
  · intro j i hi
    obtain ⟨b, hb, hi⟩ := Finset.mem_biUnion.mp hi
    exact (hpath b hb).2 j hi

private theorem bottomReturningEdges_top (hω : ω.IceRule) (t : ℤ) :
    (bottomReturningEdges hω t).vert (Fin.last (m + 1)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨b, hb, hi⟩ := Finset.mem_biUnion.mp hi
  have ⟨hbstart, hbend, _⟩ := (Finset.mem_filter.mp hb).2
  rw [mem_pathEdges_vert_last_iff, ← exitHalfEdge_exitMatching] at hi
  rcases hi with hi | hi
  · cases b <;> simp_all [startHalfEdge]
  · cases hm : exitMatching hω b <;> simp_all [exitHalfEdge]

private theorem exists_throughPath_of_not_mem_bottomReturningEdges
    (hω : ω.IceRule) (hhalf : 2 * k = N + 1) (t : ℤ) (i : Fin (N + 1))
    (hi : atLevel t (edgeSideValues ω ω.heightFunction (.inr (.inl i))))
    (hret : i ∉ (bottomReturningEdges hω t).vert 0) :
    ∃ p : ThroughPaths hω, bottomColumn hω p = i ∧
      throughSign p = if i ∈ (ω.1 0).1 then 1 else -1 := by
  by_cases hbit : i ∈ (ω.1 0).1
  · let a : (ω.1 0).1 := ⟨i, hbit⟩
    rcases he : exitMatching hω (.inl a) with b | b
    · exfalso
      apply hret
      refine Finset.mem_biUnion.mpr ⟨.inl a, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by simp [he], hi⟩
      · exact (mem_pathEdges_vert_zero_iff hω (startHalfEdge_isStart ω (.inl a)) i).mpr (Or.inl rfl)
    · exact ⟨.inl ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [he]⟩⟩, rfl,
        by simp only [throughSign, if_pos hbit]⟩
  · let b : ((ω.1 0).1ᶜ : Finset (Fin (N + 1))) := ⟨i, Finset.mem_compl.mpr hbit⟩
    have he := (exitMatching hω).apply_symm_apply (Sum.inl b)
    rcases ha : (exitMatching hω).symm (Sum.inl b) with a | a
    · rw [ha] at he
      exfalso
      apply hret
      refine Finset.mem_biUnion.mpr ⟨.inl a, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, rfl, by simp [he], ?_⟩
        have hval := edgeSideValues_exitMatching hω
          (ω.heightFunction_sideValuesAgree hω hhalf) (Sum.inl a)
        rw [he] at hval
        exact hval ▸ hi
      · rw [mem_pathEdges_vert_zero_iff, ← exitHalfEdge_exitMatching, he]
        exact Or.inr rfl
    · rw [ha] at he
      refine ⟨.inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [he]⟩⟩, ?_,
        by simp only [throughSign, if_neg hbit]⟩
      change (exitMatching hω (.inr a)).elim Subtype.val Subtype.val = i
      rw [he]
      rfl

private theorem mem_level_vertical_iff (hhalf : 2 * k = N + 1) (t : ℤ)
    (i : Fin (N + 1)) (j : Fin (m + 2)) :
    i ∈ (sideValueEdges ω ω.heightFunction (atLevel t)).vert j ↔
      (ω.heightFunction i j = t ∧ ω.heightFunction (nxt i) j = t + 1) ∨
      (ω.heightFunction i j = t + 1 ∧ ω.heightFunction (nxt i) j = t) := by
  rw [mem_sideValueEdges_vert]
  have he := ω.heightFunction_east hhalf i j
  by_cases hi : i ∈ (ω.1 j).1 <;> simp [hi, atLevel, toInt] at he ⊢ <;> omega

private theorem mem_level_horizontal_iff (hω : ω.IceRule) (t : ℤ)
    (i : Fin (N + 1)) (j : Fin (m + 1)) :
    i ∈ (sideValueEdges ω ω.heightFunction (atLevel t)).horiz j ↔
      (ω.heightFunction (nxt i) j.castSucc = t ∧ ω.heightFunction (nxt i) j.succ = t + 1) ∨
      (ω.heightFunction (nxt i) j.castSucc = t + 1 ∧ ω.heightFunction (nxt i) j.succ = t) := by
  rw [mem_sideValueEdges_horiz]
  have hn := CylinderSectorConfig.heightFunction_north hω (nxt i) j
  rw [show prv (nxt i) = i from (finRotate (N + 1)).symm_apply_apply i] at hn
  cases hi : ω.2 j i <;> simp [hi, atLevel, toInt] at hn ⊢ <;> omega

private theorem reverse_bottomReturningEdges_count (hω : ω.IceRule) (t : ℤ) :
    ((bottomReturningEdges hω t).reverseVert ω 0).card = k := by
  let s := bottomReturningEdges hω t
  let ξ := CylinderEdgeSet.reverse (bottomReturningEdges_paired hω t) hω
  have h := (ξ.1 (Fin.last (m + 1))).2
  change (s.reverseVert ω (Fin.last (m + 1))).card = (s.reverseVert ω 0).card at h
  rw [← h]
  simp only [s, CylinderEdgeSet.reverseVert, bottomReturningEdges_top, Finset.sdiff_empty,
    Finset.empty_sdiff, Finset.union_empty, (ω.1 _).2]

private def returnPotential (hω : ω.IceRule) (t : ℤ) (i : Fin (N + 1)) (j : Fin (m + 2)) : ℤ :=
  (CylinderEdgeSet.reverse (bottomReturningEdges_paired hω t) hω).heightFunction i j -
    ω.heightFunction i j

private theorem returnPotential_east (hω : ω.IceRule) (hhalf : 2 * k = N + 1) (t : ℤ)
    (i : Fin (N + 1)) (j : Fin (m + 2)) :
    returnPotential hω t (nxt i) j - returnPotential hω t i j =
      if i ∈ (bottomReturningEdges hω t).vert j
      then -2 * (ω.heightFunction (nxt i) j - ω.heightFunction i j) else 0 := by
  let s := bottomReturningEdges hω t
  let ξ := CylinderEdgeSet.reverse (bottomReturningEdges_paired hω t) hω
  have hhalf' : 2 * (s.reverseVert ω 0).card = N + 1 := by
    rw [reverse_bottomReturningEdges_count hω t]
    exact hhalf
  have ha := ω.heightFunction_east hhalf i j
  have hb := ξ.heightFunction_east hhalf' i j
  change ξ.heightFunction (nxt i) j - ξ.heightFunction i j =
    1 - 2 * toInt (decide (i ∈ s.reverseVert ω j)) at hb
  change ξ.heightFunction (nxt i) j - ω.heightFunction (nxt i) j -
    (ξ.heightFunction i j - ω.heightFunction i j) =
    if i ∈ s.vert j then -2 * (ω.heightFunction (nxt i) j - ω.heightFunction i j) else 0
  by_cases hi : i ∈ s.vert j <;> by_cases hj : i ∈ (ω.1 j).1 <;>
    simp [CylinderEdgeSet.reverseVert, hi, hj, toInt] at ha hb ⊢ <;> omega

private theorem returnPotential_north (hω : ω.IceRule) (t : ℤ) (i : Fin (N + 1))
    (j : Fin (m + 1)) :
    returnPotential hω t i j.succ - returnPotential hω t i j.castSucc =
      if prv i ∈ (bottomReturningEdges hω t).horiz j
      then -2 * (ω.heightFunction i j.succ - ω.heightFunction i j.castSucc) else 0 := by
  let s := bottomReturningEdges hω t
  let ξ := CylinderEdgeSet.reverse (bottomReturningEdges_paired hω t) hω
  have ha := CylinderSectorConfig.heightFunction_north hω i j
  have hb := CylinderSectorConfig.heightFunction_north
    (CylinderEdgeSet.reverse_iceRule (bottomReturningEdges_paired hω t) hω) i j
  change ξ.heightFunction i j.succ - ξ.heightFunction i j.castSucc =
    2 * toInt (s.reverseHoriz ω j (prv i)) - 1 at hb
  rw [CylinderEdgeSet.reverseHoriz_eq] at hb
  change ξ.heightFunction i j.succ - ω.heightFunction i j.succ -
    (ξ.heightFunction i j.castSucc - ω.heightFunction i j.castSucc) =
    if prv i ∈ s.horiz j then -2 * (ω.heightFunction i j.succ - ω.heightFunction i j.castSucc) else 0
  by_cases hi : prv i ∈ s.horiz j
  · rw [if_pos hi] at hb ⊢
    have hh (b : Bool) : 2 * toInt (!b) - 1 = -(2 * toInt b - 1) := by cases b <;> decide
    rw [hh] at hb
    omega
  · rw [if_neg hi] at hb ⊢
    omega

private theorem returnPotential_top (hω : ω.IceRule) (hhalf : 2 * k = N + 1) (t : ℤ)
    (i : Fin (N + 1)) :
    returnPotential hω t i (Fin.last (m + 1)) = returnPotential hω t 0 (Fin.last (m + 1)) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have he := returnPotential_east hω hhalf t i.castSucc (Fin.last (m + 1))
    rw [bottomReturningEdges_top] at he
    have hnxt : nxt i.castSucc = i.succ := by simp [nxt]
    simpa only [hnxt, Finset.notMem_empty, if_false, sub_eq_zero, ih] using he

private theorem returnPotential_eq_of_adjacent (hω : ω.IceRule) (hhalf : 2 * k = N + 1)
    (t : ℤ) {u v : Fin (N + 1) × Fin (m + 2)} (huv : CylinderFaceAdjacent u v)
    (hfar : (ω.heightFunction u.1 u.2 ≠ t ∧ ω.heightFunction u.1 u.2 ≠ t + 1) ∨
      (ω.heightFunction v.1 v.2 ≠ t ∧ ω.heightFunction v.1 v.2 ≠ t + 1)) :
    returnPotential hω t u.1 u.2 = returnPotential hω t v.1 v.2 := by
  let f := ω.heightFunction
  let g := returnPotential hω t
  let far (a : ℤ) := a ≠ t ∧ a ≠ t + 1
  change far (f u.1 u.2) ∨ far (f v.1 v.2) at hfar
  change g u.1 u.2 = g v.1 v.2
  have he (i : Fin (N + 1)) (j : Fin (m + 2))
      (h : far (f i j) ∨ far (f (nxt i) j)) : g (nxt i) j = g i j := by
    have hn : i ∉ (bottomReturningEdges hω t).vert j := by
      intro hi
      have hcut := (mem_level_vertical_iff (ω := ω) hhalf t i j).mp
        ((bottomReturningEdges_subset hω hhalf t).1 j hi)
      change (f i j = t ∧ f (nxt i) j = t + 1) ∨ (f i j = t + 1 ∧ f (nxt i) j = t) at hcut
      unfold far at h
      tauto
    simpa only [hn, if_false, sub_eq_zero] using returnPotential_east hω hhalf t i j
  have hn (i : Fin (N + 1)) (j : Fin (m + 1))
      (h : far (f i j.castSucc) ∨ far (f i j.succ)) : g i j.succ = g i j.castSucc := by
    have hn : prv i ∉ (bottomReturningEdges hω t).horiz j := by
      intro hi
      have hcut := (mem_level_horizontal_iff hω t (prv i) j).mp
        ((bottomReturningEdges_subset hω hhalf t).2 j hi)
      rw [show nxt (prv i) = i from (finRotate (N + 1)).apply_symm_apply i] at hcut
      change (f i j.castSucc = t ∧ f i j.succ = t + 1) ∨
        (f i j.castSucc = t + 1 ∧ f i j.succ = t) at hcut
      unfold far at h
      tauto
    simpa only [hn, if_false, sub_eq_zero] using returnPotential_north hω t i j
  rcases huv with ⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow | hrow⟩
  · rw [hrow, hcol] at hfar ⊢
    exact he _ _ hfar.symm
  · rw [← hrow, hcol] at hfar ⊢
    exact (he _ _ hfar).symm
  · let j : Fin (m + 1) := ⟨u.2.val, by have := v.2.isLt; omega⟩
    have hu : u.2 = j.castSucc := Fin.ext rfl
    have hv : v.2 = j.succ := Fin.ext hrow.symm
    rw [hu, hv, hcol] at hfar ⊢
    exact (hn _ _ hfar).symm
  · let j : Fin (m + 1) := ⟨v.2.val, by have := u.2.isLt; omega⟩
    have hu : u.2 = j.succ := Fin.ext hrow.symm
    have hv : v.2 = j.castSucc := Fin.ext rfl
    rw [hu, hv, hcol] at hfar ⊢
    exact hn _ _ hfar.symm

private theorem returnPotential_bottom_of_levelCrossing (hω : ω.IceRule)
    (hhalf : 2 * k = N + 1) (t H : ℤ) (hHt : H ≠ t) (hHq : H ≠ t + 1)
    (r : Fin (N + 1)) (hcross : HasRootedVerticalLevelCrossing ω.heightFunction r H) :
    returnPotential hω t r 0 = returnPotential hω t 0 (Fin.last (m + 1)) := by
  obtain ⟨n, v, hstart, hexit, hlevel, hwalk⟩ := hcross
  let g (u : Fin (N + 1) × Fin (m + 2)) := returnPotential hω t u.1 u.2
  have hstep {u w : Fin (N + 1) × Fin (m + 2)}
      (hu : ω.heightFunction u.1 u.2 = H) (hw : ω.heightFunction w.1 w.2 = H)
      (ha : meetAtVertex u w) : g u = g w := by
    let z := (w.1, u.2)
    have hl : g u = g z := by
      rcases ha.1 with hcol | hcol | hcol
      · rw [show z = u from Prod.ext hcol.symm rfl]
      · exact returnPotential_eq_of_adjacent hω hhalf t
          (Or.inl ⟨rfl, Or.inr hcol.symm⟩) (Or.inl ⟨by rwa [hu], by rwa [hu]⟩)
      · exact returnPotential_eq_of_adjacent hω hhalf t
          (Or.inl ⟨rfl, Or.inl hcol.symm⟩) (Or.inl ⟨by rwa [hu], by rwa [hu]⟩)
    have hr : g z = g w := by
      by_cases hrow : u.2 = w.2
      · rw [show z = w from Prod.ext rfl hrow]
      · have hne : u.2.val ≠ w.2.val := fun h => hrow (Fin.ext h)
        have ⟨_, h1, h2⟩ := ha
        have hv : z.2.val + 1 = w.2.val ∨ w.2.val + 1 = z.2.val := by dsimp [z]; omega
        exact returnPotential_eq_of_adjacent hω hhalf t
          (Or.inr ⟨rfl, hv⟩) (Or.inr ⟨by rwa [hw], by rwa [hw]⟩)
    exact hl.trans hr
  have hconst (i : Fin (n + 1)) : g (v i) = g (v 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      exact (hstep (hlevel i.castSucc) (hlevel i.succ) (hwalk i)).symm.trans ih
  have h := (hconst (Fin.last n)).symm
  rw [hstart] at h
  simpa only [g, hexit, returnPotential_top hω hhalf t] using h


theorem HasRootedVerticalLevelCrossing.height_bottom
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} {r : Fin (N + 1)} {H : ℤ}
    (h : HasRootedVerticalLevelCrossing f r H) : f r 0 = H := by
  obtain ⟨n, v, hstart, _, hlevel, _⟩ := h
  simpa only [hstart] using hlevel 0

/-- A through interface path with its sign prescribed by the order of the
low and high crossings on the bottom interval. -/
theorem exists_throughPath_on_levelInterface (hω : ω.IceRule)
    (hhalf : 2 * k = N + 1) (t : ℤ) {a b A B : ℤ} (hab : a < b)
    (hlevels : (A < t ∧ t + 1 < B) ∨ (B < t ∧ t + 1 < A))
    (ha : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) a) A)
    (hb : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) b) B) :
    ∃ z : ℤ, a ≤ z ∧ z < b ∧ ∃ p : ThroughPaths hω,
      bottomColumn hω p = cylinderColumn (N + 1) z ∧
      edgeSideValues ω ω.heightFunction (.inr (.inl (bottomColumn hω p))) = (t + 1, t) ∧
      throughSign p = if A < t then -1 else 1 := by
  let c := cylinderColumn (N + 1)
  let f := ω.heightFunction
  let D := returnPotential hω t
  let χ (i : Fin (N + 1)) : ℤ := if f i 0 ≤ t then 0 else 1
  let U (z : ℤ) : ℤ := D (c z) 0 + 2 * χ (c z)
  have ha0 : f (c a) 0 = A := ha.height_bottom
  have hb0 : f (c b) 0 = B := hb.height_bottom
  have hAt : A ≠ t := by rcases hlevels with h | h <;> omega
  have hAq : A ≠ t + 1 := by rcases hlevels with h | h <;> omega
  have hBt : B ≠ t := by rcases hlevels with h | h <;> omega
  have hBq : B ≠ t + 1 := by rcases hlevels with h | h <;> omega
  have hpot : D (c a) 0 = D (c b) 0 :=
    (returnPotential_bottom_of_levelCrossing hω hhalf t A hAt hAq _ ha).trans
      (returnPotential_bottom_of_levelCrossing hω hhalf t B hBt hBq _ hb).symm
  let σ : ℤ := if A < t then 1 else -1
  let V (z : ℤ) := σ * U z
  have hcolor : V a < V b := by
    dsimp only [V, U, χ, σ]
    rw [hpot, ha0, hb0]
    rcases hlevels with h | h
    · simp only [if_pos h.1, if_pos h.1.le, if_neg (show ¬ B ≤ t by omega)]
      omega
    · simp only [if_neg (show ¬ A < t by omega), if_neg (show ¬ A ≤ t by omega), if_pos h.1.le]
      omega
  let s := bottomReturningEdges hω t
  let E := sideValueEdges ω f (atLevel t)
  have hcutColor (i : Fin (N + 1)) (hi : i ∈ E.vert 0) :
      χ (nxt i) - χ i = f (nxt i) 0 - f i 0 := by
    have hcut := (mem_level_vertical_iff (ω := ω) hhalf t i 0).mp hi
    change (f i 0 = t ∧ f (nxt i) 0 = t + 1) ∨
      (f i 0 = t + 1 ∧ f (nxt i) 0 = t) at hcut
    dsimp only [χ]
    split_ifs <;> rcases hcut with h | h <;> omega
  have hsameColor (i : Fin (N + 1)) (hi : i ∉ E.vert 0) :
      χ (nxt i) = χ i := by
    have hu := (ω.isCylinderHeight hω hhalf).1 i 0
    change |f (nxt i) 0 - f i 0| = 1 at hu
    have hdiff := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hu
    have hn := fun h => hi ((mem_level_vertical_iff (ω := ω) hhalf t i 0).mpr h)
    change ¬ ((f i 0 = t ∧ f (nxt i) 0 = t + 1) ∨
      (f i 0 = t + 1 ∧ f (nxt i) 0 = t)) at hn
    dsimp only [χ]
    split_ifs <;> rcases hdiff with h | h <;> omega
  obtain ⟨z, haz, hzb, hE, hs, hσ⟩ : ∃ z : ℤ, a ≤ z ∧ z < b ∧
      c z ∈ E.vert 0 ∧ c z ∉ s.vert 0 ∧ σ * (f (nxt (c z)) 0 - f (c z) 0) = 1 := by
    by_contra hnone
    have hstep (z : ℤ) (haz : a ≤ z) (hzb : z < b) : V (z + 1) ≤ V z := by
      let i := c z
      have hcz : c (z + 1) = nxt i := cylinderColumn_succ z
      have he := returnPotential_east hω hhalf t i 0
      change D (nxt i) 0 - D i 0 =
        if i ∈ s.vert 0 then -2 * (f (nxt i) 0 - f i 0) else 0 at he
      have hv : V (z + 1) - V z =
          σ * (D (nxt i) 0 - D i 0 + 2 * (χ (nxt i) - χ i)) := by
        dsimp only [V, U]
        rw [hcz]
        change σ * (D (nxt i) 0 + 2 * χ (nxt i)) - σ * (D i 0 + 2 * χ i) = _
        ring
      by_cases hi : i ∈ s.vert 0
      · have hcut : i ∈ E.vert 0 := (bottomReturningEdges_subset hω hhalf t).1 0 hi
        rw [he, if_pos hi, hcutColor i hcut,
          show -2 * (f (nxt i) 0 - f i 0) + 2 * (f (nxt i) 0 - f i 0) = 0 by ring,
          mul_zero] at hv
        omega
      · rw [he, if_neg hi] at hv
        by_cases hie : i ∈ E.vert 0
        · have hn : σ * (f (nxt i) 0 - f i 0) ≠ 1 :=
            fun hs => hnone ⟨z, haz, hzb, hie, hi, hs⟩
          rw [hcutColor i hie, zero_add, mul_left_comm] at hv
          have hu := (ω.isCylinderHeight hω hhalf).1 i 0
          change |f (nxt i) 0 - f i 0| = 1 at hu
          have hd := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hu
          by_cases hA : A < t
          · simp only [σ, if_pos hA, one_mul] at hn hv
            rcases hd with hd | hd <;> omega
          · simp only [σ, if_neg hA, neg_one_mul] at hn hv
            rcases hd with hd | hd <;> omega
        · rw [hsameColor i hie, sub_self, mul_zero, add_zero, mul_zero] at hv
          omega
    have htel (d : ℕ) (hd : d ≤ (b - a).toNat) : V (a + d) ≤ V a := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact (hstep (a + d) (by omega) (by omega)).trans (ih (by omega))
    have h := htel (b - a).toNat le_rfl
    rw [show a + ((b - a).toNat : ℤ) = b by omega] at h
    exact hcolor.not_ge h
  have hside := (mem_sideValueEdges_bottom_iff ω f (atLevel t) (c z)).mp hE
  obtain ⟨p, hp, hsign⟩ := exists_throughPath_of_not_mem_bottomReturningEdges hω hhalf t (c z) hside hs
  refine ⟨z, haz, hzb, p, hp, ?_, ?_⟩
  · rw [hp]
    exact Prod.ext hside.1 hside.2
  · rw [hsign]
    have he := ω.heightFunction_east hhalf (c z) 0
    change f (nxt (c z)) 0 - f (c z) 0 = _ at he
    rw [he] at hσ
    by_cases hA : A < t <;> by_cases hi : c z ∈ (ω.1 0).1 <;>
      simp [σ, hA, hi, toInt] at hσ ⊢

/-- The companion walk on an intermediate interface preserves any
symmetric relation verified at every turn on that interface. -/
theorem exists_intermediate_levelWalk_of_turn (hω : ω.IceRule)
    (hhalf : 2 * k = N + 1) (t : ℤ) {a b A B : ℤ} (hab : a < b)
    (hlevels : (A < t ∧ t + 1 < B) ∨ (B < t ∧ t + 1 < A))
    (ha : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) a) A)
    (hb : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) b) B)
    {R : (Fin (N + 1) × Fin (m + 2)) → (Fin (N + 1) × Fin (m + 2)) → Prop}
    (hs : ∀ ⦃u v⦄, R u v → R v u)
    (hturn : ∀ e, edgeSideValues ω ω.heightFunction e = (t + 1, t) →
      R (leftCompanion ω e) (leftCompanion ω (turn ω e))) :
    ∃ z : ℤ, a < z ∧ z < b ∧ ∃ (l : ℕ) (v : Fin (l + 1) → Fin (N + 1) × Fin (m + 2)),
      v 0 = (cylinderColumn (N + 1) z, 0) ∧ (v (Fin.last l)).2 = Fin.last (m + 1) ∧
      (∀ i, ω.heightFunction (v i).1 (v i).2 = t + 1) ∧
      ∀ i : Fin l, R (v i.castSucc) (v i.succ) := by
  let c := cylinderColumn (N + 1)
  let f := ω.heightFunction
  have ha0 : f (c a) 0 = A := ha.height_bottom
  have hb0 : f (c b) 0 = B := hb.height_bottom
  have hAq : A ≠ t + 1 := by rcases hlevels with h | h <;> omega
  have hBq : B ≠ t + 1 := by rcases hlevels with h | h <;> omega
  obtain ⟨z, haz, hzb, p, hp, hside, _⟩ :=
    exists_throughPath_on_levelInterface hω hhalf t hab hlevels ha hb
  have hside' : (edgeSideValues ω f (.inr (.inl (c z)))).1 = t + 1 := by
    change (edgeSideValues ω ω.heightFunction (.inr (.inl (cylinderColumn (N + 1) z)))).1 = _
    rw [← hp, hside]
  obtain ⟨n, v, hstart, hexit, hlevel, hwalk⟩ :=
    exists_throughPath_leftCompanion_levelWalk_of_turn hω (ω.heightFunction_sideValuesAgree hω hhalf)
      p hs (fun q hq => hturn q (hq.trans hside))
  rw [hp, leftCompanion_bottom] at hstart
  rw [hp] at hlevel
  have hlevel' (i : Fin (n + 1)) : f (v i).1 (v i).2 = t + 1 := (hlevel i).trans hside'
  have hwithin {y : ℤ} (hlo : a ≤ y) (hhi : y ≤ b) (hvy : v 0 = (c y, 0)) :
      a < y ∧ y < b := by
    have hy : f (c y) 0 = t + 1 := by simpa only [hvy] using hlevel' 0
    constructor
    · exact lt_of_le_of_ne hlo (by intro he; rw [← he, ha0] at hy; exact hAq hy)
    · exact lt_of_le_of_ne hhi (by intro he; rw [he, hb0] at hy; exact hBq hy)
  by_cases hi : c z ∈ (ω.1 0).1
  · rw [if_pos hi] at hstart
    obtain ⟨h1, h2⟩ := hwithin haz hzb.le hstart
    exact ⟨z, h1, h2, n, v, hstart, hexit, hlevel', hwalk⟩
  · rw [if_neg hi, ← show c (z + 1) = nxt (c z) from cylinderColumn_succ z] at hstart
    obtain ⟨h1, h2⟩ := hwithin (by omega) (by omega) hstart
    exact ⟨z + 1, h1, h2, n, v, hstart, hexit, hlevel', hwalk⟩

/-- In every bottom interval between the starts of two crossings on opposite
sides of the two interface heights, a crossing at the upper interface height
starts strictly inside the interval. The interval is read on the covering strip. -/
theorem exists_intermediate_rootedVerticalLevelCrossing (hω : ω.IceRule)
    (hhalf : 2 * k = N + 1) (t : ℤ) {a b A B : ℤ} (hab : a < b)
    (hlevels : (A < t ∧ t + 1 < B) ∨ (B < t ∧ t + 1 < A))
    (ha : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) a) A)
    (hb : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) b) B) :
    ∃ z : ℤ, a < z ∧ z < b ∧
      HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) z) (t + 1) :=
  exists_intermediate_levelWalk_of_turn hω hhalf t hab hlevels ha hb
    (R := meetAtVertex) (fun {_ _} h => meetAtVertex_symm h) (fun e _ => leftCompanion_turn hω e)

/-- The same intermediate crossing statement for the actual normalized height
ensemble, using its exact correspondence with balanced ice configurations. -/
theorem exists_intermediate_rootedVerticalLevelCrossing_of_mem
    (hhalf : 2 * k = N + 1) {f : Fin (N + 1) → Fin (m + 2) → ℤ}
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0) (t : ℤ) {a b A B : ℤ} (hab : a < b)
    (hlevels : (A < t ∧ t + 1 < B) ∨ (B < t ∧ t + 1 < A))
    (ha : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) a) A)
    (hb : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) b) B) :
    ∃ z : ℤ, a < z ∧ z < b ∧
      HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) z) (t + 1) := by
  obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hf
  simp only [zero_add] at ha hb ⊢
  exact exists_intermediate_rootedVerticalLevelCrossing ω.2 hhalf t hab hlevels ha hb


private theorem exists_upwardInterfacePath (hω : ω.IceRule) (hhalf : 2 * k = N + 1)
    (t : ℤ) {a b H L : ℤ} (hab : a < b) (hH : t + 1 < H) (hL : L < t)
    (ha : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) a) H)
    (hb : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) b) L) :
    ∃ z : ℤ, a ≤ z ∧ z < b ∧ ∃ p : upwardPaths hω,
      p.val.val = cylinderColumn (N + 1) z ∧
        atLevel t (edgeSideValues ω ω.heightFunction (startHalfEdge ω (.inl p.val))) := by
  obtain ⟨z, haz, hzb, p, hp, hs, hsign⟩ :=
    exists_throughPath_on_levelInterface hω hhalf t hab (Or.inr ⟨hL, hH⟩) ha hb
  rcases p with p | p
  · exact ⟨z, haz, hzb, p, hp, congrArg Prod.fst hs, congrArg Prod.snd hs⟩
  · simp [throughSign, show ¬ H < t by omega] at hsign

private theorem cylinderColumn_ne_of_sub_lt {x y : ℤ} (hxy : x < y) (hy : y < x + (N + 1 : ℕ)) :
    cylinderColumn (N + 1) x ≠ cylinderColumn (N + 1) y := by
  intro h
  have hc : (x : ZMod (N + 1)) = (y : ZMod (N + 1)) :=
    (ZMod.finEquiv (N + 1)).symm.injective h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y (N + 1)).mp hc
  have he := Int.emod_eq_zero_of_dvd hd
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at he
  omega

private theorem periodic_eq_cylinderColumn {α : Type*} (F : ℤ → α)
    (hF : Function.Periodic F (N + 1 : ℕ)) (x : ℤ) :
    F (cylinderColumn (N + 1) x).val = F x := by
  let i := cylinderColumn (N + 1) x
  have hi : cylinderColumn (N + 1) i.val = cylinderColumn (N + 1) x := cylinderColumn_cast i
  have hc : ((i.val : ℤ) : ZMod (N + 1)) = (x : ZMod (N + 1)) :=
    (ZMod.finEquiv (N + 1)).symm.injective hi
  obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (i.val : ℤ) x (N + 1)).mp hc
  have he : x = (i.val : ℤ) + n * ((N + 1 : ℕ) : ℤ) := by
    rw [mul_comm n]
    linarith only [hn]
  change F i.val = F x
  rw [he]
  exact (hF.int_mul n i.val).symm

private theorem pathHeightDifference_eq_of_above_interface
    (hω : ω.IceRule) (hhalf : 2 * k = N + 1) (t : ℤ) (p q : upwardPaths hω)
    (hp : atLevel t (edgeSideValues ω ω.heightFunction (startHalfEdge ω (.inl p.val))))
    (hq : atLevel t (edgeSideValues ω ω.heightFunction (startHalfEdge ω (.inl q.val))))
    {u v : Fin (N + 1) × Fin (m + 2)} (huv : CylinderFaceAdjacent u v)
    (hu : t < ω.heightFunction u.1 u.2) (hv : t < ω.heightFunction v.1 v.2) :
    pathHeightDifference hω p q u.1.val u.2 = pathHeightDifference hω p q v.1.val v.2 := by
  let f := ω.heightFunction
  let F := pathHeightDifference hω p q
  have hval := ω.heightFunction_sideValuesAgree hω hhalf
  have hpS := pathEdges_subset_sideValueEdges hω hval (atLevel t) (.inl p.val) hp
  have hqS := pathEdges_subset_sideValueEdges hω hval (atLevel t) (.inl q.val) hq
  have he (i : Fin (N + 1)) (j : Fin (m + 2)) (h1 : t < f i j) (h2 : t < f (nxt i) j) :
      F (nxt i).val j = F i.val j := by
    have hnot : i ∉ (sideValueEdges ω f (atLevel t)).vert j := by
      intro hsel
      have h := (mem_level_vertical_iff (ω := ω) hhalf t i j).mp hsel
      change (f i j = t ∧ f (nxt i) j = t + 1) ∨ (f i j = t + 1 ∧ f (nxt i) j = t) at h
      rcases h with h | h <;> omega
    have hpn : i ∉ (upwardEdges hω p).vert j := fun h => hnot (hpS.1 j h)
    have hqn : i ∉ (upwardEdges hω q).vert j := fun h => hnot (hqS.1 j h)
    have h := pathHeightDifference_east hω p q i.val j
    change F ((i.val : ℤ) + 1) j - F i.val j = _ at h
    rw [← periodic_height_next F (pathHeightDifference_periodic hω p q) i j] at h
    simpa only [cylinderColumn_cast, if_neg hpn, if_neg hqn, sub_zero, sub_eq_zero] using h
  have hn (i : Fin (N + 1)) (j : Fin (m + 1)) (h1 : t < f i j.castSucc) (h2 : t < f i j.succ) :
      F i.val j.succ = F i.val j.castSucc := by
    have hnot : prv i ∉ (sideValueEdges ω f (atLevel t)).horiz j := by
      intro hsel
      have h := (mem_level_horizontal_iff hω t (prv i) j).mp hsel
      rw [show nxt (prv i) = i from (finRotate (N + 1)).apply_symm_apply i] at h
      change (f i j.castSucc = t ∧ f i j.succ = t + 1) ∨
        (f i j.castSucc = t + 1 ∧ f i j.succ = t) at h
      rcases h with h | h <;> omega
    have hpn : prv i ∉ (upwardEdges hω p).horiz j := fun h => hnot (hpS.2 j h)
    have hqn : prv i ∉ (upwardEdges hω q).horiz j := fun h => hnot (hqS.2 j h)
    have h := pathHeightDifference_north hω p q i.val j
    simpa only [cylinderColumn_cast, if_neg hpn, if_neg hqn, sub_zero, sub_eq_zero] using h
  change F u.1.val u.2 = F v.1.val v.2
  change t < f u.1 u.2 at hu
  change t < f v.1 v.2 at hv
  rcases huv with ⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow | hrow⟩
  · rw [hrow, hcol] at hu ⊢
    exact he _ _ hv hu
  · rw [← hrow, hcol] at hv ⊢
    exact (he _ _ hu hv).symm
  · let j : Fin (m + 1) := ⟨u.2.val, by have := v.2.isLt; omega⟩
    have hu' : u.2 = j.castSucc := Fin.ext rfl
    have hv' : v.2 = j.succ := Fin.ext hrow.symm
    rw [hu', hcol] at hu ⊢
    rw [hv'] at hv ⊢
    exact (hn _ _ hu hv).symm
  · let j : Fin (m + 1) := ⟨v.2.val, by have := u.2.isLt; omega⟩
    have hu' : u.2 = j.succ := Fin.ext hrow.symm
    have hv' : v.2 = j.castSucc := Fin.ext rfl
    rw [hu', hcol] at hu ⊢
    rw [hv'] at hv ⊢
    exact hn _ _ hv hu

/-- Two high starts separated in both bottom arcs by low crossings cannot be
joined using nearest-neighbour faces above the interface. -/
theorem not_reachable_above_of_interlaced_crossings (hω : ω.IceRule)
    (hhalf : 2 * k = N + 1) (t : ℤ) {a b c d L H : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + (N + 1 : ℕ))
    (hL : L < t) (hH : t + 1 < H)
    (ha : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) a) H)
    (hb : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) b) L)
    (hc : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) c) H)
    (hd : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) d) L) :
    ¬ Relation.ReflTransGen (fun u v : Fin (N + 1) × Fin (m + 2) =>
      CylinderFaceAdjacent u v ∧ t < ω.heightFunction u.1 u.2 ∧ t < ω.heightFunction v.1 v.2)
      (cylinderColumn (N + 1) a, 0) (cylinderColumn (N + 1) c, 0) := by
  obtain ⟨x, hax, hxb, p, hp, hpSide⟩ := exists_upwardInterfacePath hω hhalf t hab hH hL ha hb
  obtain ⟨y, hcy, hyd, q, hq, hqSide⟩ := exists_upwardInterfacePath hω hhalf t hcd hH hL hc hd
  let F := pathHeightDifference hω p q
  let col := cylinderColumn (N + 1)
  let B (i : ℤ) : ℤ := F i 0 + if x < i then 2 else 0
  have heq (i j : ℤ) (hia : a ≤ i) (hja : a ≤ j) (hid : i < d) (hjd : j < d) :
      col i = col j → i = j := by
    intro he
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact cylinderColumn_ne_of_sub_lt h (by omega) he
    · exact cylinderColumn_ne_of_sub_lt h (by omega) he.symm
  have hstep (i : ℤ) (hia : a ≤ i) (hic : i < c) : B (i + 1) = B i := by
    have hmember : col i ∈ (upwardEdges hω p).vert 0 ↔ i = x := by
      rw [pathEdges_vert_zero_of_upward hω p.val p.2, Finset.mem_singleton, hp]
      exact ⟨heq i x hia hax (by omega) (by omega), fun h => congrArg col h⟩
    have hn : col i ∉ (upwardEdges hω q).vert 0 := by
      rw [pathEdges_vert_zero_of_upward hω q.val q.2, Finset.mem_singleton, hq]
      exact fun h => (show i ≠ y by omega) (heq i y hia (by omega) (by omega) hyd h)
    have h := pathHeightDifference_east hω p q i 0
    change F (i + 1) 0 - F i 0 =
      (if col i ∈ (upwardEdges hω p).vert 0 then 2 * ω.east i 0 else 0) -
        (if col i ∈ (upwardEdges hω q).vert 0 then 2 * ω.east i 0 else 0) at h
    simp only [hmember, if_neg hn, sub_zero] at h
    dsimp only [B]
    by_cases hi : i = x
    · subst i
      have hbit : col x ∈ (ω.1 0).1 := by
        change cylinderColumn (N + 1) x ∈ _
        rw [← hp]
        exact p.val.2
      have hgrad : ω.east x 0 = -1 := by
        change 1 - 2 * toInt (decide (col x ∈ (ω.1 0).1)) = -1
        rw [decide_eq_true hbit]
        decide
      rw [if_pos rfl, hgrad] at h
      rw [if_pos (by omega : x < x + 1), if_neg (lt_irrefl x)]
      omega
    · rw [if_neg hi] at h
      split_ifs <;> omega
  have htel (n : ℕ) (hn : n ≤ (c - a).toNat) : B (a + n) = B a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, hstep (a + n) (by omega) (by omega)]
      exact ih (by omega)
  have h := htel (c - a).toNat le_rfl
  rw [show a + ((c - a).toNat : ℤ) = c by omega] at h
  have hdiff : F c 0 ≠ F a 0 := by
    simp only [B, if_pos (show x < c by omega), if_neg (show ¬ x < a by omega)] at h
    omega
  intro hreach
  let D (v : Fin (N + 1) × Fin (m + 2)) := F v.1.val v.2
  have heq_of_reach {u v : Fin (N + 1) × Fin (m + 2)}
      (hr : Relation.ReflTransGen (fun u v => CylinderFaceAdjacent u v ∧
        t < ω.heightFunction u.1 u.2 ∧ t < ω.heightFunction v.1 v.2) u v) :
      D u = D v := by
    induction hr with
    | refl => rfl
    | @tail u v hpre hnext ih =>
      exact ih.trans (pathHeightDifference_eq_of_above_interface hω hhalf t p q hpSide hqSide
        hnext.1 hnext.2.1 hnext.2.2)
  have hlift (z : ℤ) : D (col z, 0) = F z 0 :=
    periodic_eq_cylinderColumn (fun i => F i 0)
      (fun i => congrFun (pathHeightDifference_periodic hω p q i) 0) z
  have he := heq_of_reach hreach
  change D (col a, 0) = D (col c, 0) at he
  rw [hlift, hlift] at he
  exact hdiff he.symm

/-- The faces above an interface that separates high and low vertical
crossings admit an injective planar lift preserving face adjacency. -/
theorem exists_planarEmbedding_above_levelInterface (hω : ω.IceRule)
    (hhalf : 2 * k = N + 1) (t : ℤ) {a b H L : ℤ} (hab : a < b)
    (hH : t + 1 < H) (hL : L < t)
    (ha : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) a) H)
    (hb : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) b) L) :
    let D := {u : Fin (N + 1) × Fin (m + 2) // t < ω.heightFunction u.1 u.2}
    ∃ e : D ↪ (ℤ × ℤ),
      (∀ u : D, cylinderColumn (N + 1) (e u).1 = u.1.1 ∧ (e u).2 = (u.1.2.val : ℤ)) ∧
      ∀ u v : D, CylinderFaceAdjacent u.1 v.1 ↔
        ((e u).2 = (e v).2 ∧ ((e u).1 = (e v).1 + 1 ∨ (e v).1 = (e u).1 + 1)) ∨
        ((e u).1 = (e v).1 ∧ ((e u).2 + 1 = (e v).2 ∨ (e v).2 + 1 = (e u).2)) := by
  obtain ⟨_, _, _, p, _, hside⟩ := exists_upwardInterfacePath hω hhalf t hab hH hL ha hb
  let D := {u : Fin (N + 1) × Fin (m + 2) // t < ω.heightFunction u.1 u.2}
  let f := ω.heightFunction
  let ξ := reverseUpwardPath hω p
  let δ (i : ℤ) (j : Fin (m + 2)) := ξ.height i j - ω.height i j
  let x (i : Fin (N + 1)) (j : Fin (m + 2)) : ℤ :=
    (i.val : ℤ) - ((N + 1 : ℕ) : ℤ) * (δ i.val j / 2)
  have hcol (i : Fin (N + 1)) (j : Fin (m + 2)) : cylinderColumn (N + 1) (x i j) = i := by
    have hm : (x i j : ZMod (N + 1)) = ((i.val : ℤ) : ZMod (N + 1)) := by
      dsimp only [x]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]
    exact (congrArg (ZMod.finEquiv (N + 1)).symm hm).trans (cylinderColumn_cast i)
  have hperiod (i : ℤ) (j : Fin (m + 2)) : δ (i + (N + 1 : ℕ)) j = δ i j + 2 := by
    have hξ := ξ.height_period i j
    have hωp := ω.height_period i j
    change ξ.height (i + (N + 1 : ℕ)) j - ξ.height i j =
      ((N + 1 : ℕ) : ℤ) - 2 * (((upwardEdges hω p).reverseVert ω 0).card : ℤ) at hξ
    have hcount := card_reverseVert_zero_of_upward hω p.val p.2
    change ((upwardEdges hω p).reverseVert ω 0).card = k - 1 at hcount
    dsimp only [δ]
    omega
  have hsel := pathEdges_subset_sideValueEdges hω (ω.heightFunction_sideValuesAgree hω hhalf)
    (atLevel t) (.inl p.val) hside
  have he (i : Fin (N + 1)) (j : Fin (m + 2)) (hi : t < f i j) (hnext : t < f (nxt i) j) :
      x (nxt i) j = x i j + 1 := by
    have hnot : i ∉ (upwardEdges hω p).vert j := by
      intro h
      have h' := (mem_level_vertical_iff (ω := ω) hhalf t i j).mp (hsel.1 j h)
      change (f i j = t ∧ f (nxt i) j = t + 1) ∨ (f i j = t + 1 ∧ f (nxt i) j = t) at h'
      rcases h' with h' | h' <;> omega
    have hw : ξ.east i.val j = ω.east i.val j := by
      change (CylinderEdgeSet.reverse _ hω).east (i.val : ℤ) j = _
      rw [CylinderEdgeSet.east_reverse, cylinderColumn_cast, if_neg hnot]
    have hξ := ξ.height_east i.val j
    have hωd := ω.height_east i.val j
    rw [hw] at hξ
    have hstep : δ ((i.val : ℤ) + 1) j = δ i.val j := by dsimp only [δ]; omega
    by_cases hl : i = Fin.last N
    · subst i
      have hd := hperiod 0 j
      simp only [zero_add, Nat.cast_add, Nat.cast_one] at hd
      simp only [Fin.val_last] at hstep
      rw [hstep] at hd
      have hh : δ (N : ℤ) j / 2 = δ 0 j / 2 + 1 := by rw [hd]; omega
      simp only [x, nxt, finRotate_last, Fin.val_zero, Nat.cast_zero, Fin.val_last, hh]
      push_cast
      ring
    · have hi' : ((nxt i).val : ℤ) = (i.val : ℤ) + 1 := by
        exact_mod_cast (coe_finRotate_of_ne_last hl)
      simp only [x, hi', hstep]
      ring
  have hn (i : Fin (N + 1)) (j : Fin (m + 1)) (hi : t < f i j.castSucc) (hj : t < f i j.succ) :
      x i j.succ = x i j.castSucc := by
    have hnot : prv i ∉ (upwardEdges hω p).horiz j := by
      intro h
      have h' := (mem_level_horizontal_iff hω t (prv i) j).mp (hsel.2 j h)
      rw [show nxt (prv i) = i from (finRotate (N + 1)).apply_symm_apply i] at h'
      change (f i j.castSucc = t ∧ f i j.succ = t + 1) ∨
        (f i j.castSucc = t + 1 ∧ f i j.succ = t) at h'
      rcases h' with h' | h' <;> omega
    have hw : ξ.north i.val j = ω.north i.val j := by
      change (CylinderEdgeSet.reverse _ hω).north (i.val : ℤ) j = _
      rw [CylinderEdgeSet.north_reverse, cylinderColumn_cast, if_neg hnot]
    have hξ := CylinderSectorConfig.height_north (reverseUpwardPath_iceRule hω p) i.val j
    have hωd := CylinderSectorConfig.height_north hω i.val j
    change ξ.height i.val j.succ - ξ.height i.val j.castSucc = ξ.north i.val j at hξ
    rw [hw] at hξ
    have hstep : δ i.val j.succ = δ i.val j.castSucc := by dsimp only [δ]; omega
    simp only [x, hstep]
  let e (u : D) : ℤ × ℤ := (x u.1.1 u.1.2, (u.1.2.val : ℤ))
  have hcol' (u : D) : cylinderColumn (N + 1) (e u).1 = u.1.1 := hcol _ _
  have heinj : Function.Injective e := by
    intro u v h
    apply Subtype.ext
    apply Prod.ext
    · rw [← hcol' u, ← hcol' v, h]
    · apply Fin.ext
      have he := congrArg Prod.snd h
      change (u.1.2.val : ℤ) = (v.1.2.val : ℤ) at he
      exact_mod_cast he
  refine ⟨⟨e, heinj⟩, fun u => ⟨hcol' u, rfl⟩, ?_⟩
  intro u v
  change CylinderFaceAdjacent u.1 v.1 ↔
    ((e u).2 = (e v).2 ∧ ((e u).1 = (e v).1 + 1 ∨ (e v).1 = (e u).1 + 1)) ∨
      ((e u).1 = (e v).1 ∧ ((e u).2 + 1 = (e v).2 ∨ (e v).2 + 1 = (e u).2))
  constructor
  · intro h
    have hu : t < f u.1.1 u.1.2 := u.2
    have hv : t < f v.1.1 v.1.2 := v.2
    dsimp only [e]
    rcases h with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
    · rw [hr, hc] at hu ⊢
      exact Or.inl ⟨rfl, Or.inl (he _ _ hv hu)⟩
    · rw [← hr, hc] at hv ⊢
      exact Or.inl ⟨rfl, Or.inr (he _ _ hu hv)⟩
    · let j : Fin (m + 1) := ⟨u.1.2.val, by have := v.1.2.isLt; omega⟩
      have hu' : u.1.2 = j.castSucc := Fin.ext rfl
      have hv' : v.1.2 = j.succ := Fin.ext hr.symm
      rw [hu', hc] at hu ⊢
      rw [hv'] at hv ⊢
      exact Or.inr ⟨(hn _ _ hu hv).symm, Or.inl (by simp)⟩
    · let j : Fin (m + 1) := ⟨v.1.2.val, by have := u.1.2.isLt; omega⟩
      have hu' : u.1.2 = j.succ := Fin.ext hr.symm
      have hv' : v.1.2 = j.castSucc := Fin.ext rfl
      rw [hu', hc] at hu ⊢
      rw [hv'] at hv ⊢
      exact Or.inr ⟨hn _ _ hv hu, Or.inr (by simp)⟩
  · rintro (⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩)
    · change (u.1.2.val : ℤ) = (v.1.2.val : ℤ) at hr
      refine Or.inl ⟨Fin.ext (by exact_mod_cast hr), Or.inl ?_⟩
      rw [← hcol' u, ← hcol' v, hc, cylinderColumn_succ]
    · change (u.1.2.val : ℤ) = (v.1.2.val : ℤ) at hr
      refine Or.inl ⟨Fin.ext (by exact_mod_cast hr), Or.inr ?_⟩
      rw [← hcol' v, ← hcol' u, hc, cylinderColumn_succ]
    · refine Or.inr ⟨by rw [← hcol' u, ← hcol' v, hc], Or.inl ?_⟩
      change (u.1.2.val : ℤ) + 1 = (v.1.2.val : ℤ) at hr
      omega
    · refine Or.inr ⟨by rw [← hcol' u, ← hcol' v, hc], Or.inr ?_⟩
      change (v.1.2.val : ℤ) + 1 = (u.1.2.val : ℤ) at hr
      omega


end
end SquareIce.Environment.Torus.SixVertexRowTrace
