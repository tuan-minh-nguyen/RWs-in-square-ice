import SquareIce.SixVertexCylinderRootedLevels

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
    ∃ p : ThroughPaths hω, bottomColumn hω p = i := by
  by_cases hbit : i ∈ (ω.1 0).1
  · let a : (ω.1 0).1 := ⟨i, hbit⟩
    rcases he : exitMatching hω (.inl a) with b | b
    · exfalso
      apply hret
      refine Finset.mem_biUnion.mpr ⟨.inl a, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by simp [he], hi⟩
      · exact (mem_pathEdges_vert_zero_iff hω (startHalfEdge_isStart ω (.inl a)) i).mpr (Or.inl rfl)
    · exact ⟨.inl ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [he]⟩⟩, rfl⟩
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
      refine ⟨.inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [he]⟩⟩, ?_⟩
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

/-- In every bottom interval between the starts of two crossings on opposite
sides of the two interface heights, a crossing at the upper interface height
starts strictly inside the interval. The interval is read on the covering strip. -/
theorem exists_intermediate_rootedVerticalLevelCrossing (hω : ω.IceRule)
    (hhalf : 2 * k = N + 1) (t : ℤ) {a b A B : ℤ} (hab : a < b)
    (hlevels : (A < t ∧ t + 1 < B) ∨ (B < t ∧ t + 1 < A))
    (ha : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) a) A)
    (hb : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) b) B) :
    ∃ z : ℤ, a < z ∧ z < b ∧
      HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) z) (t + 1) := by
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
  have hcolor : χ (c a) ≠ χ (c b) := by
    rcases hlevels with h | h
    · simp only [χ, ha0, hb0, if_pos h.1.le, if_neg (show ¬ B ≤ t by omega)]
      decide
    · simp only [χ, ha0, hb0, if_pos h.1.le, if_neg (show ¬ A ≤ t by omega)]
      decide
  let s := bottomReturningEdges hω t
  let E := sideValueEdges ω f (atLevel t)
  obtain ⟨z, haz, hzb, hE, hs⟩ : ∃ z : ℤ, a ≤ z ∧ z < b ∧
      c z ∈ E.vert 0 ∧ c z ∉ s.vert 0 := by
    by_contra hnone
    have hstep (z : ℤ) (haz : a ≤ z) (hzb : z < b) : U (z + 1) = U z := by
      let i := c z
      have hcz : c (z + 1) = nxt i := cylinderColumn_succ z
      have he := returnPotential_east hω hhalf t i 0
      change D (nxt i) 0 - D i 0 =
        if i ∈ s.vert 0 then -2 * (f (nxt i) 0 - f i 0) else 0 at he
      change D (c (z + 1)) 0 + 2 * χ (c (z + 1)) = D i 0 + 2 * χ i
      rw [hcz]
      by_cases hi : i ∈ s.vert 0
      · have hcut := (mem_level_vertical_iff (ω := ω) hhalf t i 0).mp
          ((bottomReturningEdges_subset hω hhalf t).1 0 hi)
        change (f i 0 = t ∧ f (nxt i) 0 = t + 1) ∨
          (f i 0 = t + 1 ∧ f (nxt i) 0 = t) at hcut
        rw [if_pos hi] at he
        dsimp only [χ]
        split_ifs <;> rcases hcut with h | h <;> omega
      · have hno : i ∉ E.vert 0 := fun h => hnone ⟨z, haz, hzb, h, hi⟩
        rw [if_neg hi] at he
        have hu := (ω.isCylinderHeight hω hhalf).1 i 0
        change |f (nxt i) 0 - f i 0| = 1 at hu
        have hdiff := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hu
        have hn := fun h => hno ((mem_level_vertical_iff (ω := ω) hhalf t i 0).mpr h)
        change ¬ ((f i 0 = t ∧ f (nxt i) 0 = t + 1) ∨
          (f i 0 = t + 1 ∧ f (nxt i) 0 = t)) at hn
        dsimp only [χ]
        split_ifs <;> rcases hdiff with h | h <;> omega
    have htel (d : ℕ) (hd : d ≤ (b - a).toNat) : U (a + d) = U a := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Nat.cast_succ, ← add_assoc, hstep (a + d) (by omega) (by omega)]
        exact ih (by omega)
    have h := htel (b - a).toNat le_rfl
    rw [show a + ((b - a).toNat : ℤ) = b by omega] at h
    change D (c b) 0 + 2 * χ (c b) = D (c a) 0 + 2 * χ (c a) at h
    exact hcolor (by omega)
  have hside := (mem_sideValueEdges_bottom_iff ω f (atLevel t) (c z)).mp hE
  obtain ⟨p, hp⟩ := exists_throughPath_of_not_mem_bottomReturningEdges hω hhalf t (c z) hside hs
  obtain ⟨n, v, hstart, hexit, hlevel, hwalk⟩ :=
    exists_throughPath_leftCompanion_levelWalk hω (ω.heightFunction_sideValuesAgree hω hhalf) p
  rw [hp, leftCompanion_bottom] at hstart
  rw [hp] at hlevel
  have hlevel' (i : Fin (n + 1)) : f (v i).1 (v i).2 = t + 1 := (hlevel i).trans hside.1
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


end
end SquareIce.Environment.Torus.SixVertexRowTrace
