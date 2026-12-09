import SquareIce.SixVertexCylinderHeight
import SquareIce.SixVertexCylinderPaths

set_option warningAsError true

/-!
# Height differences for reversals of cylinder paths

For two upward paths, the corresponding single-path reversals have the same
up-arrow count. We compare their heights on the covering strip. The difference
is periodic and its bottom values distinguish the interval between the two
paths. This is the interval used in the reversal of Duminil-Copin, Karrila,
Manolescu and Oulamara, DOI 10.4171/JEMS/1436, Lemma 4.2.
-/

open Finset
open SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

noncomputable section

namespace CylinderEdgeSet

variable {N m k : ℕ} {ω : CylinderSectorConfig (N + 1) m k}
  {s : CylinderEdgeSet (N + 1) m}

private theorem east_reverse (hs : s.Paired ω) (hω : ω.IceRule)
    (i : ℤ) (j : Fin (m + 1)) : (reverse hs hω).east i j =
    if cylinderColumn (N + 1) i ∈ s.vert j then -ω.east i j else ω.east i j := by
  simp only [CylinderSectorConfig.east, reverse, reverseVert]
  by_cases h₁ : cylinderColumn (N + 1) i ∈ s.vert j <;>
    by_cases h₂ : cylinderColumn (N + 1) i ∈ (ω.1 j).1 <;> simp [h₁, h₂, toInt]

private theorem north_reverse (hs : s.Paired ω) (hω : ω.IceRule)
    (i : ℤ) (j : Fin m) : (reverse hs hω).north i j =
    if prv (cylinderColumn (N + 1) i) ∈ s.horiz j then -ω.north i j else ω.north i j := by
  simp only [CylinderSectorConfig.north, reverse, reverseHoriz_eq]
  split_ifs <;> cases ω.2 j (prv (cylinderColumn (N + 1) i)) <;> decide

/-- For the west-to-north and east-to-south pairing, the two faces on the
same side of a turn have equal heights after reversing paths. -/
theorem height_ne_eq_sw_of_leftTurn (hs : s.Paired ω) (hω : ω.IceRule)
    (i : ℤ) (j : Fin m)
    (hm : CylinderPort.mate (ω.2 j (prv (cylinderColumn (N + 1) i)))
      (ω.2 j (cylinderColumn (N + 1) i))
      (decide (cylinderColumn (N + 1) i ∈ (ω.1 j.castSucc).1))
      (decide (cylinderColumn (N + 1) i ∈ (ω.1 j.succ).1)) .west = .north) :
    (reverse hs hω).height (i + 1) j.succ = (reverse hs hω).height i j.castSucc := by
  let p := cylinderColumn (N + 1) i
  have hsel := hs j p .west
  rw [hm] at hsel
  have hsel' : p ∈ s.vert j.succ ↔ prv p ∈ s.horiz j := decide_eq_decide.mp hsel
  have hmate := CylinderPort.incoming_mate ((inDegree_eq_two_iff ..).2 (hω j p)) .west
  rw [hm] at hmate
  have ha : decide (p ∈ (ω.1 j.succ).1) = ω.2 j (prv p) := by
    change (!decide (p ∈ (ω.1 j.succ).1)) = !ω.2 j (prv p) at hmate
    simpa only [Bool.not_not] using congrArg Bool.not hmate
  have hsum : (reverse hs hω).east i j.succ + (reverse hs hω).north i j = 0 := by
    rw [east_reverse, north_reverse]
    change (if p ∈ s.vert j.succ then -ω.east i j.succ else ω.east i j.succ) +
      (if prv p ∈ s.horiz j then -ω.north i j else ω.north i j) = 0
    have hzero : ω.east i j.succ + ω.north i j = 0 := by
      change 1 - 2 * toInt (decide (p ∈ (ω.1 j.succ).1)) + (2 * toInt (ω.2 j (prv p)) - 1) = 0
      rw [ha]
      ring
    simp only [hsel']
    split_ifs <;> linarith
  linarith [(reverse hs hω).height_east i j.succ,
    CylinderSectorConfig.height_north (reverse_iceRule hs hω) i j]

/-- For the west-to-south and east-to-north pairing, the other two faces
on opposite corners of the vertex have equal heights after reversal. -/
theorem height_nw_eq_se_of_rightTurn (hs : s.Paired ω) (hω : ω.IceRule)
    (i : ℤ) (j : Fin m)
    (hm : CylinderPort.mate (ω.2 j (prv (cylinderColumn (N + 1) i)))
      (ω.2 j (cylinderColumn (N + 1) i))
      (decide (cylinderColumn (N + 1) i ∈ (ω.1 j.castSucc).1))
      (decide (cylinderColumn (N + 1) i ∈ (ω.1 j.succ).1)) .west = .south) :
    (reverse hs hω).height i j.succ = (reverse hs hω).height (i + 1) j.castSucc := by
  let p := cylinderColumn (N + 1) i
  have hsel := hs j p .west
  rw [hm] at hsel
  have hsel' : p ∈ s.vert j.castSucc ↔ prv p ∈ s.horiz j := decide_eq_decide.mp hsel
  have hmate := CylinderPort.incoming_mate ((inDegree_eq_two_iff ..).2 (hω j p)) .west
  rw [hm] at hmate
  have ha : decide (p ∈ (ω.1 j.castSucc).1) = !ω.2 j (prv p) := hmate
  have hdiff : (reverse hs hω).east i j.castSucc = (reverse hs hω).north i j := by
    rw [east_reverse, north_reverse]
    change (if p ∈ s.vert j.castSucc then -ω.east i j.castSucc else ω.east i j.castSucc) =
      (if prv p ∈ s.horiz j then -ω.north i j else ω.north i j)
    have he : ω.east i j.castSucc = ω.north i j := by
      change 1 - 2 * toInt (decide (p ∈ (ω.1 j.castSucc).1)) = 2 * toInt (ω.2 j (prv p)) - 1
      rw [ha]
      cases ω.2 j (prv p) <;> norm_num [toInt]
    simp only [hsel', he]
  linarith [(reverse hs hω).height_east i j.castSucc,
    CylinderSectorConfig.height_north (reverse_iceRule hs hω) i j]

end CylinderEdgeSet

namespace CylinderHalfEdge

variable {N m k : ℕ} {ω : CylinderSectorConfig (N + 1) (m + 1) k}

/-- The cylinder obtained by reversing one bottom-to-top path. -/
def reverseUpwardPath (hω : ω.IceRule) (a : upwardPaths hω) :=
  CylinderEdgeSet.reverse (pathEdges_paired hω (startHalfEdge_isStart ω (.inl a.val))) hω

theorem reverseUpwardPath_iceRule (hω : ω.IceRule) (a : upwardPaths hω) :
    (reverseUpwardPath hω a).IceRule := CylinderEdgeSet.reverse_iceRule _ _

/-- The difference of the heights after the two single-path reversals. -/
def pathHeightDifference (hω : ω.IceRule) (a b : upwardPaths hω)
    (i : ℤ) (j : Fin (m + 2)) : ℤ :=
  (reverseUpwardPath hω b).height i j - (reverseUpwardPath hω a).height i j

/-- The difference descends to the cylinder even in a sector with nonzero tilt. -/
theorem pathHeightDifference_periodic (hω : ω.IceRule) (a b : upwardPaths hω) :
    Function.Periodic (pathHeightDifference hω a b) (N + 1 : ℕ) := by
  intro i
  funext j
  have ha := (reverseUpwardPath hω a).height_period i j
  have hb := (reverseUpwardPath hω b).height_period i j
  simp only [card_reverseVert_zero_of_upward hω a.val a.property] at ha
  simp only [card_reverseVert_zero_of_upward hω b.val b.property] at hb
  change pathHeightDifference hω a b (i + (↑(N + 1) : ℤ)) j = pathHeightDifference hω a b i j
  unfold pathHeightDifference
  linarith

private theorem cylinderColumn_natCast (i : Fin (N + 1)) : cylinderColumn (N + 1) i.val = i := by
  change (↑(i.val : ℤ) : ZMod (N + 1)) = i
  rw [Int.cast_natCast]
  exact Fin.cast_val_eq_self i

private theorem east_reverseUpwardPath_zero (hω : ω.IceRule) (a : upwardPaths hω)
    (i : Fin (N + 1)) :
    (reverseUpwardPath hω a).east i.val 0 = ω.east i.val 0 + if i = a.val.val then 2 else 0 := by
  have hs := pathEdges_vert_zero_of_upward hω a.val a.property
  simp only [CylinderSectorConfig.east, cylinderColumn_natCast]
  change 1 - 2 * toInt (decide (i ∈ (pathEdges hω
    (startHalfEdge_isStart ω (.inl a.val))).reverseVert ω 0)) = _
  rw [CylinderEdgeSet.reverseVert, hs]
  by_cases hi : i = a.val.val
  · subst i
    simp [toInt, a.val.property]
  · by_cases hm : i ∈ (ω.1 0).1 <;> simp [toInt, hi, hm]

/-- At the bottom of the cylinder, the height difference is `-2` inside the
interval between the entry edges and `0` outside. -/
theorem pathHeightDifference_bottom (hω : ω.IceRule) (a b : upwardPaths hω)
    (hab : a.val.val < b.val.val) (i : Fin (N + 1)) :
    pathHeightDifference hω a b i.val 0 = if a.val.val < i ∧ i ≤ b.val.val then -2 else 0 := by
  induction i using Fin.induction with
  | zero => simp [pathHeightDifference]
  | succ i ih =>
      have ha := (reverseUpwardPath hω a).height_east (i.castSucc.val : ℤ) (0 : Fin (m + 2))
      have hb := (reverseUpwardPath hω b).height_east (i.castSucc.val : ℤ) (0 : Fin (m + 2))
      rw [east_reverseUpwardPath_zero hω a] at ha
      rw [east_reverseUpwardPath_zero hω b] at hb
      have he : (i.castSucc.val : ℤ) + 1 = (i.succ.val : ℤ) := by simp
      rw [he] at ha hb
      have hinc : pathHeightDifference hω a b i.succ.val 0 -
          pathHeightDifference hω a b i.castSucc.val 0 =
        (if i.castSucc = b.val.val then 2 else 0) - (if i.castSucc = a.val.val then 2 else 0) := by
        unfold pathHeightDifference
        linarith
      rw [ih] at hinc
      simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hinc ⊢
      have hab' : a.val.val.val < b.val.val.val := hab
      split_ifs at hinc ⊢ <;> omega

private theorem periodic_height_next (F : ℤ → Fin (m + 2) → ℤ)
    (hF : Function.Periodic F (N + 1 : ℕ)) (i : Fin (N + 1)) (j : Fin (m + 2)) :
    F (nxt i).val j = F ((i.val : ℤ) + 1) j := by
  by_cases hi : i = Fin.last N
  · subst i
    have hp := congrFun (hF 0) j
    simpa only [nxt, finRotate_last, Fin.val_zero, Fin.val_last, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one, zero_add] using hp.symm
  · have hi' : ((nxt i).val : ℤ) = (i.val : ℤ) + 1 := by
      exact_mod_cast (coe_finRotate_of_ne_last hi)
    rw [hi']

/-- The periodic difference of the two reversed heights is constant on the
companion faces at every paired turn of the original cylinder. -/
theorem pathHeightDifference_sideValuesAgree (hω : ω.IceRule) (a b : upwardPaths hω) :
    SideValuesAgree ω (fun i j => pathHeightDifference hω a b i.val j) := by
  intro j i
  have ha := pathEdges_paired hω (startHalfEdge_isStart ω (.inl a.val))
  have hb := pathEdges_paired hω (startHalfEdge_isStart ω (.inl b.val))
  constructor
  · intro hmate
    change pathHeightDifference hω a b (nxt i).val j.succ = pathHeightDifference hω a b i.val j.castSucc
    rw [periodic_height_next _ (pathHeightDifference_periodic hω a b)]
    have hne {s : CylinderEdgeSet (N + 1) (m + 1)} (hs : s.Paired ω) :=
      CylinderEdgeSet.height_ne_eq_sw_of_leftTurn hs hω (i.val : ℤ) j
    have hturn := show CylinderPort.mate _ _ _ _ .west = .north from hmate
    simp only [cylinderColumn_natCast] at hne
    unfold pathHeightDifference reverseUpwardPath
    rw [hne ha hturn, hne hb hturn]
  · intro hmate
    change pathHeightDifference hω a b i.val j.succ = pathHeightDifference hω a b (nxt i).val j.castSucc
    rw [periodic_height_next _ (pathHeightDifference_periodic hω a b)]
    have hnw {s : CylinderEdgeSet (N + 1) (m + 1)} (hs : s.Paired ω) :=
      CylinderEdgeSet.height_nw_eq_se_of_rightTurn hs hω (i.val : ℤ) j
    have hturn := show CylinderPort.mate _ _ _ _ .west = .south from hmate
    simp only [cylinderColumn_natCast] at hnw
    unfold pathHeightDifference reverseUpwardPath
    rw [hnw ha hturn, hnw hb hturn]

/-- Select all edges whose right-hand face has the value `-2` in the difference
of the two reversed heights. -/
def stripEdges (hω : ω.IceRule) (a b : upwardPaths hω) : CylinderEdgeSet (N + 1) (m + 1) :=
  sideValueEdges ω (fun i j => pathHeightDifference hω a b i.val j) (fun x => x.2 = -2)

/-- Selection by the height difference preserves the paired turns. -/
theorem stripEdges_paired (hω : ω.IceRule) (a b : upwardPaths hω) : (stripEdges hω a b).Paired ω :=
  sideValueEdges_paired hω (pathHeightDifference_sideValuesAgree hω a b) _

/-- The selected bottom edges are the interval from the first path to the
second path, including the first entry edge. -/
theorem stripEdges_vert_zero (hω : ω.IceRule) (a b : upwardPaths hω) (hab : a.val.val < b.val.val) :
    (stripEdges hω a b).vert 0 = Finset.Ico a.val.val b.val.val := by
  ext i
  rw [stripEdges, mem_sideValueEdges_vert_zero, Finset.mem_Ico]
  have ht (p : Fin (N + 1)) : pathHeightDifference hω a b p.val 0 = -2 ↔ a.val.val < p ∧ p ≤ b.val.val := by
    rw [pathHeightDifference_bottom hω a b hab]
    split <;> simp_all
  have hnxt : (a.val.val < nxt i ∧ nxt i ≤ b.val.val) ↔ a.val.val ≤ i ∧ i < b.val.val := by
    by_cases hi : i = Fin.last N
    · subst i
      simp only [nxt, finRotate_last, Fin.lt_def, Fin.le_def, Fin.val_zero, Fin.val_last]
      have hb := b.val.val.isLt
      omega
    · have hi' := coe_finRotate_of_ne_last hi
      simp only [Fin.lt_def, Fin.le_def] at *
      change ((nxt i : Fin (N + 1)).val : ℕ) = i.val + 1 at hi'
      omega
  split_ifs with hi
  · exact (ht _).trans hnxt
  · have hia : i ≠ a.val.val := fun h => hi (h.symm ▸ a.val.property)
    have hib : i ≠ b.val.val := fun h => hi (h.symm ▸ b.val.property)
    rw [ht]
    simp only [Fin.lt_def, Fin.le_def] at *
    omega

/-- The selected strip includes the edges of the first path and excludes
those of the second path. -/
theorem stripEdges_on_boundary_paths (hω : ω.IceRule) (a b : upwardPaths hω)
    (hab : a.val.val < b.val.val) (p : CylinderHalfEdge (N + 1) (m + 1)) :
    let F (i : Fin (N + 1)) (j : Fin (m + 2)) := pathHeightDifference hω a b i.val j
    (touches hω (startHalfEdge_isStart ω (.inl a.val)) p → (edgeSideValues ω F p).2 = -2) ∧
      (touches hω (startHalfEdge_isStart ω (.inl b.val)) p → (edgeSideValues ω F p).2 ≠ -2) := by
  let F (i : Fin (N + 1)) (j : Fin (m + 2)) := pathHeightDifference hω a b i.val j
  have hF : SideValuesAgree ω F := pathHeightDifference_sideValuesAgree hω a b
  have he (i : Fin (N + 1)) : i ∈ (stripEdges hω a b).vert 0 ↔
      (edgeSideValues ω F (.inr (.inl i))).2 = -2 :=
    mem_sideValueEdges_bottom_iff ω F (fun x => x.2 = -2) i
  have ha := (he a.val.val).1 (by
    rw [stripEdges_vert_zero hω a b hab]
    exact Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)
  have hb : (edgeSideValues ω F (.inr (.inl b.val.val))).2 ≠ -2 := by
    intro hb
    have hs := (he b.val.val).2 hb
    rw [stripEdges_vert_zero hω a b hab] at hs
    exact (lt_irrefl _) (Finset.mem_Ico.mp hs).2
  constructor
  · intro hp
    rw [edgeSideValues_eq_of_touches hω hF _ hp]
    exact ha
  · intro hp
    rw [edgeSideValues_eq_of_touches hω hF _ hp]
    exact hb

/-- Reverse the selected strip in the original cylinder. -/
def reverseStrip (hω : ω.IceRule) (a b : upwardPaths hω) :=
  CylinderEdgeSet.reverse (stripEdges_paired hω a b) hω

theorem reverseStrip_iceRule (hω : ω.IceRule) (a b : upwardPaths hω) :
    (reverseStrip hω a b).IceRule := CylinderEdgeSet.reverse_iceRule _ _

private theorem reverseStrip_height_diff_bottom (hω : ω.IceRule) (a b : upwardPaths hω)
    (hab : a.val.val < b.val.val) :
    let R := Finset.Ico a.val.val b.val.val
    (reverseStrip hω a b).height b.val.val.val 0 - (reverseStrip hω a b).height a.val.val.val 0 =
      ((R ∩ (ω.1 0).1).card : ℤ) - ((R \ (ω.1 0).1).card : ℤ) := by
  let R := Finset.Ico a.val.val b.val.val
  let ω' := reverseStrip hω a b
  let v (i : ℕ) := ω'.east (i : ℤ) 0
  have htel : ω'.height b.val.val.val 0 - ω'.height a.val.val.val 0 =
      ∑ i ∈ Finset.Ico a.val.val.val b.val.val.val, v i := by
    simp only [CylinderSectorConfig.height, Fin.val_zero, Finset.range_zero, Finset.sum_empty, zero_add]
    exact (Finset.sum_Ico_eq_sub v hab.le).symm
  let e : Fin (N + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hmap : R.map e = Finset.Ico a.val.val.val b.val.val.val := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      have hFin : a.val.val ≤ j ∧ j < b.val.val := Finset.mem_Ico.mp hj
      exact Finset.mem_Ico.mpr hFin
    · intro hi
      obtain ⟨hai, hib⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_map.mpr ⟨⟨i, hib.trans b.val.val.isLt⟩, Finset.mem_Ico.mpr ⟨hai, hib⟩, rfl⟩
  rw [← hmap, Finset.sum_map] at htel
  change ω'.height b.val.val.val 0 - ω'.height a.val.val.val 0 = _
  rw [htel]
  have hs (p : Fin (N + 1)) (hp : p ∈ R) : v (e p) = if p ∈ (ω.1 0).1 then 1 else -1 := by
    have hp' : p ∈ (stripEdges hω a b).vert 0 := by rwa [stripEdges_vert_zero hω a b hab]
    change (reverseStrip hω a b).east p.val 0 = _
    rw [reverseStrip, CylinderEdgeSet.east_reverse]
    simp only [cylinderColumn_natCast, if_pos hp', CylinderSectorConfig.east]
    by_cases h : p ∈ (ω.1 0).1 <;> norm_num [h, toInt]
  simp_rw [Finset.sum_congr rfl hs]
  rw [Finset.sum_ite]
  simp only [Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff, Finset.sum_const, nsmul_eq_mul,
    mul_one, mul_neg_one, sub_eq_add_neg]
  rfl

/-- There are two short upward paths such that reversing the selected strip
between them gives zero excess of upward arrows. -/
theorem exists_balancing_strip (hω : ω.IceRule) {L : ℕ} (hL : 0 < L)
    (hflux : (2 * k : ℤ) - (N + 1 : ℕ) = 2 * L) :
    ∃ a b : upwardPaths hω, a.val.val < b.val.val ∧
      L * (throughLength (.inl a) + throughLength (.inl b)) ≤ 2 * (m + 2) * (N + 1) ∧
      2 * ((stripEdges hω a b).reverseVert ω 0).card = N + 1 ∧
      (reverseStrip hω a b).height b.val.val.val 0 - (reverseStrip hω a b).height a.val.val.val 0 = L := by
  obtain ⟨p, q, hp, hq, hord, hsum, hlength⟩ := exists_short_balancing_cylinder_paths hω hL hflux
  rcases p with a | a
  swap
  · simp at hp
  rcases q with b | b
  swap
  · simp at hq
  have ht := signed_bottom_of_sideValueEdges hω (pathHeightDifference_sideValuesAgree hω a b)
    (fun x => x.2 = -2)
  change (((stripEdges hω a b).vert 0 ∩ (ω.1 0).1).card : ℤ) -
    (((stripEdges hω a b).vert 0 \ (ω.1 0).1).card : ℤ) =
      ∑ p : ThroughPaths hω, if bottomColumn hω p ∈ (stripEdges hω a b).vert 0 then throughSign p else 0 at ht
  rw [stripEdges_vert_zero hω a b hord] at ht
  simp only [Finset.mem_Ico] at ht
  have ht' := ht.trans ((Finset.sum_congr rfl (fun _ _ => if_congr Iff.rfl rfl rfl)).trans hsum)
  refine ⟨a, b, hord, hlength, ?_, (reverseStrip_height_diff_bottom hω a b hord).trans ht'⟩
  have hc := (stripEdges hω a b).card_reverseVert ω 0
  rw [stripEdges_vert_zero hω a b hord] at hc
  omega

/-- The two paths bounding the balanced strip yield vertical height crossings
separated by exactly half the original excess of upward arrows. -/
theorem exists_balanced_strip_levelCrossings (hω : ω.IceRule) {L : ℕ} (hL : 0 < L)
    (hflux : (2 * k : ℤ) - (N + 1 : ℕ) = 2 * L) :
    ∃ a b : upwardPaths hω, a.val.val < b.val.val ∧
      L * (throughLength (.inl a) + throughLength (.inl b)) ≤ 2 * (m + 2) * (N + 1) ∧
      2 * ((stripEdges hω a b).reverseVert ω 0).card = N + 1 ∧
      let F (i : Fin (N + 1)) (j : Fin (m + 2)) := (reverseStrip hω a b).height i.val j
      let H := F a.val.val 0
      HasVerticalLevelCrossing F H ∧ HasVerticalLevelCrossing F (H + L) := by
  obtain ⟨a, b, hab, hlength, hcount, hdifference⟩ := exists_balancing_strip hω hL hflux
  refine ⟨a, b, hab, hlength, hcount, ?_⟩
  let H := (reverseStrip hω a b).height
  have hperiod : Function.Periodic H (N + 1 : ℕ) :=
    ((reverseStrip hω a b).height_periodic_iff).2 hcount.symm
  have hagree : SideValuesAgree ω (fun i j => H i.val j) := by
    intro j i
    constructor
    · intro hmate
      change H (nxt i).val j.succ = H i.val j.castSucc
      rw [periodic_height_next H hperiod]
      apply CylinderEdgeSet.height_ne_eq_sw_of_leftTurn (stripEdges_paired hω a b) hω
      simpa only [cylinderColumn_natCast, pairedPort] using hmate
    · intro hmate
      change H i.val j.succ = H (nxt i).val j.castSucc
      rw [periodic_height_next H hperiod]
      apply CylinderEdgeSet.height_nw_eq_se_of_rightTurn (stripEdges_paired hω a b) hω
      simpa only [cylinderColumn_natCast, pairedPort] using hmate
  have hb := exists_leftCompanion_levelCrossing hω hagree b
  have hvalue : H b.val.val.val 0 = H a.val.val.val 0 + L := by
    change H b.val.val.val 0 - H a.val.val.val 0 = L at hdifference
    omega
  rw [hvalue] at hb
  exact ⟨exists_leftCompanion_levelCrossing hω hagree a, hb⟩

end CylinderHalfEdge

end

end SquareIce.Environment.Torus.SixVertexRowTrace
