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

open Filter Finset
open scoped Topology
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

/-- The edge set of an upward crossing used in the strip reversal. -/
noncomputable abbrev upwardEdges (hω : ω.IceRule) (a : upwardPaths hω) :
    CylinderEdgeSet (N + 1) (m + 1) := pathEdges hω (startHalfEdge_isStart ω (.inl a.val))

private theorem pathHeightDifference_east (hω : ω.IceRule) (a b : upwardPaths hω)
    (i : ℤ) (j : Fin (m + 2)) :
    pathHeightDifference hω a b (i + 1) j - pathHeightDifference hω a b i j =
      (if cylinderColumn (N + 1) i ∈ (upwardEdges hω a).vert j then 2 * ω.east i j else 0) -
      (if cylinderColumn (N + 1) i ∈ (upwardEdges hω b).vert j then 2 * ω.east i j else 0) := by
  have ha := (reverseUpwardPath hω a).height_east i j
  have hb := (reverseUpwardPath hω b).height_east i j
  simp only [reverseUpwardPath, CylinderEdgeSet.east_reverse] at ha hb
  unfold pathHeightDifference reverseUpwardPath
  dsimp only [upwardEdges]
  split_ifs at ha hb ⊢ <;> linarith

private theorem pathHeightDifference_north (hω : ω.IceRule) (a b : upwardPaths hω)
    (i : ℤ) (j : Fin (m + 1)) :
    pathHeightDifference hω a b i j.succ - pathHeightDifference hω a b i j.castSucc =
      (if prv (cylinderColumn (N + 1) i) ∈ (upwardEdges hω a).horiz j then 2 * ω.north i j else 0) -
      (if prv (cylinderColumn (N + 1) i) ∈ (upwardEdges hω b).horiz j then 2 * ω.north i j else 0) := by
  have ha := CylinderSectorConfig.height_north (reverseUpwardPath_iceRule hω a) i j
  have hb := CylinderSectorConfig.height_north (reverseUpwardPath_iceRule hω b) i j
  simp only [reverseUpwardPath, CylinderEdgeSet.north_reverse] at ha hb
  unfold pathHeightDifference reverseUpwardPath
  dsimp only [upwardEdges]
  split_ifs at ha hb ⊢ <;> linarith

/-- The periodic height difference is determined by the two directed paths.
Only the arrows along these paths enter its increments. -/
theorem pathHeightDifference_eq_of_path_arrows_eq
    {ξ : CylinderSectorConfig (N + 1) (m + 1) k} (hω : ω.IceRule) (hξ : ξ.IceRule)
    (a b : upwardPaths hω) (a' b' : upwardPaths hξ)
    (ha : upwardEdges hω a = upwardEdges hξ a') (hb : upwardEdges hω b = upwardEdges hξ b')
    (hvert : ∀ j i, i ∈ (upwardEdges hω a).vert j ∨ i ∈ (upwardEdges hω b).vert j →
      (i ∈ (ω.1 j).1 ↔ i ∈ (ξ.1 j).1))
    (hhoriz : ∀ j i, i ∈ (upwardEdges hω a).horiz j ∨ i ∈ (upwardEdges hω b).horiz j →
      ω.2 j i = ξ.2 j i) : pathHeightDifference hω a b = pathHeightDifference hξ a' b' := by
  let F := pathHeightDifference hω a b
  let G := pathHeightDifference hξ a' b'
  have he (i : ℤ) (j : Fin (m + 2)) : F (i + 1) j - F i j = G (i + 1) j - G i j := by
    simp only [F, G, pathHeightDifference_east, ← ha, ← hb]
    have horig (h : cylinderColumn (N + 1) i ∈ (upwardEdges hω a).vert j ∨
        cylinderColumn (N + 1) i ∈ (upwardEdges hω b).vert j) : ω.east i j = ξ.east i j := by
      exact congrArg (fun d => 1 - 2 * toInt d) (decide_eq_decide.mpr (hvert j _ h))
    by_cases h₁ : cylinderColumn (N + 1) i ∈ (upwardEdges hω a).vert j
    · simp only [horig (Or.inl h₁)]
    · by_cases h₂ : cylinderColumn (N + 1) i ∈ (upwardEdges hω b).vert j
      · simp only [horig (Or.inr h₂)]
      · simp only [if_neg h₁, if_neg h₂]
  have hn (i : ℤ) (j : Fin (m + 1)) : F i j.succ - F i j.castSucc = G i j.succ - G i j.castSucc := by
    simp only [F, G, pathHeightDifference_north, ← ha, ← hb]
    by_cases h₁ : prv (cylinderColumn (N + 1) i) ∈ (upwardEdges hω a).horiz j
    · simp only [CylinderSectorConfig.north, hhoriz j _ (Or.inl h₁)]
    · by_cases h₂ : prv (cylinderColumn (N + 1) i) ∈ (upwardEdges hω b).horiz j
      · simp only [CylinderSectorConfig.north, hhoriz j _ (Or.inr h₂)]
      · simp only [if_neg h₁, if_neg h₂]
  have hzero (j : Fin (m + 2)) : F 0 j = G 0 j := by
    induction j using Fin.induction with
    | zero => simp [F, G, pathHeightDifference]
    | succ j ih => linarith [hn 0 j]
  funext i j
  have hi := eq_intSum (f := fun x => F x j - G x j) (a := fun _ => 0)
    (by rw [hzero, sub_self]) (fun x => by linarith [he x j]) i
  have hz : intSum (fun _ => 0) i = 0 := by cases i <;> simp [intSum]
  rw [hz] at hi
  exact sub_eq_zero.mp hi

/-- The oriented arrows on the two boundary paths determine the strip
reversal, including its inverse on the configurations that produce it. -/
theorem strip_reconstruct_of_path_arrows_eq
    {ξ : CylinderSectorConfig (N + 1) (m + 1) k} (hω : ω.IceRule) (hξ : ξ.IceRule)
    (a b : upwardPaths hω) (a' b' : upwardPaths hξ)
    (ha : upwardEdges hω a = upwardEdges hξ a') (hb : upwardEdges hω b = upwardEdges hξ b')
    (hvert : ∀ j i, i ∈ (upwardEdges hω a).vert j ∨ i ∈ (upwardEdges hω b).vert j →
      (i ∈ (ω.1 j).1 ↔ i ∈ (ξ.1 j).1))
    (hhoriz : ∀ j i, i ∈ (upwardEdges hω a).horiz j ∨ i ∈ (upwardEdges hω b).horiz j →
      ω.2 j i = ξ.2 j i)
    (houtV : (stripEdges hω a b).reverseVert ω = (stripEdges hξ a' b').reverseVert ξ)
    (houtH : (stripEdges hω a b).reverseHoriz ω = (stripEdges hξ a' b').reverseHoriz ξ) : ω = ξ := by
  have hD := pathHeightDifference_eq_of_path_arrows_eq hω hξ a b a' b' ha hb hvert hhoriz
  have hs : stripEdges hω a b = stripEdges hξ a' b' := by
    unfold stripEdges
    rw [← hD]
    apply CylinderEdgeSet.ext
    · funext j
      ext i
      rw [mem_sideValueEdges_vert, mem_sideValueEdges_vert]
      by_cases he : i ∈ (upwardEdges hω a).vert j ∨ i ∈ (upwardEdges hω b).vert j
      · simp only [hvert j i he]
      · have hi := pathHeightDifference_east hω a b (i.val : ℤ) j
        simp only [cylinderColumn_natCast, if_neg (not_or.mp he).1, if_neg (not_or.mp he).2, sub_self] at hi
        have hval : pathHeightDifference hω a b (nxt i).val j = pathHeightDifference hω a b i.val j := by
          rw [periodic_height_next _ (pathHeightDifference_periodic hω a b)]
          exact sub_eq_zero.mp hi
        simp only [hval, ite_self]
    · funext j
      ext i
      rw [mem_sideValueEdges_horiz, mem_sideValueEdges_horiz]
      by_cases he : i ∈ (upwardEdges hω a).horiz j ∨ i ∈ (upwardEdges hω b).horiz j
      · simp only [hhoriz j i he]
      · have hi := pathHeightDifference_north hω a b ((nxt i).val : ℤ) j
        have hcol : prv (cylinderColumn (N + 1) (nxt i).val) = i :=
          (congrArg prv (cylinderColumn_natCast (nxt i))).trans ((finRotate (N + 1)).symm_apply_apply i)
        simp only [hcol, if_neg (not_or.mp he).1, if_neg (not_or.mp he).2, sub_self] at hi
        simp only [sub_eq_zero.mp hi, ite_self]
  rw [← hs] at houtV houtH
  exact CylinderEdgeSet.eq_of_reverse_fields_eq _ houtV houtH

/-- The turns along an upward crossing. -/
noncomputable abbrev upwardTurns (hω : ω.IceRule) (a : upwardPaths hω) : List Bool :=
  pathTurns hω (startHalfEdge_isStart ω (.inl a.val))

private theorem strip_reconstruct_of_turns_eq
    {ξ : CylinderSectorConfig (N + 1) (m + 1) k} (hω : ω.IceRule) (hξ : ξ.IceRule)
    (a b : upwardPaths hω) (a' b' : upwardPaths hξ)
    (ha : a.val.val = a'.val.val) (hb : b.val.val = b'.val.val)
    (hturnA : upwardTurns hω a = upwardTurns hξ a') (hturnB : upwardTurns hω b = upwardTurns hξ b')
    (houtV : (stripEdges hω a b).reverseVert ω = (stripEdges hξ a' b').reverseVert ξ)
    (houtH : (stripEdges hω a b).reverseHoriz ω = (stripEdges hξ a' b').reverseHoriz ξ) : ω = ξ := by
  have hpaths (p : upwardPaths hω) (q : upwardPaths hξ) (hp : p.val.val = q.val.val)
      (hturn : upwardTurns hω p = upwardTurns hξ q) :=
    path_arrows_eq_of_steps_eq hω hξ (startHalfEdge_isStart ω (.inl p.val))
      (startHalfEdge_isStart ξ (.inl q.val)) (pathSteps_eq_of_start_eq_and_pathTurns_eq hω hξ _ _
        (congrArg (fun i => (Sum.inr (Sum.inl i) : CylinderHalfEdge (N + 1) (m + 1))) hp) hturn)
  obtain ⟨heA, hvA, hhA⟩ := hpaths a a' ha hturnA
  obtain ⟨heB, hvB, hhB⟩ := hpaths b b' hb hturnB
  exact strip_reconstruct_of_path_arrows_eq hω hξ a b a' b' heA heB
    (fun j i hs => hs.elim (hvA j i) (hvB j i))
    (fun j i hs => hs.elim (hhA j i) (hhB j i)) houtV houtH

/-- A cylinder with two vertical height crossings separated by `L`. -/
def HasSeparatedVerticalLevels (η : CylinderSectorConfig (N + 1) (m + 1) k) (L : ℕ) : Prop :=
  let F (i : Fin (N + 1)) (j : Fin (m + 2)) := η.height i.val j
  ∃ H : ℤ, HasVerticalLevelCrossing F H ∧ HasVerticalLevelCrossing F (H + L)

/-- The finite cylinder comparison at unit weights. The two entry columns,
the lengths, and the combined turn word bound the multiplicity of the
strip reversal in DCKMO Lemma 4.2. -/
theorem card_balanced_cylinders_with_levels_lower {L : ℕ} (hL : 0 < L)
    (hflux : (2 * k : ℤ) - (N + 1 : ℕ) = 2 * L) :
    let B := 2 * (m + 2) * (N + 1) / L
    Nat.card {ω : CylinderSectorConfig (N + 1) (m + 1) k // ω.IceRule} ≤
      Nat.card {η : CylinderSectorConfig (N + 1) (m + 1) ((N + 1) / 2) //
        η.IceRule ∧ HasSeparatedVerticalLevels η L} * ((N + 1) ^ 2 * (B + 1) ^ 2 * 2 ^ B) := by
  classical
  let S := {ω : CylinderSectorConfig (N + 1) (m + 1) k // ω.IceRule}
  let T := {η : CylinderSectorConfig (N + 1) (m + 1) ((N + 1) / 2) //
    η.IceRule ∧ HasSeparatedVerticalLevels η L}
  let B := 2 * (m + 2) * (N + 1) / L
  let C := SquareIce.DCKMOHighHeightCombinatorics.ShortPathCode (N + 1) B
  choose a b hab hlength hcount hcross using fun x : S => exists_balanced_strip_levelCrossings x.property hL hflux
  let y (x : S) := reverseStrip x.property (a x) (b x)
  have hcard (x : S) : ((stripEdges x.property (a x) (b x)).reverseVert x.val 0).card = (N + 1) / 2 := by
    have := hcount x
    omega
  let target (x : S) : T := by
    let η : CylinderSectorConfig (N + 1) (m + 1) ((N + 1) / 2) :=
      (fun j => ⟨((y x).1 j).1, ((y x).1 j).2.trans (hcard x)⟩, (y x).2)
    exact ⟨η, reverseStrip_iceRule x.property (a x) (b x), ⟨_, (hcross x).1, (hcross x).2⟩⟩
  let code (x : S) : C :=
    ((a x).val.val, (b x).val.val, ⟨(upwardTurns x.property (a x), upwardTurns x.property (b x)), by
      apply (Nat.le_div_iff_mul_le hL).2
      rw [mul_comm]
      simpa only [upwardTurns, length_pathTurns, throughLength, throughStart] using hlength x⟩)
  let f (x : S) : T × C := (target x, code x)
  have hf : Function.Injective f := by
    intro x x' h
    have he := congrArg Prod.fst h
    have hc := congrArg Prod.snd h
    apply Subtype.ext
    exact strip_reconstruct_of_turns_eq x.property x'.property (a x) (b x) (a x') (b x')
      (congrArg Prod.fst hc) (congrArg (fun c : C => c.2.1) hc)
      (congrArg (fun c : C => c.2.2.val.1) hc) (congrArg (fun c : C => c.2.2.val.2) hc)
      (funext fun j => congrArg (fun t : T => (t.val.1 j).1) he) (congrArg (fun t : T => t.val.2) he)
  have hd := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod] at hd
  exact hd.trans (Nat.mul_le_mul_left _ (SquareIce.DCKMOHighHeightCombinatorics.card_shortPathCode_le _ _))

/-- Under the uniform balanced cylinder law, the two-level crossing
probability is bounded below by a ratio of partition functions and the
multiplicity of the strip reversal. -/
theorem cylinder_level_probability_lower {L : ℕ} (hL : 0 < L)
    (hflux : (2 * k : ℤ) - (N + 1 : ℕ) = 2 * L) :
    let B : ℕ := 2 * (m + 2) * (N + 1) / L
    let d : ℕ := (N + 1) ^ 2 * (B + 1) ^ 2 * 2 ^ B
    let Z₀ : ℝ := cylinderSectorPartition 1 (N + 1) (m + 1) ((N + 1) / 2)
    cylinderSectorPartition 1 (N + 1) (m + 1) k / ((d : ℝ) * Z₀) ≤
      (Nat.card {η : CylinderSectorConfig (N + 1) (m + 1) ((N + 1) / 2) //
        η.IceRule ∧ HasSeparatedVerticalLevels η L} : ℝ) / Z₀ := by
  let B : ℕ := 2 * (m + 2) * (N + 1) / L
  let d : ℕ := (N + 1) ^ 2 * (B + 1) ^ 2 * 2 ^ B
  let Z₀ : ℝ := cylinderSectorPartition 1 (N + 1) (m + 1) ((N + 1) / 2)
  let T := {η : CylinderSectorConfig (N + 1) (m + 1) ((N + 1) / 2) //
    η.IceRule ∧ HasSeparatedVerticalLevels η L}
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hZ₀ : 0 ≤ Z₀ := by dsimp [Z₀]; rw [cylinderSectorPartition_one]; positivity
  have hcard : cylinderSectorPartition 1 (N + 1) (m + 1) k ≤ (Nat.card T : ℝ) * (d : ℝ) := by
    rw [cylinderSectorPartition_one]
    exact_mod_cast (card_balanced_cylinders_with_levels_lower hL hflux)
  change _ / ((d : ℝ) * Z₀) ≤ (Nat.card T : ℝ) / Z₀
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hd).2 hcard) hZ₀

private theorem log_strip_multiplicity_le (N m L : ℕ) (hL : 0 < L) :
    let B := 2 * (m + 2) * (N + 1) / L
    let n : ℝ := (N + 1 : ℕ)
    let M : ℝ := (m : ℝ) + 2
    Real.log (((N + 1) ^ 2 * (B + 1) ^ 2 * 2 ^ B : ℕ) : ℝ) / (n * M) ≤
      2 * Real.log 2 / L + (2 * (Real.log n + Real.log (3 * n)) / n) / M +
        (2 / n) * (Real.log M / M) := by
  let B := 2 * (m + 2) * (N + 1) / L
  let n : ℝ := (N + 1 : ℕ)
  let M : ℝ := (m : ℝ) + 2
  have hn : 0 < n := by dsimp [n]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hNM : 1 ≤ n * M := by
    apply one_le_mul_of_one_le_of_one_le
    · dsimp [n]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    · dsimp [M]
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hB : (B : ℝ) ≤ 2 * M * n := by
    dsimp [B, n, M]
    exact_mod_cast (Nat.div_le_self (2 * (m + 2) * (N + 1)) L)
  have hBL : (B : ℝ) * L ≤ 2 * M * n := by
    dsimp [B, n, M]
    exact_mod_cast (Nat.div_mul_le_self (2 * (m + 2) * (N + 1)) L)
  have hlogB := Real.log_le_log (by positivity : 0 < (B : ℝ) + 1)
    (show (B : ℝ) + 1 ≤ (3 * n) * M by nlinarith)
  rw [Real.log_mul (by positivity : (3 * n : ℝ) ≠ 0) hM.ne'] at hlogB
  have hLB : (B : ℝ) ≤ 2 * M * n / L := (le_div_iff₀ (by exact_mod_cast hL)).2 hBL
  have hpow := mul_le_mul_of_nonneg_right hLB (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  change Real.log (((N + 1) ^ 2 * (B + 1) ^ 2 * 2 ^ B : ℕ) : ℝ) / (n * M) ≤ _
  have hlog : Real.log (((N + 1) ^ 2 * (B + 1) ^ 2 * 2 ^ B : ℕ) : ℝ) =
      2 * Real.log n + 2 * Real.log ((B : ℝ) + 1) + (B : ℝ) * Real.log 2 := by
    push_cast
    rw [show (N : ℝ) + 1 = n by simp [n]]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Nat.cast_ofNat]
  rw [hlog]
  apply (div_le_iff₀ (mul_pos hn hM)).2
  have hrewrite :
      (2 * Real.log 2 / L + (2 * (Real.log n + Real.log (3 * n)) / n) / M +
        (2 / n) * (Real.log M / M)) * (n * M) =
      (2 * M * n / L) * Real.log 2 + 2 * (Real.log n + Real.log (3 * n)) + 2 * Real.log M := by
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  rw [hrewrite]
  linarith

/-- The fixed-width lower bound on the normalized log probability of the two
vertical level crossings. The loss `2 log 2 / L` vanishes when the imbalance
then tends to infinity with the width. -/
theorem eventually_cylinder_level_log_lower {L : ℕ} (hL : 0 < L)
    (hflux : (2 * k : ℤ) - (N + 1 : ℕ) = 2 * L)
    [Nonempty (RowSector (N + 1) k)] [Nonempty (RowSector (N + 1) ((N + 1) / 2))]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (Real.log (sectorSpectralRadius (N + 1) k 1) -
        Real.log (sectorSpectralRadius (N + 1) ((N + 1) / 2) 1)) / (N + 1 : ℕ) -
        2 * Real.log 2 / L - ε ≤
      Real.log ((Nat.card {η : CylinderSectorConfig (N + 1) (m + 1) ((N + 1) / 2) //
        η.IceRule ∧ HasSeparatedVerticalLevels η L} : ℝ) /
        cylinderSectorPartition 1 (N + 1) (m + 1) ((N + 1) / 2)) / (((N + 1 : ℕ) : ℝ) * ((m : ℝ) + 2)) := by
  let n : ℝ := (N + 1 : ℕ)
  let M (m : ℕ) : ℝ := (m : ℝ) + 2
  let A := (Real.log (sectorSpectralRadius (N + 1) k 1) -
    Real.log (sectorSpectralRadius (N + 1) ((N + 1) / 2) 1)) / n
  let Z (m j : ℕ) := cylinderSectorPartition 1 (N + 1) (m + 1) j
  let Z₀ (m : ℕ) := Z m ((N + 1) / 2)
  have hn : 0 < n := by dsimp [n]; positivity
  have hZ {j : ℕ} [Nonempty (RowSector (N + 1) j)] (m : ℕ) : 0 < Z m j := by
    have h := cylinderSectorPartition_bounds (k := j) (Nat.succ_pos N) 1 (by norm_num) (m + 1)
    have hρ : 0 < sectorSpectralRadius (N + 1) j 1 := lt_of_lt_of_le (by norm_num)
      (sectorPartition_bounds (Nat.succ_pos N) 1 (by norm_num) 0).1
    exact (mul_pos (div_pos (by norm_num) hρ) (pow_pos hρ _)).trans_le h.1
  have hratio : Tendsto (fun m : ℕ => Real.log (Z m k / Z₀ m) / (n * M m)) atTop (𝓝 A) := by
    have h := (tendsto_cylinderSectorPartition_log_ratio (k := k) (j := (N + 1) / 2)
      (Nat.succ_pos N) 1 (by norm_num)).comp (tendsto_add_atTop_nat 1)
    convert h using 1
    ext m
    have hcast : (((m + 1 : ℕ) : ℝ) + 1) = M m := by
      dsimp [M]
      push_cast
      ring
    change Real.log (Z m k / Z₀ m) / (n * M m) =
      Real.log (Z m k / Z₀ m) / (n * (((m + 1 : ℕ) : ℝ) + 1))
    rw [hcast]
  have hM : Tendsto M atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa [M, Function.comp_def] using h
  have hlog : Tendsto (fun m : ℕ => Real.log (M m) / M m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hM
  have hinv : Tendsto (fun m : ℕ => (2 * (Real.log n + Real.log (3 * n)) / n) / M m) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (2 * (Real.log n + Real.log (3 * n)) / n)).comp
      (tendsto_add_atTop_nat 2) |>.congr (fun _ => by simp [M])
  have hc := hinv.add (hlog.const_mul (2 / n))
  have herr : ∀ᶠ m : ℕ in atTop,
      (2 * (Real.log n + Real.log (3 * n)) / n) / M m + (2 / n) * (Real.log (M m) / M m) < ε / 2 := by
    simpa only [mul_zero, add_zero] using hc.eventually_lt_const (show 0 + (2 / n) * 0 < ε / 2 by simp [hε])
  filter_upwards [hratio.eventually_const_lt (show A - ε / 2 < A by linarith), herr] with m hm hc
  let B : ℕ := 2 * (m + 2) * (N + 1) / L
  let d : ℕ := (N + 1) ^ 2 * (B + 1) ^ 2 * 2 ^ B
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hden : 0 < n * M m := mul_pos hn (by dsimp [M]; positivity)
  have hp := cylinder_level_probability_lower (m := m) hL hflux
  change Z m k / ((d : ℝ) * Z₀ m) ≤ _ at hp
  have hlogp := Real.log_le_log (div_pos (hZ m) (mul_pos hd (hZ m))) hp
  rw [Real.log_div (hZ m).ne' (mul_pos hd (hZ m)).ne', Real.log_mul hd.ne' (hZ m).ne'] at hlogp
  have hcomp := div_le_div_of_nonneg_right hlogp hden.le
  have hD := log_strip_multiplicity_le N m L hL
  change Real.log (d : ℝ) / (n * M m) ≤ _ at hD
  rw [Real.log_div (hZ m).ne' (hZ m).ne', sub_div] at hm
  simp only [sub_div, add_div] at hcomp
  change A - 2 * Real.log 2 / L - ε ≤ _
  linarith

end CylinderHalfEdge

end

end SquareIce.Environment.Torus.SixVertexRowTrace
