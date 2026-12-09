import SquareIce.Probability.DKKLMSquareRegion
import SquareIce.TorusLimit.SourceJordanArm
import PicksTheorem.Jordan

set_option warningAsError true

/-!
# The bounded region of the canonical even diagonal circuit

We compute the winding number at an interior point of the square and
identify the enclosed faces in DKKLM, Definition 14.2 and Lemma 16.5,
arXiv:2603.06268v1.
-/

open SquareIce Environment InfiniteVolume

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

private def diagonalWalkPolygon {V : Set Lattice} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : 0 < p.length) : Pick.LatticePolygon :=
  ⟨p.length, hp, fun i => (p.getVert i.val).1⟩

private theorem diagonalWalkPolygon_vert_succ {V : Set Lattice} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : 0 < p.length) (i : ZMod (diagonalWalkPolygon p hp).n) :
    (diagonalWalkPolygon p hp).vert (i + 1) = (p.getVert (i.val + 1)).1 := by
  let : NeZero p.length := ⟨hp.ne'⟩
  change ZMod p.length at i
  change (p.getVert (i + 1).val).1 = (p.getVert (i.val + 1)).1
  have hval : (i + 1).val = (i.val + 1) % p.length := by
    have he : i + 1 = ((i.val + 1 : ℕ) : ZMod p.length) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [he, ZMod.val_natCast]
  have hi : i.val < p.length := ZMod.val_lt i
  rw [hval]
  rcases lt_or_eq_of_le (show i.val + 1 ≤ p.length by omega) with h | h
  · rw [Nat.mod_eq_of_lt h]
  · simp [h]

private theorem diagonalWalkPolygon_boundary {V : Set Lattice} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : 0 < p.length) :
    (diagonalWalkPolygon p hp).boundary =
      (fun z : ℝ × ℝ => z - (1 / 2, 1 / 2)) '' diagonalWalkTrace p := by
  let P := diagonalWalkPolygon p hp
  let : NeZero P.n := ⟨hp.ne'⟩
  have hedge (i : ZMod P.n) :
      P.edgeSeg i = (fun z : ℝ × ℝ => z - (1 / 2, 1 / 2)) ''
        segment ℝ (squareIceFaceCentre (p.getVert i.val).1)
          (squareIceFaceCentre (p.getVert (i.val + 1)).1) := by
    change segment ℝ (Pick.toReal (p.getVert i.val).1) (Pick.toReal (P.vert (i + 1))) = _
    rw [diagonalWalkPolygon_vert_succ, segment_eq_image',
      segment_eq_image' ℝ (squareIceFaceCentre _), Set.image_image]
    congr 1
    funext t
    change Pick.toReal (p.getVert i.val).1 +
        t • (Pick.toReal (p.getVert (i.val + 1)).1 - Pick.toReal (p.getVert i.val).1) =
      squareIceFaceCentre (p.getVert i.val).1 +
        t • (squareIceFaceCentre (p.getVert (i.val + 1)).1 - squareIceFaceCentre (p.getVert i.val).1)
          - (1 / 2, 1 / 2)
    apply Prod.ext <;> simp [Pick.toReal, squareIceFaceCentre, smul_eq_mul] <;> ring
  change P.boundary = _
  rw [Pick.LatticePolygon.boundary, diagonalWalkTrace, Set.image_iUnion]
  ext q
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨i.val, ZMod.val_lt i⟩, hedge i ▸ hi⟩
  · rintro ⟨i, hi⟩
    let j : ZMod P.n := (i.val : ℕ)
    have hj : j.val = i.val :=
      (ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt (show i.val < P.n from i.isLt))
    refine ⟨j, ?_⟩
    rw [hedge, hj]
    exact hi

private theorem squareEvenBoundary_getVert {a : ℤ} {m : ℕ}
    {u : squareEvenBoundary a (m : ℤ)}
    (p : (squareEvenBoundaryDiagonalGraph a (m : ℤ)).Walk u u)
    (hsupport : p.support.map Subtype.val = squareEvenBoundaryWalk a m) :
    p.length = 4 * m + 2 ∧ ∀ i ≤ p.length,
      (p.getVert i).1 = squareEvenBoundaryVertex a (m : ℤ) (i : ℤ) := by
  have hlen := congrArg List.length hsupport
  simp only [List.length_map, p.length_support, squareEvenBoundaryWalk, List.length_range] at hlen
  have hlength : p.length = 4 * m + 2 := by omega
  refine ⟨hlength, fun i hi => ?_⟩
  have h := congrArg (fun l : List Lattice => l[i]?) hsupport
  have hi₁ : i < (p.support.map Subtype.val).length := by simp; omega
  have hi₂ : i < (squareEvenBoundaryWalk a m).length := by simp [squareEvenBoundaryWalk]; omega
  rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at h
  simpa only [Option.some.injEq, List.getElem_map, p.support_getElem_eq_getVert,
    squareEvenBoundaryWalk, List.getElem_range] using h

set_option maxHeartbeats 2000000 in
private theorem squareEvenBoundary_edge_on_side (a m i : ℤ)
    (hodd : m % 2 = 1) (hi : 0 ≤ i) (hi' : i < 4 * m + 2) :
    let u := squareEvenBoundaryVertex a m i
    let v := squareEvenBoundaryVertex a m (i + 1)
    (u.1 ≤ a ∧ v.1 ≤ a) ∨ (a + m ≤ u.1 ∧ a + m ≤ v.1) ∨
      (u.2 ≤ a ∧ v.2 ≤ a) ∨ (a + m ≤ u.2 ∧ a + m ≤ v.2) := by
  dsimp only [squareEvenBoundaryVertex]
  split_ifs <;> dsimp only <;> omega

private theorem squareEvenBoundary_rightCrossing (a m : ℤ) (hm : 0 < m) :
    squareEvenBoundaryVertex a m (m + 1) = (a + m + 1, a) ∧
      squareEvenBoundaryVertex a m (m + 1 + 1) = (a + m, a + 1) := by
  constructor
  · simp [squareEvenBoundaryVertex, show m + 1 < 2 * m + 1 by omega]
  · by_cases h : m = 1
    · subst m
      norm_num [squareEvenBoundaryVertex]
    · have hlt : m + 1 + 1 < 2 * m + 1 := by omega
      simp [squareEvenBoundaryVertex, hlt, show ¬ m + 1 + 1 < m + 1 by omega]

private theorem squareEvenBoundary_leftCrossing (a m : ℤ) (hm : 0 < m) (hodd : m % 2 = 1) :
    squareEvenBoundaryVertex a m (4 * m + 1) = (a - 1, a + 1) ∧
      squareEvenBoundaryVertex a m (4 * m + 1 + 1) = (a, a) := by
  have hlt₁ : ¬ 4 * m + 1 < m + 1 := by omega
  have hlt₂ : ¬ 4 * m + 1 < 2 * m + 1 := by omega
  have hlt₃ : ¬ 4 * m + 1 < 3 * m + 2 := by omega
  have hlt₄ : ¬ 4 * m + 1 + 1 < m + 1 := by omega
  have hlt₅ : ¬ 4 * m + 1 + 1 < 2 * m + 1 := by omega
  have hlt₆ : ¬ 4 * m + 1 + 1 < 3 * m + 2 := by omega
  have he₁ : 4 * m + 1 - (3 * m + 2) = m - 1 := by omega
  have he₂ : 4 * m + 1 + 1 - (3 * m + 2) = m := by omega
  have heven : (m - 1) % 2 = 0 := by omega
  simp [squareEvenBoundaryVertex, hlt₁, hlt₂, hlt₃, hlt₄, hlt₅, hlt₆,
    he₁, he₂, heven, hodd]
  omega

set_option maxHeartbeats 2000000 in
private theorem squareEvenBoundary_other_edges (a m i : ℤ) (hm : 0 < m)
    (hodd : m % 2 = 1) (hi : 0 ≤ i) (hi' : i < 4 * m + 2)
    (hr : i ≠ m + 1) (hl : i ≠ 4 * m + 1) :
    let u := squareEvenBoundaryVertex a m i
    let v := squareEvenBoundaryVertex a m (i + 1)
    (u.2 ≤ a ∧ v.2 ≤ a) ∨ (a + 1 ≤ u.2 ∧ a + 1 ≤ v.2) := by
  dsimp only [squareEvenBoundaryVertex]
  split_ifs <;> dsimp only <;> omega

private theorem squareEvenBoundaryPolygon_winding {a : ℤ} {m : ℕ} (hm : Odd m)
    {u : squareEvenBoundary a (m : ℤ)}
    (p : (squareEvenBoundaryDiagonalGraph a (m : ℤ)).Walk u u)
    (hp : 0 < p.length) (hsupport : p.support.map Subtype.val = squareEvenBoundaryWalk a m) :
    (diagonalWalkPolygon p hp).winding ((a : ℝ) + 1 / 2, (a : ℝ) + 1 / 2) = 1 := by
  let P := diagonalWalkPolygon p hp
  obtain ⟨hlen, hvert⟩ := squareEvenBoundary_getVert p hsupport
  have hmpos : 0 < m := by obtain ⟨k, hk⟩ := hm; omega
  have hmod : (m : ℤ) % 2 = 1 := by obtain ⟨k, hk⟩ := hm; omega
  let j : ZMod P.n := ((m + 1 : ℕ) : ZMod P.n)
  let q : ℝ × ℝ := ((a : ℝ) + 1 / 2, (a : ℝ) + 1 / 2)
  let : NeZero P.n := ⟨hp.ne'⟩
  have hj : j.val = m + 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by change m + 1 < p.length; omega)]
  have hw (i : ZMod P.n) :
      Pick.LatticePolygon.edgeWind (Pick.toReal (P.vert i)) (Pick.toReal (P.vert (i + 1))) q =
        if i = j then 1 else 0 := by
    have hi : i.val < p.length := ZMod.val_lt i
    rw [show P.vert i = (p.getVert i.val).1 by rfl, diagonalWalkPolygon_vert_succ,
      hvert i.val (by omega), hvert (i.val + 1) (by omega), Nat.cast_add, Nat.cast_one]
    have hm' : (0 : ℤ) < m := by exact_mod_cast hmpos
    by_cases hr : i = j
    · have he : (i.val : ℤ) = (m : ℤ) + 1 := by rw [hr, hj, Nat.cast_add, Nat.cast_one]
      obtain ⟨h₁, h₂⟩ := squareEvenBoundary_rightCrossing a (m : ℤ) hm'
      rw [he, h₁, h₂, if_pos hr]
      have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
      simp only [Pick.LatticePolygon.edgeWind, Pick.toReal, q, Pick.cross, Prod.fst_sub,
        Prod.snd_sub, Int.cast_add, Int.cast_one, Int.cast_natCast]
      rw [if_pos]
      exact ⟨by linarith, by linarith, by nlinarith⟩
    rw [if_neg hr]
    have hne : (i.val : ℤ) ≠ (m : ℤ) + 1 := by
      intro he
      apply hr
      apply ZMod.val_injective
      rw [hj]
      exact_mod_cast he
    by_cases hl : (i.val : ℤ) = 4 * (m : ℤ) + 1
    · obtain ⟨h₁, h₂⟩ := squareEvenBoundary_leftCrossing a (m : ℤ) hm' hmod
      rw [hl, h₁, h₂]
      norm_num [Pick.LatticePolygon.edgeWind, Pick.toReal, q, Pick.cross]
    rcases squareEvenBoundary_other_edges a (m : ℤ) (i.val : ℤ) hm' hmod
        (by positivity) (by exact_mod_cast (hlen ▸ hi)) hne hl with
      ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu' : ((squareEvenBoundaryVertex a (m : ℤ) (i.val : ℤ)).2 : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast hu
      have hv' : ((squareEvenBoundaryVertex a (m : ℤ) ((i.val : ℤ) + 1)).2 : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast hv
      simp only [Pick.LatticePolygon.edgeWind, Pick.toReal, q]
      exact if_neg (fun h => (by linarith [h.2.1] : False)) |>.trans
        (if_neg (fun h => (by linarith [h.2.1] : False)))
    · have hu' : (a : ℝ) + 1 ≤ ((squareEvenBoundaryVertex a (m : ℤ) (i.val : ℤ)).2 : ℝ) := by
        exact_mod_cast hu
      have hv' : (a : ℝ) + 1 ≤ ((squareEvenBoundaryVertex a (m : ℤ) ((i.val : ℤ) + 1)).2 : ℝ) := by
        exact_mod_cast hv
      simp only [Pick.LatticePolygon.edgeWind, Pick.toReal, q]
      exact if_neg (fun h => (by linarith [h.1] : False)) |>.trans
        (if_neg (fun h => (by linarith [h.1] : False)))
  change P.winding q = 1
  unfold Pick.LatticePolygon.winding
  simp only [hw]
  simp

private theorem squareEvenBoundaryPolygon_openSquare_subset_compl {a : ℤ} {m : ℕ}
    (hm : Odd m) {u : squareEvenBoundary a (m : ℤ)}
    (p : (squareEvenBoundaryDiagonalGraph a (m : ℤ)).Walk u u)
    (hp : 0 < p.length) (hsupport : p.support.map Subtype.val = squareEvenBoundaryWalk a m) :
    Set.Ioo (a : ℝ) (a + (m : ℝ)) ×ˢ Set.Ioo (a : ℝ) (a + (m : ℝ)) ⊆
      (diagonalWalkPolygon p hp).boundaryᶜ := by
  obtain ⟨hlen, hvert⟩ := squareEvenBoundary_getVert p hsupport
  have hmod : (m : ℤ) % 2 = 1 := by obtain ⟨k, hk⟩ := hm; omega
  intro q hq hqb
  rw [Pick.LatticePolygon.boundary] at hqb
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hqb
  have hi' : i.val < p.length := ZMod.val_lt i
  change q ∈ segment ℝ (Pick.toReal (p.getVert i.val).1)
    (Pick.toReal ((diagonalWalkPolygon p hp).vert (i + 1))) at hi
  rw [diagonalWalkPolygon_vert_succ, hvert _ (by omega), hvert _ (by omega),
    Nat.cast_add, Nat.cast_one] at hi
  have hside := squareEvenBoundary_edge_on_side a (m : ℤ) (i.val : ℤ) hmod
    (by positivity) (by exact_mod_cast (hlen ▸ hi'))
  dsimp only at hside
  let x := LinearMap.fst ℝ ℝ ℝ
  let y := LinearMap.snd ℝ ℝ ℝ
  rcases hside with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hc := (convex_Iic (𝕜 := ℝ) (a : ℝ)).linear_preimage x
    apply (not_le_of_gt hq.1.1)
    exact hc.segment_subset
      (by change (Int.cast _ : ℝ) ≤ _; exact_mod_cast h₁)
      (by change (Int.cast _ : ℝ) ≤ _; exact_mod_cast h₂) hi
  · have hc := (convex_Ici (𝕜 := ℝ) ((a : ℝ) + (m : ℝ))).linear_preimage x
    apply (not_le_of_gt hq.1.2)
    exact hc.segment_subset
      (by change _ ≤ (Int.cast _ : ℝ); exact_mod_cast h₁)
      (by change _ ≤ (Int.cast _ : ℝ); exact_mod_cast h₂) hi
  · have hc := (convex_Iic (𝕜 := ℝ) (a : ℝ)).linear_preimage y
    apply (not_le_of_gt hq.2.1)
    exact hc.segment_subset
      (by change (Int.cast _ : ℝ) ≤ _; exact_mod_cast h₁)
      (by change (Int.cast _ : ℝ) ≤ _; exact_mod_cast h₂) hi
  · have hc := (convex_Ici (𝕜 := ℝ) ((a : ℝ) + (m : ℝ))).linear_preimage y
    apply (not_le_of_gt hq.2.2)
    exact hc.segment_subset
      (by change _ ≤ (Int.cast _ : ℝ); exact_mod_cast h₁)
      (by change _ ≤ (Int.cast _ : ℝ); exact_mod_cast h₂) hi

private theorem mem_boundedComplement_of_translated_winding (P : Pick.LatticePolygon)
    {trace : Set (ℝ × ℝ)} (c : ℝ × ℝ)
    (htrace : P.boundary = (fun z => z - c) '' trace) {z : ℝ × ℝ}
    (hz : z - c ∈ P.boundaryᶜ) (hw : P.winding (z - c) ≠ 0) :
    z ∈ boundedComplement trace := by
  have hz' : z ∈ traceᶜ := fun h => hz (htrace ▸ Set.mem_image_of_mem _ h)
  refine ⟨hz', (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ?_⟩
  obtain ⟨R, hR⟩ := Pick.winding_zero_on_cobounded P
  refine ⟨R + ‖c‖, fun w hwc => ?_⟩
  let C := connectedComponentIn traceᶜ z
  have hcont : Continuous (fun y : ℝ × ℝ => y - c) := continuous_id.sub continuous_const
  have hcomp : (fun y => y - c) '' C ⊆ P.boundaryᶜ := by
    rintro _ ⟨y, hy, rfl⟩ hytrace
    rw [htrace] at hytrace
    obtain ⟨x, hx, he⟩ := hytrace
    have heq : x = y := sub_left_injective he
    exact connectedComponentIn_subset _ _ hy (heq ▸ hx)
  have hcpre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hpre := hcpre.image (fun y => y - c) hcont.continuousOn
  have heq := Pick.winding_const_of_isPreconnected P hcomp hpre
    (Set.mem_image_of_mem _ (mem_connectedComponentIn hz')) (Set.mem_image_of_mem _ hwc)
  have hnorm : ‖w - c‖ ≤ R :=
    le_of_not_gt (fun h => hw (heq.trans (hR _ h)))
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖w‖ = ‖(w - c) + c‖ := by rw [sub_add_cancel]
    _ ≤ ‖w - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ R + ‖c‖ := add_le_add hnorm le_rfl

private theorem squareEvenBoundary_innerSquare_component {a : ℤ} {m : ℕ} (hm : Odd m)
    {u : squareEvenBoundary a (m : ℤ)}
    (p : (squareEvenBoundaryDiagonalGraph a (m : ℤ)).Walk u u)
    (hsupport : p.support.map Subtype.val = squareEvenBoundaryWalk a m) :
    let r : ℝ × ℝ := ((a : ℝ) + 1, (a : ℝ) + 1)
    r ∈ boundedComplement (diagonalWalkTrace p) ∧
      ∀ z ∈ squareFaces a (m : ℤ),
        squareIceFaceCentre z ∈ closure (connectedComponentIn (diagonalWalkTrace p)ᶜ r) := by
  have hp : 0 < p.length := by have h := (squareEvenBoundary_getVert p hsupport).1; omega
  let P := diagonalWalkPolygon p hp
  let c : ℝ × ℝ := (1 / 2, 1 / 2)
  let q : ℝ × ℝ := ((a : ℝ) + 1 / 2, (a : ℝ) + 1 / 2)
  let r : ℝ × ℝ := ((a : ℝ) + 1, (a : ℝ) + 1)
  let U := Set.Ioo (a : ℝ) (a + (m : ℝ)) ×ˢ Set.Ioo (a : ℝ) (a + (m : ℝ))
  let I := Set.Ioo ((a : ℝ) + 1 / 2) (a + (m : ℝ) + 1 / 2)
  have hU : U ⊆ P.boundaryᶜ := squareEvenBoundaryPolygon_openSquare_subset_compl hm p hp hsupport
  have hmpos : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show 1 ≤ m by obtain ⟨k, hk⟩ := hm; omega)
  have hrI : r ∈ I ×ˢ I := by
    have h : (a : ℝ) + 1 / 2 < a + 1 ∧ (a : ℝ) + 1 < a + (m : ℝ) + 1 / 2 :=
      ⟨by linarith, by linarith⟩
    exact ⟨h, h⟩
  have hrshift : r - c = q := by
    apply Prod.ext <;> simp [r, c, q] <;> ring
  have hshift (w : ℝ × ℝ) (hwI : w ∈ I ×ˢ I) : w - c ∈ U := by
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := hwI
    change (a : ℝ) + 1 / 2 < w.1 at h₁
    change w.1 < (a : ℝ) + m + 1 / 2 at h₂
    change (a : ℝ) + 1 / 2 < w.2 at h₃
    change w.2 < (a : ℝ) + m + 1 / 2 at h₄
    change ((a : ℝ) < w.1 - 1 / 2 ∧ w.1 - 1 / 2 < a + m) ∧
      ((a : ℝ) < w.2 - 1 / 2 ∧ w.2 - 1 / 2 < a + m)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hboundary : P.boundary = (fun z => z - c) '' diagonalWalkTrace p :=
    diagonalWalkPolygon_boundary p hp
  have hr : r ∈ boundedComplement (diagonalWalkTrace p) := by
    refine mem_boundedComplement_of_translated_winding P c hboundary (hU (hshift r hrI)) ?_
    rw [hrshift, squareEvenBoundaryPolygon_winding hm p hp hsupport]
    norm_num
  refine ⟨hr, fun z hz => ?_⟩
  have hI : I ×ˢ I ⊆ (diagonalWalkTrace p)ᶜ := by
    intro w hwI hw
    exact hU (hshift w hwI) (hboundary ▸ Set.mem_image_of_mem _ hw)
  have hpre : IsPreconnected (I ×ˢ I) := isPreconnected_Ioo.prod isPreconnected_Ioo
  apply closure_mono (hpre.subset_connectedComponentIn hrI hI)
  have hi : (a : ℝ) + 1 / 2 ≠ a + (m : ℝ) + 1 / 2 := by linarith
  rw [closure_prod_eq, show closure I = _ from closure_Ioo hi]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
  have h₁' : (a : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast h₁
  have h₂' : (z.1 : ℝ) ≤ (a : ℝ) + (m : ℝ) := by exact_mod_cast h₂
  have h₃' : (a : ℝ) ≤ (z.2 : ℝ) := by exact_mod_cast h₃
  have h₄' : (z.2 : ℝ) ≤ (a : ℝ) + (m : ℝ) := by exact_mod_cast h₄
  exact ⟨⟨add_le_add h₁' le_rfl, add_le_add h₂' le_rfl⟩,
    ⟨add_le_add h₃' le_rfl, add_le_add h₄' le_rfl⟩⟩

private theorem integer_on_unit_interval {u v r : ℤ} (h : |v - u| = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (he : (r : ℝ) = (u : ℝ) + t * ((v : ℝ) - u)) :
    t = 0 ∨ t = 1 := by
  by_contra! hne
  have h₀ := lt_of_le_of_ne ht.1 (Ne.symm hne.1)
  have h₁ := lt_of_le_of_ne ht.2 hne.2
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h with hp | hn
  · have hd : (v : ℝ) - u = 1 := by exact_mod_cast hp
    rw [hd] at he
    have hlo : u < r := by exact_mod_cast (show (u : ℝ) < r by linarith)
    have hhi : r < u + 1 := by exact_mod_cast (show (r : ℝ) < (u : ℝ) + 1 by linarith)
    omega
  · have hd : (v : ℝ) - u = -1 := by exact_mod_cast hn
    rw [hd] at he
    have hlo : u - 1 < r := by exact_mod_cast (show (u : ℝ) - 1 < r by linarith)
    have hhi : r < u := by exact_mod_cast (show (r : ℝ) < u by linarith)
    omega

private theorem exists_faceCentre_of_mem_diagonalWalkTrace_of_projection {V : Set Lattice}
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (axis : Lattice → ℤ)
    (hf : ∀ v : Lattice, f (squareIceFaceCentre v) = (axis v : ℝ) + 1 / 2)
    (hDiag : ∀ u v : V, G.Adj u v → |axis v.1 - axis u.1| = 1)
    {z : ℝ × ℝ} (hz : z ∈ diagonalWalkTrace p) (r : ℤ)
    (he : f z = (r : ℝ) + 1 / 2) :
    ∃ w : Lattice, z = squareIceFaceCentre w := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  rw [segment_eq_image'] at hi
  obtain ⟨t, ht, rfl⟩ := hi
  simp only [map_add, map_smul, map_sub, hf, smul_eq_mul, add_sub_add_right_eq_sub] at he
  have ht' := integer_on_unit_interval (hDiag _ _ (p.adj_getVert_succ i.isLt)) ht
    (by linarith : (r : ℝ) = (axis (p.getVert i).1 : ℝ) +
      t * ((axis (p.getVert (i + 1)).1 : ℝ) - axis (p.getVert i).1))
  rcases ht' with rfl | rfl
  · exact ⟨(p.getVert i).1, by simp⟩
  · exact ⟨(p.getVert (i + 1)).1, by simp⟩

private theorem faceCentre_mem_closure_of_ordinaryStep_of_projection {V : Set Lattice}
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (f g : (ℝ × ℝ) →ₗ[ℝ] ℝ) (axis other : Lattice → ℤ)
    (hf : ∀ v : Lattice, f (squareIceFaceCentre v) = (axis v : ℝ) + 1 / 2)
    (hg : ∀ v : Lattice, g (squareIceFaceCentre v) = (other v : ℝ) + 1 / 2)
    (hDiag : ∀ u v : V, G.Adj u v → |axis v.1 - axis u.1| = 1)
    {w z : Lattice} (haxis : axis w = axis z) (hother : |other w - other z| = 1)
    {r : ℝ × ℝ} (hw : squareIceFaceCentre w ∈ connectedComponentIn (diagonalWalkTrace p)ᶜ r) :
    squareIceFaceCentre z ∈ closure (connectedComponentIn (diagonalWalkTrace p)ᶜ r) := by
  let R : ℝ → ℝ × ℝ := fun t => squareIceFaceCentre z +
    t • (squareIceFaceCentre w - squareIceFaceCentre z)
  have hcont : Continuous R := continuous_const.add (continuous_id.smul continuous_const)
  have hsubset : R '' Set.Ioc 0 1 ⊆ (diagonalWalkTrace p)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ htrace
    have he : f (R t) = (axis z : ℝ) + 1 / 2 := by
      simp [R, hf, haxis]
    obtain ⟨b, hb⟩ := exists_faceCentre_of_mem_diagonalWalkTrace_of_projection
      p f axis hf hDiag htrace (axis z) he
    have hb' := congrArg g hb
    simp only [R, map_add, map_smul, map_sub, hg, smul_eq_mul, add_sub_add_right_eq_sub] at hb'
    have ht' := integer_on_unit_interval hother ⟨ht.1.le, ht.2⟩
      (by linarith : (other b : ℝ) = (other z : ℝ) + t * ((other w : ℝ) - other z))
    have h1 := ht'.resolve_left ht.1.ne'
    exact connectedComponentIn_subset _ _ hw (by simpa [R, h1] using htrace)
  have hpre : IsPreconnected (R '' Set.Ioc 0 1) :=
    isPreconnected_Ioc.image R hcont.continuousOn
  have hpoint : squareIceFaceCentre w ∈ R '' Set.Ioc 0 1 :=
    ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [R]⟩
  have hcomponent := hpre.subset_connectedComponentIn hpoint hsubset
  have hb : R '' Set.Ioc 0 1 ⊆ connectedComponentIn (diagonalWalkTrace p)ᶜ r := by
    rw [connectedComponentIn_eq hw]
    exact hcomponent
  have h0 : (0 : ℝ) ∈ closure (Set.Ioc 0 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hlim := image_closure_subset_closure_image hcont (Set.mem_image_of_mem R h0)
  exact closure_mono hb (by simpa [R] using hlim)

private theorem squareOuterEvenFaces_exists_inward_odd (a m : ℤ) (hm : 0 ≤ m)
    {z : Lattice} (hz : z ∈ squareOuterEvenFaces a m) :
    ∃ w ∈ squareFaces a m, ¬ RaySpinka.EvenVertex w ∧
      ((w.1 = z.1 ∧ |w.2 - z.2| = 1) ∨ (w.2 = z.2 ∧ |w.1 - z.1| = 1)) := by
  obtain ⟨hev, ⟨hl | hr, hy⟩ | ⟨hb | ht, hx⟩⟩ := hz
  all_goals simp only [RaySpinka.EvenVertex, Int.even_iff] at hev
  · refine ⟨(a, z.2), ⟨le_rfl, by omega, hy⟩, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · simp only [RaySpinka.EvenVertex, Int.even_iff]
      omega
    · rw [hl]
      simp
  · refine ⟨(a + m, z.2), ⟨by omega, le_rfl, hy⟩, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · simp only [RaySpinka.EvenVertex, Int.even_iff]
      omega
    · rw [hr]
      simp
  · refine ⟨(z.1, a), ⟨hx.1, hx.2, le_rfl, by omega⟩, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · simp only [RaySpinka.EvenVertex, Int.even_iff]
      omega
    · rw [hb]
      simp
  · refine ⟨(z.1, a + m), ⟨hx.1, hx.2, by omega, le_rfl⟩, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · simp only [RaySpinka.EvenVertex, Int.even_iff]
      omega
    · rw [ht]
      simp

private lemma squareEvenBoundary_subset_outerSquare (a : ℤ) (m : ℕ) :
    squareEvenBoundary a (m : ℤ) ⊆ squareFaces (a - 1) ((m : ℤ) + 2) := by
  intro w hw
  change a - 1 ≤ w.1 ∧ w.1 ≤ a - 1 + ((m : ℤ) + 2) ∧
    a - 1 ≤ w.2 ∧ w.2 ≤ a - 1 + ((m : ℤ) + 2)
  rcases hw with h | h
  · rcases h.2 with ⟨hl | hr, hy⟩ | ⟨hb | ht, hx⟩
    all_goals obtain ⟨h₁, h₂⟩ := ‹_ ∧ _›; omega
  · have hi := h.1.1
    change a ≤ w.1 ∧ w.1 ≤ a + (m : ℤ) ∧ a ≤ w.2 ∧ w.2 ≤ a + (m : ℤ) at hi
    omega

/-- The closed bounded region of the canonical diagonal cycle contains
exactly the proposed square faces, including the outer even faces. -/
theorem faceCentre_mem_closed_boundedRegion_iff {a : ℤ} {m : ℕ} (hm : Odd m)
    {u : squareEvenBoundary a (m : ℤ)}
    (p : (squareEvenBoundaryDiagonalGraph a (m : ℤ)).Walk u u) (hp : p.IsCycle)
    (hsupport : p.support.map Subtype.val = squareEvenBoundaryWalk a m) :
    let r : ℝ × ℝ := ((a : ℝ) + 1, (a : ℝ) + 1)
    let C := connectedComponentIn (diagonalWalkTrace p)ᶜ r
    r ∈ boundedComplement (diagonalWalkTrace p) ∧
      ∀ z : Lattice, squareIceFaceCentre z ∈ closure C ↔ z ∈ squareEvenDomainFaces a (m : ℤ) := by
  let r : ℝ × ℝ := ((a : ℝ) + 1, (a : ℝ) + 1)
  let C := connectedComponentIn (diagonalWalkTrace p)ᶜ r
  obtain ⟨hr, hInner⟩ := squareEvenBoundary_innerSquare_component hm p hsupport
  have hC : C ⊆ boundedComplement (diagonalWalkTrace p) := by
    intro w hw
    exact ⟨connectedComponentIn_subset _ _ hw, (connectedComponentIn_eq hw) ▸ hr.2⟩
  refine ⟨hr, fun z => ?_⟩
  have hDiag (v w : squareEvenBoundary a (m : ℤ))
      (hw : (squareEvenBoundaryDiagonalGraph a (m : ℤ)).Adj v w) :
      |w.1.1 - v.1.1| = 1 ∧ |w.1.2 - v.1.2| = 1 := hw
  have hV := squareEvenBoundary_subset_outerSquare a m
  have hEven : ∀ w ∈ squareEvenBoundary a (m : ℤ), RaySpinka.EvenVertex w := by
    rintro w (h | h)
    · exact h.1
    · exact h.2
  constructor
  · intro hz
    exact mem_squareEvenDomainFaces_of_faceCentre_mem_closure a (m : ℤ) (by positivity)
      hV hEven _ hDiag hp (closure_mono hC hz)
  · rintro (hz | hz)
    · exact hInner z hz
    obtain ⟨w, hw, hwodd, hstep⟩ := squareOuterEvenFaces_exists_inward_odd a (m : ℤ) (by positivity) hz
    have hwc := hInner w hw
    have hp' : 0 < p.length := by have h := hp.three_le_length; omega
    have hnot : squareIceFaceCentre w ∉ diagonalWalkTrace p := by
      intro h
      obtain ⟨b, _, hb⟩ := (faceCentre_mem_diagonalWalkTrace_iff p hp' (fun _ _ h => h.1) w).mp h
      exact hwodd (hb ▸ hEven b.1 b.2)
    have hwb := mem_connectedComponentIn_compl_of_mem_closure
      (isClosed_diagonalWalkTrace p) hwc hnot
    rcases hstep with ⟨he, hd⟩ | ⟨he, hd⟩
    · exact faceCentre_mem_closure_of_ordinaryStep_of_projection p
        (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) Prod.fst Prod.snd
        (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h.1) he hd hwb
    · exact faceCentre_mem_closure_of_ordinaryStep_of_projection p
        (LinearMap.snd ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) Prod.snd Prod.fst
        (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h.2) he hd hwb

/-- At the radii in DKKLM Lemma 16.5, the proposed face set is attained by
the canonical even diagonal cycle. Every competing even diagonal cycle in
the same square is covered by `dkklmSquare_mem_domain_of_faceCentre_mem_region`. -/
theorem exists_dkklmSquare_cycle_enclosing_domain (n : ℕ) :
    let a : ℤ := -(2 * (n : ℤ) + 1)
    let m : ℕ := 4 * n + 1
    ∃ (u : squareEvenBoundary a (m : ℤ)) (p : (squareEvenBoundaryDiagonalGraph a (m : ℤ)).Walk u u),
      p.IsCycle ∧
      (∀ w ∈ squareEvenBoundary a (m : ℤ), |(squareIceFaceCentre w).1| ≤ 2 * (n : ℝ) + 2 ∧
        |(squareIceFaceCentre w).2| ≤ 2 * (n : ℝ) + 2) ∧
      let r : ℝ × ℝ := ((a : ℝ) + 1, (a : ℝ) + 1)
      let C := connectedComponentIn (diagonalWalkTrace p)ᶜ r
      r ∈ boundedComplement (diagonalWalkTrace p) ∧
        ∀ z : Lattice, squareIceFaceCentre z ∈ closure C ↔ z ∈ squareEvenDomainFaces a (m : ℤ) := by
  let a : ℤ := -(2 * (n : ℤ) + 1)
  let m : ℕ := 4 * n + 1
  have hm : Odd m := ⟨2 * n, by dsimp [m]; omega⟩
  have hmcast : (m : ℤ) = 4 * (n : ℤ) + 1 := by simp [m]
  obtain ⟨u, p, hp, hsupport⟩ := exists_squareEvenBoundaryDiagonalCycle a m hm
  refine ⟨u, p, hp, fun w hw => ?_, faceCentre_mem_closed_boundedRegion_iff hm p hp hsupport⟩
  have hw' := squareEvenBoundary_subset_squareEvenDomainFaces a (m : ℤ) hw
  rw [hmcast] at hw'
  exact dkklmSquare_faceCentres_in_ball n w hw'


private lemma bridge_polygon_eq {a : ℤ} {m : ℕ} {h : Lattice → ℤ} {κ : ℤ}
    (C : SignedAgreementCircuit h κ (squareEvenBoundaryWalk a m))
    {u : squareEvenBoundary a (m : ℤ)}
    (p : (squareEvenBoundaryDiagonalGraph a (m : ℤ)).Walk u u)
    (_hp : p.IsCycle) (hp0 : 0 < p.length)
    (hsupport : p.support.map Subtype.val = squareEvenBoundaryWalk a m) :
    agreementCircuitPolygon C = diagonalWalkPolygon p hp0 := by
  let _ : NeZero p.length := ⟨hp0.ne'⟩
  obtain ⟨hlen, hvert⟩ := squareEvenBoundary_getVert p hsupport
  have hlength : p.length = (squareEvenBoundaryWalk a m).dropLast.length := by
    simp only [List.length_dropLast, squareEvenBoundaryWalk, List.length_map,
      List.length_range]
    omega
  unfold agreementCircuitPolygon closedListPolygon diagonalWalkPolygon
  congr
  · exact hlength.symm
  · exact proof_irrel_heq _ _
  · apply Function.hfunext (congrArg ZMod hlength.symm)
    intro i j hij
    apply heq_of_eq
    have hval : i.val = j.val := by
      let hsig : (⟨(squareEvenBoundaryWalk a m).dropLast.length, i⟩ : Σ k, ZMod k) =
          ⟨p.length, j⟩ := Sigma.ext hlength.symm hij
      exact congrArg (fun q : Σ k, ZMod k => q.2.val) hsig
    rw [hvert j.val (Nat.le_of_lt j.val_lt)]
    simp only [List.get_eq_getElem, List.getElem_dropLast, squareEvenBoundaryWalk,
      List.getElem_map, List.getElem_range]
    exact congrArg (fun n : ℕ => squareEvenBoundaryVertex a (m : ℤ) (n : ℤ)) hval

/-- A signed circuit on the canonical square boundary has the literal Jordan
interior required by the intermediate-level interface at every integer seed
strictly inside the original open square.  This is the same polygon as the
established face-centre enclosure; no different enclosure notion is used. -/
theorem squareEvenBoundary_signedCircuit_surrounds_of_mem_openSquare
    {a : ℤ} {m : ℕ} (hm : Odd m) {h : Lattice → ℤ} {κ : ℤ}
    (C : SignedAgreementCircuit h κ (squareEvenBoundaryWalk a m))
    {u : squareEvenBoundary a (m : ℤ)}
    (p : (squareEvenBoundaryDiagonalGraph a (m : ℤ)).Walk u u)
    (hp : p.IsCycle) (hsupport : p.support.map Subtype.val = squareEvenBoundaryWalk a m)
    {seed : Lattice}
    (hseed : Pick.toReal seed ∈
      Set.Ioo (a : ℝ) (a + (m : ℝ)) ×ˢ Set.Ioo (a : ℝ) (a + (m : ℝ))) :
    Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  have hp0 : 0 < p.length := by have h := hp.three_le_length; omega
  have heq : agreementCircuitPolygon C = diagonalWalkPolygon p hp0 :=
    bridge_polygon_eq C p hp hp0 hsupport
  have hmposNat : 0 < m := by obtain ⟨k, hk⟩ := hm; omega
  have hmone : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmposNat
  let q : ℝ × ℝ := ((a : ℝ) + 1 / 2, (a : ℝ) + 1 / 2)
  have hq : q ∈ Set.Ioo (a : ℝ) (a + (m : ℝ)) ×ˢ
      Set.Ioo (a : ℝ) (a + (m : ℝ)) := by
    simp only [q, Set.mem_prod, Set.mem_Ioo]
    constructor <;> constructor <;> linarith
  have hw : (diagonalWalkPolygon p hp0).winding q = 1 :=
    squareEvenBoundaryPolygon_winding hm p hp0 hsupport
  have hsub := squareEvenBoundaryPolygon_openSquare_subset_compl hm p hp0 hsupport
  have hpre : IsPreconnected
      (Set.Ioo (a : ℝ) (a + (m : ℝ)) ×ˢ Set.Ioo (a : ℝ) (a + (m : ℝ))) :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have hconst := Pick.winding_const_of_isPreconnected
    (diagonalWalkPolygon p hp0) hsub hpre hq hseed
  apply (mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
    (agreementCircuitPolygon_isSimple C) (Pick.toReal seed)).mpr
  rw [heq]
  refine ⟨hsub hseed, ?_⟩
  rw [← hconst, hw]
  norm_num

/-- A lattice face belongs to the open Jordan interior of the canonical
even boundary precisely when it belongs to the finite square domain and
is not on its even boundary. -/
theorem squareEvenBoundary_signedCircuit_interior_iff {a : ℤ} {m : ℕ}
    (hm : Odd m) {h : Lattice → ℤ} {κ : ℤ}
    (C : SignedAgreementCircuit h κ (squareEvenBoundaryWalk a m))
    {z : Lattice} :
    Pick.toReal z ∈ boundedComplementInterior (agreementCircuitPolygon C) ↔
      z ∈ squareEvenDomainFaces a (m : ℤ) \ squareEvenBoundary a (m : ℤ) := by
  obtain ⟨u, p, hp, hsupport⟩ := exists_squareEvenBoundaryDiagonalCycle a m hm
  have hp0 : 0 < p.length := by have ht := hp.three_le_length; omega
  rw [bridge_polygon_eq C p hp hp0 hsupport]
  let P := diagonalWalkPolygon p hp0
  let tr : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.subRight (1 / 2, 1 / 2)
  let T := diagonalWalkTrace p
  have hP : P.boundary = tr '' T := diagonalWalkPolygon_boundary p hp0
  have hCompl : tr '' Tᶜ = P.boundaryᶜ := by
    rw [hP]
    exact tr.toEquiv.image_compl T
  have hIso : Isometry tr := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (x - (1 / 2, 1 / 2)) (y - (1 / 2, 1 / 2)) = dist x y
    exact dist_sub_right _ _ _
  have hShift : tr (squareIceFaceCentre z) = Pick.toReal z := by
    change squareIceFaceCentre z - (1 / 2, 1 / 2) = Pick.toReal z
    ext <;> simp [squareIceFaceCentre, Pick.toReal]
  have hSupport : squareIceFaceCentre z ∈ T ↔ z ∈ squareEvenBoundary a (m : ℤ) := by
    rw [faceCentre_mem_diagonalWalkTrace_iff p hp0 (fun _ _ h => h.1)]
    constructor
    · rintro ⟨v, _, rfl⟩
      exact v.2
    · intro hz
      have hb : z ∈ p.support.map Subtype.val := by
        rw [hsupport]
        exact (mem_squareEvenBoundaryWalk_iff a m hm z).mpr hz
      obtain ⟨v, hv, hvz⟩ := List.mem_map.mp hb
      exact ⟨v, hv, hvz⟩
  have hOff : squareIceFaceCentre z ∉ T ↔ Pick.toReal z ∉ P.boundary := by
    rw [← hShift, hP]
    constructor
    · rintro hn ⟨v, hv, he⟩
      exact hn (tr.injective he ▸ hv)
    · exact fun hn hv => hn ⟨_, hv, rfl⟩
  have hBound (hz : squareIceFaceCentre z ∉ T) :
      squareIceFaceCentre z ∈ boundedComplement T ↔
        Pick.toReal z ∈ boundedComplementInterior P := by
    have heq : tr '' connectedComponentIn Tᶜ (squareIceFaceCentre z) =
        connectedComponentIn P.boundaryᶜ (Pick.toReal z) := by
      rw [tr.image_connectedComponentIn hz, hCompl, hShift]
    constructor
    · intro h
      exact ⟨hOff.mp hz, heq ▸ hIso.lipschitz.isBounded_image h.2⟩
    · intro h
      have hi : Isometry tr.symm := by
        apply Isometry.of_dist_eq
        intro x y
        rw [← hIso.dist_eq (tr.symm x) (tr.symm y), tr.apply_symm_apply, tr.apply_symm_apply]
      have ht := hi.lipschitz.isBounded_image h.2
      have hcomp : (fun w : ℝ × ℝ => tr.symm (tr w)) = id :=
        funext tr.symm_apply_apply
      rw [← heq, Set.image_image, hcomp, Set.image_id] at ht
      exact ⟨hz, ht⟩
  constructor
  · intro hz
    have ho := hOff.mpr hz.1
    have hb := (hBound ho).mpr hz
    have hV := squareEvenBoundary_subset_outerSquare a m
    refine ⟨?_, fun h => ho (hSupport.mpr h)⟩
    apply mem_squareEvenDomainFaces_of_faceCentre_mem_closure a (m : ℤ) (by positivity)
      (V := squareEvenBoundary a (m : ℤ))
      hV
      (fun _ hv => hv.elim (fun h => h.1) (fun h => h.2))
      (squareEvenBoundaryDiagonalGraph a (m : ℤ)) (fun _ _ h => h) hp
    exact subset_closure hb
  · intro hz
    have hOffTrace : squareIceFaceCentre z ∉ T := fun h => hz.2 (hSupport.mp h)
    obtain ⟨hRoot, hEq⟩ := faceCentre_mem_closed_boundedRegion_iff hm p hp hsupport
    have hComp := mem_connectedComponentIn_compl_of_mem_closure
      (isClosed_diagonalWalkTrace p) ((hEq z).mpr hz.1) hOffTrace
    exact (hBound hOffTrace).mp ⟨hOffTrace, (connectedComponentIn_eq hComp) ▸ hRoot.2⟩

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
