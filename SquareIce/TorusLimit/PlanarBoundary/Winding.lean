import SquareIce.TorusLimit.SourceJordanArm

/-!
# Winding across an agreement-circuit interface

Elementary polygon-jump and transverse-segment lemmas used by the exterior
reachability argument. No probabilistic or graph-connectivity hypotheses occur
here.
-/

set_option warningAsError true

open Set Filter Topology
namespace SquareIce.TorusLimit

open InfiniteVolume

/-- A walk edge is an agreement diagonal of its signed circuit. -/
lemma circuitDiagonal_of_mem_signedCircuit_edges
    {G : SimpleGraph Lattice} {r : Lattice} {h : Lattice → ℤ} {κ : ℤ}
    (p : G.Walk r r) (C : SignedAgreementCircuit h κ p.support)
    {u z : Lattice} (he : s(u, z) ∈ p.edges) :
    CircuitDiagonal h p.support u z := by
  change s(u, z) ∈ List.map SimpleGraph.Dart.edge p.darts at he
  obtain ⟨d, hd, hed⟩ := List.mem_map.mp he
  obtain ⟨pre, post, heq⟩ := p.mem_darts_iff_fst_snd_infix_support.mp hd
  rw [List.append_assoc] at heq
  have hp : ConsecutivePair p.support d.fst d.snd :=
    ⟨pre, post, by simpa only [List.cons_append, List.nil_append] using heq.symm⟩
  have ha : AgreementDiagonal h d.fst d.snd := by
    obtain ⟨pre', post', heq'⟩ := hp
    rw [heq'] at C
    exact (List.isChain_cons_cons.mp C.path.2.right_of_append).1
  rw [SimpleGraph.dart_edge_eq_mk'_iff'] at hed
  rcases hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, Or.inl hp⟩
  · exact ⟨agreementDiagonal_symm ha, Or.inr hp⟩

/-- Consecutive vertices in the support of a walk determine one of its edges. -/
lemma mem_walkEdges_support_getElem
    {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (k : ℕ) (hk : k + 1 < p.support.length) :
    s(p.support[k], p.support[k + 1]) ∈ p.edges := by
  have hklen : k < p.length := by
    rw [SimpleGraph.Walk.length_support] at hk
    omega
  rw [SimpleGraph.Walk.mk_mem_edges_iff_exists]
  refine ⟨k, hklen, ?_⟩
  rw [p.getVert_eq_support_getElem hklen.le,
    p.getVert_eq_support_getElem (by omega : k + 1 ≤ p.length)]

private lemma consecutivePair_getElem_indices {γ : List Lattice} {u z : Lattice}
    (hp : ConsecutivePair γ u z) :
    ∃ k : ℕ, ∃ hk : k + 1 < γ.length, γ[k] = u ∧ γ[k + 1] = z := by
  obtain ⟨pre, post, rfl⟩ := hp
  let k := pre.length
  have hk : k + 1 < (pre ++ u :: z :: post).length := by
    simp only [List.length_append, List.length_cons]
    omega
  refine ⟨k, hk, ?_, ?_⟩ <;>
    simp [k]

/-- Every oriented circuit diagonal occurs as an oriented edge of its native
cyclic polygon. -/
lemma exists_agreementCircuitPolygon_edge_of_consecutivePair
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice}
    (hp : ConsecutivePair γ u z) :
    ∃ e : ZMod γ.dropLast.length,
      (agreementCircuitPolygon C).vert e = u ∧
      (agreementCircuitPolygon C).vert (e + (1 : ZMod γ.dropLast.length)) = z := by
  let _ : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast, ne_eq]
    have := C.2.2.2
    omega⟩
  obtain ⟨k, hk, hu, hz⟩ := consecutivePair_getElem_indices hp
  let e : ZMod γ.dropLast.length := k
  have hkdrop : k < γ.dropLast.length := by
    simp only [List.length_dropLast]
    omega
  have heval : e.val = k := ZMod.val_natCast_of_lt hkdrop
  have he : (agreementCircuitPolygon C).vert e = u := by
    rw [agreementCircuitPolygon_vert C e]
    simp only [List.get_eq_getElem, List.getElem_dropLast, heval, hu]
  by_cases hnext : k + 1 < γ.dropLast.length
  · refine ⟨e, he, ?_⟩
    rw [agreementCircuitPolygon_vert_succ_of_lt C e (by simpa only [heval] using hnext)]
    simp only [List.get_eq_getElem, List.getElem_dropLast, heval, hz]
  · have hlast : k + 1 = γ.dropLast.length := by omega
    have hadd : (e + (1 : ZMod γ.dropLast.length)).val = 0 := by
      rw [ZMod.val_add, ZMod.val_one'' (by
        have := C.2.2.2
        simp only [List.length_dropLast]
        omega : γ.dropLast.length ≠ 1), heval, hlast, Nat.mod_self]
    have hezero : e + (1 : ZMod γ.dropLast.length) = 0 :=
      (ZMod.val_eq_zero _).mp hadd
    refine ⟨e, he, ?_⟩
    rw [hezero, agreementCircuitPolygon_vert C 0]
    simp only [List.get_eq_getElem, ZMod.val_zero, List.getElem_dropLast]
    rw [← hz, circuit_first_eq_last C]
    congr 2
    simp only [List.length_dropLast] at hlast
    omega

private lemma diagonal_height_ne {u z : Lattice} (h : DiagonalAdjacent u z) :
    (Pick.toReal u).2 ≠ (Pick.toReal z).2 := by
  rw [diagonalAdjacent_iff_coords] at h
  intro heq
  change (u.2 : ℝ) = (z.2 : ℝ) at heq
  have heq' : u.2 = z.2 := by exact_mod_cast heq
  omega

private lemma diagonal_side_height_cases {u z v w : Lattice}
    (huz : DiagonalAdjacent u z) (hvw : DiagonalAdjacent v w)
    (hmid : u + z = v + w) :
    (u.2 = v.2 ∧ z.2 = w.2) ∨ (u.2 = w.2 ∧ z.2 = v.2) := by
  rw [diagonalAdjacent_iff_coords] at huz hvw
  have hs : u.2 + z.2 = v.2 + w.2 := congrArg Prod.snd hmid
  omega

private lemma transverse_diagonal_cross_ne_zero {u z v w : Lattice}
    (huz : DiagonalAdjacent u z) (hu : EvenFace u)
    (hvw : DiagonalAdjacent v w) (hv : OddFace v)
    (hmid : u + z = v + w) :
    Pick.cross (Pick.toReal z - Pick.toReal u) (Pick.toReal w - Pick.toReal v) ≠ 0 := by
  have hstep := diagonalAdjacent_iff_coords.mp hvw
  have he : EvenFace (v.1, w.2) := by
    obtain ⟨k, hk⟩ := hv
    change Even (v.1 + w.2)
    rcases (show w.2 = v.2 + 1 ∨ w.2 = v.2 - 1 by omega) with hy | hy
    · exact ⟨k + 1, by omega⟩
    · exact ⟨k, by omega⟩
  have hd : DiagonalAdjacent (v.1, w.2) (w.1, v.2) := by
    rw [diagonalAdjacent_iff_coords]
    dsimp
    omega
  have hs : (v.1, w.2) + (w.1, v.2) = v + w := Prod.ext rfl (add_comm _ _)
  have hne : ((w.1 : ℝ) - v.1) * ((w.2 : ℝ) - v.2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (show w.1 ≠ v.1 by omega)))
      (sub_ne_zero.mpr (by exact_mod_cast (show w.2 ≠ v.2 by omega)))
  rcases eq_or_swap_of_diagonal_midpoint huz hd hu he (hmid.trans hs.symm) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Pick.cross, Pick.toReal, Prod.fst_sub, Prod.snd_sub] <;>
    intro hzero <;> apply hne
  · linear_combination hzero / 2
  · linear_combination -hzero / 2

private lemma real_midpoint_eq_of_diagonal_midpoint {u z v w : Lattice}
    (hmid : u + z = v + w) :
    (1 / 2 : ℝ) • Pick.toReal u + (1 / 2 : ℝ) • Pick.toReal z =
      (1 / 2 : ℝ) • Pick.toReal v + (1 / 2 : ℝ) • Pick.toReal w := by
  have hx := congrArg Prod.fst hmid
  have hy := congrArg Prod.snd hmid
  simp only [Prod.fst_add, Prod.snd_add] at hx hy
  have hxR := congrArg (fun q : ℤ => (q : ℝ)) hx
  have hyR := congrArg (fun q : ℤ => (q : ℝ)) hy
  push_cast at hxR hyR
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, Pick.toReal] <;> nlinarith

private lemma agreementCircuit_boundary_bisects_oddSegment
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ)
    (e : ZMod γ.dropLast.length) {u z v w : Lattice}
    (_hu : (agreementCircuitPolygon C).vert e = u)
    (_hz : (agreementCircuitPolygon C).vert (e + (1 : ZMod γ.dropLast.length)) = z)
    (huz : DiagonalAdjacent u z) (hue : EvenFace u)
    (hvw : DiagonalAdjacent v w) (hv : OddFace v)
    (hmid : u + z = v + w) {x : ℝ × ℝ}
    (hxP : x ∈ (agreementCircuitPolygon C).boundary)
    (hxOdd : x ∈ segment ℝ (Pick.toReal v) (Pick.toReal w)) :
    x = (1 / 2 : ℝ) • Pick.toReal u + (1 / 2 : ℝ) • Pick.toReal z := by
  obtain ⟨k, hk, hxEven⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hxP
  let a := γ[k]
  let b := γ[k + 1]
  have ha : AgreementDiagonal h a b := List.isChain_iff_getElem.mp C.path.2 k hk
  have hsum : a + b = v + w := even_odd_segment_intersection_eq_midpoint
    ha.1 ha.2.1 hvw hv ⟨hxEven, hxOdd⟩
  have hEven : x ∈ segment ℝ (Pick.toReal u) (Pick.toReal z) := by
    have hpairs := eq_or_swap_of_diagonal_midpoint ha.1 huz ha.2.1 hue
      (hsum.trans hmid.symm)
    rcases hpairs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp [a, b] at h1 h2
      rwa [h1, h2] at hxEven
    · dsimp [a, b] at h1 h2
      rw [h1, h2, segment_symm ℝ] at hxEven
      exact hxEven
  exact eq_real_midpoint_of_even_odd_segment_intersection huz hue hvw hv
    ⟨hEven, hxOdd⟩

private lemma midpoint_notMem_segment_left_of_height_ne {c d : ℝ × ℝ}
    (hcd : c.2 ≠ d.2) {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) :
    (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d ∉
      segment ℝ c ((1 / 2 + t) • c + (1 / 2 - t) • d) := by
  rw [segment_eq_image]
  rintro ⟨s, hs, heq⟩
  have hy := congrArg Prod.snd heq
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hy
  have hα : 0 ≤ 1 / 2 - t := by linarith
  have hcoef : s * (1 / 2 - t) ≤ 1 / 2 - t := by
    exact mul_le_of_le_one_left hα hs.2
  have hcoeflt : s * (1 / 2 - t) < 1 / 2 :=
    lt_of_le_of_lt hcoef (by linarith)
  have hfactor : (d.2 - c.2) * (s * (1 / 2 - t) - 1 / 2) = 0 := by
    linear_combination hy
  have hz : s * (1 / 2 - t) - 1 / 2 = 0 := by
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr (Ne.symm hcd))
  linarith

private lemma midpoint_notMem_segment_right_of_height_ne {c d : ℝ × ℝ}
    (hcd : c.2 ≠ d.2) {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) :
    (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d ∉
      segment ℝ ((1 / 2 - t) • c + (1 / 2 + t) • d) d := by
  rw [segment_symm, add_comm ((1 / 2 : ℝ) • c), add_comm ((1 / 2 - t) • c)]
  exact midpoint_notMem_segment_left_of_height_ne hcd.symm ht0 ht

private lemma diagonal_side_min_eq {u z v w : Lattice}
    (huz : DiagonalAdjacent u z) (hvw : DiagonalAdjacent v w)
    (hmid : u + z = v + w) :
    min (Pick.toReal u).2 (Pick.toReal z).2 =
      min (Pick.toReal v).2 (Pick.toReal w).2 := by
  rcases diagonal_side_height_cases huz hvw hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1R := congrArg (fun q : ℤ => (q : ℝ)) h1
    have h2R := congrArg (fun q : ℤ => (q : ℝ)) h2
    exact congrArg₂ min h1R h2R
  · have h1R := congrArg (fun q : ℤ => (q : ℝ)) h1
    have h2R := congrArg (fun q : ℤ => (q : ℝ)) h2
    rw [show min (Pick.toReal u).2 (Pick.toReal z).2 =
      min (Pick.toReal w).2 (Pick.toReal v).2 from congrArg₂ min h1R h2R]
    exact min_comm _ _

private lemma diagonal_side_max_eq {u z v w : Lattice}
    (huz : DiagonalAdjacent u z) (hvw : DiagonalAdjacent v w)
    (hmid : u + z = v + w) :
    max (Pick.toReal u).2 (Pick.toReal z).2 =
      max (Pick.toReal v).2 (Pick.toReal w).2 := by
  rcases diagonal_side_height_cases huz hvw hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1R := congrArg (fun q : ℤ => (q : ℝ)) h1
    have h2R := congrArg (fun q : ℤ => (q : ℝ)) h2
    exact congrArg₂ max h1R h2R
  · have h1R := congrArg (fun q : ℤ => (q : ℝ)) h1
    have h2R := congrArg (fun q : ℤ => (q : ℝ)) h2
    rw [show max (Pick.toReal u).2 (Pick.toReal z).2 =
      max (Pick.toReal w).2 (Pick.toReal v).2 from congrArg₂ max h1R h2R]
    exact max_comm _ _

/-- The two odd side cells of an actual circuit edge have different native
Jordan winding classes. The proof is the pinned single-edge jump theorem,
transported to the odd centres along transverse boundary-avoiding segments. -/
theorem winding_ne_of_agreementCircuitPolygon_edge
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ)
    (e : ZMod (agreementCircuitPolygon C).n) {u z v w : Lattice}
    (hu : (agreementCircuitPolygon C).vert e = u)
    (hz : (agreementCircuitPolygon C).vert
      (e + (1 : ZMod (agreementCircuitPolygon C).n)) = z)
    (huz : DiagonalAdjacent u z) (hue : EvenFace u)
    (hvw : DiagonalAdjacent v w) (hv : OddFace v)
    (hmid : u + z = v + w) :
    (agreementCircuitPolygon C).winding (Pick.toReal v) ≠
      (agreementCircuitPolygon C).winding (Pick.toReal w) := by
  let P := agreementCircuitPolygon C
  let a := Pick.toReal u
  let b := Pick.toReal z
  let c := Pick.toReal v
  let d := Pick.toReal w
  let m : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  let n : ℝ × ℝ := d - c
  have hmodd : m = (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d := by
    exact real_midpoint_eq_of_diagonal_midpoint hmid
  have hfoot : P.foot e (1 / 2) = m := by
    dsimp [P, Pick.LatticePolygon.foot, m, a, b]
    simp [hu, hz]
    norm_num
  have hne : a.2 ≠ b.2 := diagonal_height_ne huz
  have hneP : (Pick.toReal (P.vert e)).2 ≠
      (Pick.toReal (P.vert (e + 1))).2 := by
    rw [hu, hz]
    exact hne
  obtain ⟨ρ, hρ, hball⟩ := Pick.winding_sub_edge_const_near_foot P
    (agreementCircuitPolygon_isSimple C) e hneP
    (s := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  let N : ℝ := ‖n‖
  let t : ℝ := min (1 / 4) (ρ / (2 * (N + 1)))
  have hden : 0 < 2 * (N + 1) := by
    dsimp [N]
    positivity
  have ht0 : 0 < t := by
    exact lt_min (by norm_num) (div_pos hρ hden)
  have ht : t < 1 / 2 := by
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htN : t * N < ρ := by
    calc
      t * N ≤ (ρ / (2 * (N + 1))) * N :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by dsimp [N]; positivity)
      _ < ρ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        dsimp [N]
        nlinarith [norm_nonneg n]
  let qm : ℝ × ℝ := m - t • n
  let qp : ℝ × ℝ := m + t • n
  have hqmOdd : qm = (1 / 2 + t) • c + (1 / 2 - t) • d := by
    dsimp [qm, n]
    rw [hmodd]
    module
  have hqpOdd : qp = (1 / 2 - t) • c + (1 / 2 + t) • d := by
    dsimp [qp, n]
    rw [hmodd]
    module
  have hqmCross : Pick.cross (b - a) (qm - a) = -t * Pick.cross (b - a) n := by
    dsimp [qm, m]
    simp only [Pick.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hqpCross : Pick.cross (b - a) (qp - a) = t * Pick.cross (b - a) n := by
    dsimp [qp, m]
    simp only [Pick.cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hcross : Pick.cross (b - a) n ≠ 0 := by
    exact transverse_diagonal_cross_ne_zero huz hue hvw hv hmid
  have hqmDist : dist qm (P.foot e (1 / 2)) = t * N := by
    rw [hfoot]
    dsimp [qm, N]
    rw [dist_eq_norm]
    have hdiff : m - t • n - m = -(t • n) := by abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have hqpDist : dist qp (P.foot e (1 / 2)) = t * N := by
    rw [hfoot]
    dsimp [qp, N]
    rw [dist_eq_norm]
    have hdiff : m + t • n - m = t • n := by abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have hlocalm := hball qm (by rw [hqmDist]; exact htN)
  have hlocalp := hball qp (by rw [hqpDist]; exact htN)
  rw [hu, hz, hfoot] at hlocalm hlocalp
  change P.winding qm - Pick.LatticePolygon.edgeWind a b qm =
    P.winding m - Pick.LatticePolygon.edgeWind a b m at hlocalm
  change P.winding qp - Pick.LatticePolygon.edgeWind a b qp =
    P.winding m - Pick.LatticePolygon.edgeWind a b m at hlocalp
  have hcd : c.2 ≠ d.2 := diagonal_height_ne hvw
  have hminus := sub_pos.mpr ht
  have hplus : 0 < 1 / 2 + t := by positivity
  have hsum : 1 / 2 + t + (1 / 2 - t) = 1 := by ring
  have bounds {x : ℝ × ℝ} (hx : x ∈ openSegment ℝ c d) :
      min a.2 b.2 < x.2 ∧ x.2 < max a.2 b.2 := by
    rw [show min a.2 b.2 = min c.2 d.2 from diagonal_side_min_eq huz hvw hmid,
      show max a.2 b.2 = max c.2 d.2 from diagonal_side_max_eq huz hvw hmid]
    change x.2 ∈ Ioo (min c.2 d.2) (max c.2 d.2)
    rw [← openSegment_eq_Ioo' hcd]
    obtain ⟨i, j, hi, hj, hij, rfl⟩ := hx
    exact ⟨i, j, hi, hj, hij, rfl⟩
  have hm : qm ∈ openSegment ℝ c d := ⟨_, _, hplus, hminus, hsum, hqmOdd.symm⟩
  have hp : qp ∈ openSegment ℝ c d :=
    ⟨_, _, hminus, hplus, (add_comm _ _).trans hsum, hqpOdd.symm⟩
  have hqmBounds := bounds hm
  have hqpBounds := bounds hp
  have hqmSeg := openSegment_subset_segment ℝ c d hm
  have hqpSeg := openSegment_subset_segment ℝ c d hp
  have hbisect {x : ℝ × ℝ} (hxP : x ∈ P.boundary) (hxOdd : x ∈ segment ℝ c d) :
      x = m := by
    exact agreementCircuit_boundary_bisects_oddSegment C e hu hz huz hue hvw hv hmid
      hxP hxOdd
  have hmnotm : m ∉ segment ℝ c qm := by
    rw [hmodd, hqmOdd]
    exact midpoint_notMem_segment_left_of_height_ne hcd ht0 ht
  have hmnotp : m ∉ segment ℝ qp d := by
    rw [hmodd, hqpOdd]
    exact midpoint_notMem_segment_right_of_height_ne hcd ht0 ht
  have hsubm : segment ℝ c qm ⊆ P.boundaryᶜ := by
    intro x hx hxP
    have hxOdd : x ∈ segment ℝ c d :=
      (convex_segment c d).segment_subset (left_mem_segment ℝ _ _) hqmSeg hx
    have hxmid := hbisect hxP hxOdd
    rw [hxmid] at hx
    exact hmnotm hx
  have hsubp : segment ℝ qp d ⊆ P.boundaryᶜ := by
    intro x hx hxP
    have hxOdd : x ∈ segment ℝ c d :=
      (convex_segment c d).segment_subset hqpSeg (right_mem_segment ℝ _ _) hx
    have hxmid := hbisect hxP hxOdd
    rw [hxmid] at hx
    exact hmnotp hx
  have hwm : P.winding c = P.winding qm :=
    Pick.winding_const_of_isPreconnected P hsubm (convex_segment _ _).isPreconnected
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hwp : P.winding qp = P.winding d :=
    Pick.winding_const_of_isPreconnected P hsubp (convex_segment _ _).isPreconnected
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hqmNe : Pick.cross (b - a) (qm - a) ≠ 0 := by
    rw [hqmCross]
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt ht0)) hcross
  by_cases hleft : 0 < Pick.cross (b - a) (qm - a)
  · have hright : Pick.cross (b - a) (qp - a) < 0 := by
      rw [hqpCross]
      rw [hqmCross] at hleft
      rwa [neg_mul, neg_pos] at hleft
    have hjump := Pick.edgeWind_jump_one a b qm qp hne
      hqmBounds.1 hqmBounds.2 hqpBounds.1 hqpBounds.2 hleft hright
    intro heq
    have heq' : P.winding qm = P.winding qp := hwm.symm.trans (heq.trans hwp.symm)
    have hdiff : P.winding qm - P.winding qp = 1 := by linarith only [hlocalm, hlocalp, hjump]
    rw [heq'] at hdiff
    norm_num at hdiff
  · have hqmNeg : Pick.cross (b - a) (qm - a) < 0 :=
      lt_of_le_of_ne (le_of_not_gt hleft) hqmNe
    have hleft' : 0 < Pick.cross (b - a) (qp - a) := by
      rw [hqpCross]
      rw [hqmCross] at hqmNeg
      rwa [neg_mul, neg_neg_iff_pos] at hqmNeg
    have hjump := Pick.edgeWind_jump_one a b qp qm hne
      hqpBounds.1 hqpBounds.2 hqmBounds.1 hqmBounds.2 hleft' hqmNeg
    intro heq
    have heq' : P.winding qp = P.winding qm := hwp.trans (heq.symm.trans hwm)
    have hdiff : P.winding qp - P.winding qm = 1 := by linarith only [hlocalm, hlocalp, hjump]
    rw [heq'] at hdiff
    norm_num at hdiff

/-- The odd side cells of any circuit diagonal are Jordan-separated. -/
theorem winding_ne_of_circuitDiagonal
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z v w : Lattice}
    (hd : CircuitDiagonal h γ u z)
    (hvw : DiagonalAdjacent v w) (hv : OddFace v) (hmid : u + z = v + w) :
    (agreementCircuitPolygon C).winding (Pick.toReal v) ≠
      (agreementCircuitPolygon C).winding (Pick.toReal w) := by
  rcases hd with ⟨hagree, hp | hp⟩
  · obtain ⟨e, hu, hz⟩ := exists_agreementCircuitPolygon_edge_of_consecutivePair C hp
    exact winding_ne_of_agreementCircuitPolygon_edge C e hu hz
      hagree.1 hagree.2.1 hvw hv hmid
  · obtain ⟨e, hz, hu⟩ := exists_agreementCircuitPolygon_edge_of_consecutivePair C hp
    have hmid' : z + u = v + w := by simpa only [add_comm] using hmid
    have hne := winding_ne_of_agreementCircuitPolygon_edge C e hz hu
      (diagonalAdjacent_symm hagree.1)
      (evenFace_of_diagonal hagree.1 hagree.2.1) hvw hv hmid'
    exact hne

end SquareIce.TorusLimit
