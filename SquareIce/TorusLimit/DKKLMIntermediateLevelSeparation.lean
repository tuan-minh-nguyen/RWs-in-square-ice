import SquareIce.TorusLimit.DKKLMIntermediateLevelGeometry
import SquareIce.TorusLimit.PlanarExternalNoncrossing
import SquareIce.Components.ComponentTranslation

/-! # Exact intermediate-level circuits

We take the dual interface of a finite component of odd faces above a
prescribed even height. A cycle through an edge at its rightmost face surrounds
the whole component. Every vertex of the cycle has the prescribed height.
-/

set_option warningAsError true

open Set
open SquareIce InfiniteVolume TorusLimit
open SquareIce.ComponentTranslation SquareIce.RaySpinka.PlanarDuality
open SquareIce.TorusLimit.DKKLMAuxiliary SquareIce.TorusLimit.PlanarExternalNoncrossing

namespace SquareIce.DKKLMIntermediateLevelGeometry

/-- The odd diagonal component reached by steps whose destinations are
strictly above `k`. The seed itself is included. -/
def oddSuperlevelComponent (h : Lattice → ℤ) (k : ℤ) (seed : Lattice) : Set Lattice :=
  {v | Relation.ReflTransGen (fun x y => DiagonalAdjacent x y ∧ k < h y) seed v}

lemma oddSuperlevelComponent_antitone (h : Lattice → ℤ) (seed : Lattice) :
    Antitone (fun k => oddSuperlevelComponent h k seed) :=
  fun _ _ hkl u hu =>
    Relation.ReflTransGen.mono (fun _ _ hs => ⟨hs.1, hkl.trans_lt hs.2⟩) seed u hu

private lemma oddSuperlevelComponent_odd_high {h : Lattice → ℤ} {k : ℤ} {seed v : Lattice}
    (hs : OddFace seed) (hk : k < h seed) (hv : v ∈ oddSuperlevelComponent h k seed) :
    OddFace v ∧ k < h v := by
  induction hv with
  | refl => exact ⟨hs, hk⟩
  | tail _ hstep ih => exact ⟨oddFace_of_diagonal hstep.1 ih.1, hstep.2⟩

/-- The endpoints of two crossing diagonals of different parity are adjacent. -/
lemma adjacent_of_even_odd_diagonal_midpoint {u z v w : Lattice}
    (hu : EvenFace u) (hv : OddFace v)
    (huv : DiagonalAdjacent u z) (hvw : DiagonalAdjacent v w) (hmid : u + z = v + w) :
    Adjacent u v := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  have h₁ : u.1 + z.1 = v.1 + w.1 := congrArg Prod.fst hmid
  have h₂ : u.2 + z.2 = v.2 + w.2 := congrArg Prod.snd hmid
  rw [adjacent_iff_coords]
  rcases diagonalAdjacent_iff_coords.mp huv with h | h | h | h <;>
    rcases diagonalAdjacent_iff_coords.mp hvw with j | j | j | j <;> omega

private lemma exists_adjacent_in_set_of_dualBoundaryAdj
    {F : Set Lattice} {u z : Lattice} (hu : dualBoundaryAdj F u z) :
    ∃ v ∈ F, Adjacent u v := by
  obtain ⟨hd, hu, _, v, w, hv, hw, hcut, hmid⟩ := hu
  rcases hcut.2 with ⟨hvF, _⟩ | ⟨hwF, _⟩
  · exact ⟨v, hvF, adjacent_of_even_odd_diagonal_midpoint hu hv hd hcut.1 hmid⟩
  · exact ⟨w, hwF, adjacent_of_even_odd_diagonal_midpoint hu hw hd
      (diagonalAdjacent_symm hcut.1) (by simpa only [add_comm v w] using hmid)⟩

private lemma height_eq_of_oddSuperlevelCut {h : Lattice → ℤ} (hh : OneLipschitz h)
    (hodd : ∀ v, OddFace v → Odd (h v)) {k : ℤ} (hk : Even k) {seed : Lattice}
    (hs : OddFace seed) (hseed : k < h seed) {u z : Lattice}
    (huz : dualBoundaryAdj (oddSuperlevelComponent h k seed) u z) :
    h u = k ∧ h z = k := by
  let F := oddSuperlevelComponent h k seed
  obtain ⟨hd, hu, hz, v, w, hv, hw, hcut, hmid⟩ := huz
  have huv := adjacent_of_even_odd_diagonal_midpoint hu hv hd hcut.1 hmid
  have huw := adjacent_of_even_odd_diagonal_midpoint hu hw hd (diagonalAdjacent_symm hcut.1)
    (by simpa only [add_comm v w] using hmid)
  have hzv := adjacent_of_even_odd_diagonal_midpoint hz hv (diagonalAdjacent_symm hd)
    hcut.1 (by simpa only [add_comm u z] using hmid)
  have hzw := adjacent_of_even_odd_diagonal_midpoint hz hw (diagonalAdjacent_symm hd)
    (diagonalAdjacent_symm hcut.1) (by simpa only [add_comm u z, add_comm v w] using hmid)
  have step {x a b : Lattice} (ha : OddFace a) (hb : OddFace b) (hab : DiagonalAdjacent a b)
      (haF : a ∈ F) (hbF : b ∉ F) (hxa : Adjacent x a) (hxb : Adjacent x b) : h x = k := by
    have ha' := (oddSuperlevelComponent_odd_high hs hseed haF).2
    have hb' : h b ≤ k := by
      by_contra! hb'
      exact hbF (haF.tail ⟨hab, hb'⟩)
    obtain ⟨l, hl⟩ := hk
    obtain ⟨i, hi⟩ := hodd a ha
    obtain ⟨j, hj⟩ := hodd b hb
    have hx₁ := abs_le.mp ((hh x a hxa).le)
    have hx₂ := abs_le.mp ((hh x b hxb).le)
    omega
  rcases hcut.2 with ⟨hvF, hwF⟩ | ⟨hwF, hvF⟩
  · exact ⟨step hv hw hcut.1 hvF hwF huv huw, step hv hw hcut.1 hvF hwF hzv hzw⟩
  · exact ⟨step hw hv (diagonalAdjacent_symm hcut.1) hwF hvF huw huv,
      step hw hv (diagonalAdjacent_symm hcut.1) hwF hvF hzw hzv⟩

private lemma eq_or_swap_of_odd_diagonal_midpoint {v w a b : Lattice}
    (hvw : DiagonalAdjacent v w) (hab : DiagonalAdjacent a b)
    (hv : OddFace v) (ha : OddFace a) (hm : v + w = a + b) :
    (v = a ∧ w = b) ∨ (v = b ∧ w = a) := by
  have hshift : (v + (1, 0)) + (w + (1, 0)) = (a + (1, 0)) + (b + (1, 0)) := by
    calc
      _ = (v + w) + ((1, 0) + (1, 0)) := by abel
      _ = _ := by rw [hm]; abel
  simpa only [add_right_cancel_iff] using
    (eq_or_swap_of_diagonal_midpoint (diagonalAdjacent_add (1, 0) hvw)
      (diagonalAdjacent_add (1, 0) hab) (evenFace_east_of_oddFace hv)
      (evenFace_east_of_oddFace ha) hshift)

private lemma avoidingOddStep_of_mem_iff {F : Set Lattice} {h : Lattice → ℤ} {r v w : Lattice}
    (p : (dualBoundaryGraph F).Walk r r) (hvw : DiagonalAdjacent v w) (hv : OddFace v)
    (hmem : v ∈ F ↔ w ∈ F) : AvoidingOddStep h p.support v w := by
  refine ⟨⟨hvw, hv⟩, ?_⟩
  rintro ⟨u, z, hγ, hmid⟩
  have hd : (dualBoundaryGraph F).Adj u z := by
    rcases hγ.2 with h | h
    · exact Consecutive.rel p.isChain_adj_support h
    · exact (Consecutive.rel p.isChain_adj_support h).symm
  obtain ⟨_, _, _, a, b, ha, _, hab, hsum⟩ := hd
  rcases eq_or_swap_of_odd_diagonal_midpoint hvw hab.1 hv ha (hmid.symm.trans hsum) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab.2.elim (fun h => h.2 (hmem.mp h.1)) (fun h => h.2 (hmem.mpr h.1))
  · exact hab.2.elim (fun h => h.2 (hmem.mpr h.1)) (fun h => h.2 (hmem.mp h.1))

/-- A finite diagonally connected set of odd faces is surrounded by a
cycle of its dual interface. The cycle depends only on the set of odd faces. -/
theorem exists_dualBoundaryCycle_surrounding_connectedOddSet
    {F : Set Lattice} (hfin : F.Finite) (hodd : ∀ v ∈ F, OddFace v)
    {seed : Lattice} (hsF : seed ∈ F)
    (hconn : ∀ v ∈ F,
      Relation.ReflTransGen (fun x y => DiagonalAdjacent x y ∧ y ∈ F) seed v) :
    ∃ (r : Lattice) (p : (dualBoundaryGraph F).Walk r r), p.IsCycle ∧
      ∀ {h : Lattice → ℤ} {k : ℤ} (C : SignedAgreementCircuit h k p.support),
        ∀ v ∈ F, Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  classical
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image hfin.toFinset Prod.fst
    ⟨seed, hfin.mem_toFinset.mpr hsF⟩
  have haF : a ∈ F := hfin.mem_toFinset.mp ha
  have haodd := hodd a haF
  have hmax (v : Lattice) (hv : v ∈ F) : v.1 ≤ a.1 := hamax v (hfin.mem_toFinset.mpr hv)
  let b := a + (1, 1)
  let c := b + (1, 1)
  let u := a + (1, 0)
  let z := a + (0, 1)
  have hab : DiagonalAdjacent a b := Or.inl rfl
  have hbc : DiagonalAdjacent b c := Or.inl rfl
  have hbodd := oddFace_of_diagonal hab haodd
  have hbF : b ∉ F := fun h => by have := hmax b h; simp [b] at this
  have hcF : c ∉ F := fun h => by have := hmax c h; simp [c, b] at this
  have hmid : u + z = a + b := by
    apply Prod.ext <;> simp [u, z, b]
    omega
  have hcut : (dualBoundaryGraph F).Adj u z := by
    refine ⟨?_, evenFace_east_of_oddFace haodd, evenFace_north_of_oddFace haodd,
      a, b, haodd, hbodd, ⟨hab, Or.inl ⟨haF, hbF⟩⟩, hmid⟩
    rw [diagonalAdjacent_iff_coords]
    exact Or.inr (Or.inr (Or.inr ⟨by simp [u, z], by simp [u, z]⟩))
  obtain ⟨r, p, hp, hcutEdge⟩ := exists_dualBoundary_cycle_containing_edge hfin hcut
  refine ⟨r, p, hp, ?_⟩
  intro h k C
  have hsupport {x : Lattice} (hx : x ∈ p.support) :
      x ∈ (dualBoundaryGraph F).support := by
    rw [p.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil] at hx
    obtain ⟨e, he, hxe⟩ := hx
    induction e using Sym2.ind with
    | _ u z =>
      have hadj := p.adj_of_mem_edges he
      have hm : Sym2.Mem x s(u, z) := hxe
      rw [Sym2.mem_iff'] at hm
      exact hm.elim (fun e => e ▸ hadj.left_mem_support) (fun e => e ▸ hadj.right_mem_support)
  have hhalo {u} (hu : u ∈ p.support) : u ∈ oddCellHalo F :=
    dualBoundaryGraph_support_subset_halo F (hsupport hu)
  let P := agreementCircuitPolygon C
  have hnj := circuitDiagonal_of_mem_signedCircuit_edges p C hcutEdge
  have hwne := winding_ne_of_circuitDiagonal C hnj hab haodd hmid
  have hc0 : P.winding (Pick.toReal c) = 0 := by
    let _ : NeZero p.support.dropLast.length := ⟨by
      have := C.2.2.2
      simp only [List.length_dropLast]
      omega⟩
    apply Pick.winding_eq_zero_of_right
    intro i
    have hi := hhalo (agreementCircuitPolygon_vert_mem' C i)
    obtain ⟨v, hvF, hv⟩ := Set.mem_iUnion₂.mp hi
    have hle : (P.vert i).1 ≤ v.1 + 1 := hv.2.1
    have hfar : (P.vert i).1 < c.1 := by
      have := hmax v hvF
      simp only [c, b, Prod.fst_add]
      omega
    change ((P.vert i).1 : ℝ) < (c.1 : ℝ)
    exact_mod_cast hfar
  have hb0 : P.winding (Pick.toReal b) = 0 :=
    (winding_eq_of_avoidingOddStep_source C
      (avoidingOddStep_of_mem_iff p hbc hbodd (iff_of_false hbF hcF))).trans hc0
  have hpath_mem {v : Lattice}
      (hv : Relation.ReflTransGen (fun x y => DiagonalAdjacent x y ∧ y ∈ F) seed v) :
      v ∈ F := by
    cases hv with
    | refl => exact hsF
    | tail _ he => exact he.2
  have hconst (v : Lattice) (hv : v ∈ F) :
      P.winding (Pick.toReal seed) = P.winding (Pick.toReal v) := by
    have hpath := hconn v hv
    induction hpath with
    | refl => rfl
    | @tail y z hy hstep ih =>
      have hyF := hpath_mem hy
      exact (ih hyF).trans (winding_eq_of_avoidingOddStep_source C
        (avoidingOddStep_of_mem_iff p hstep.1 (hodd y hyF) (iff_of_true hyF hstep.2)))
  intro v hv
  apply (mem_boundedComplementInterior_iff_winding P (agreementCircuitPolygon_isSimple C) _).mpr
  constructor
  · intro hvP
    obtain ⟨i, hi, hseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hvP
    exact (notMem_embeddedAgreementEdges_of_l1Dist_lt (h := h) (hodd v hv) (by simp [l1Dist]))
      ⟨p.support[i], p.support[i + 1], List.isChain_iff_getElem.mp C.path.2 i hi, hseg⟩
  · intro hv0
    exact hwne ((hconst a haF).symm.trans ((hconst v hv).trans (hv0.trans hb0.symm)))

/-- A finite component strictly above an even height is enclosed by an
exact-level agreement circuit in its dual interface. -/
theorem exists_exactLevelCircuit_surrounding_oddSuperlevelComponent
    {h : Lattice → ℤ} (hh : OneLipschitz h) (hodd : ∀ v, OddFace v → Odd (h v))
    {k : ℤ} (hk : Even k) {seed : Lattice} (hs : OddFace seed) (hseed : k < h seed)
    (hfin : (oddSuperlevelComponent h k seed).Finite) :
    ∃ (γ : List Lattice) (C : ExactLevelAgreementCircuit h k γ),
      (∀ v ∈ oddSuperlevelComponent h k seed,
        Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon C.1)) ∧
      (∀ u ∈ γ, ∃ v ∈ oddSuperlevelComponent h k seed, Adjacent u v) := by
  classical
  let F := oddSuperlevelComponent h k seed
  have hsF : seed ∈ F := Relation.ReflTransGen.refl
  have ho : ∀ v ∈ F, OddFace v := fun _ hv => (oddSuperlevelComponent_odd_high hs hseed hv).1
  have hconn (v : Lattice) (hv : v ∈ F) :
      Relation.ReflTransGen (fun x y => DiagonalAdjacent x y ∧ y ∈ F) seed v := by
    induction hv with
    | refl => exact Relation.ReflTransGen.refl
    | tail hprev hstep ih => exact ih.tail ⟨hstep.1, hprev.tail hstep⟩
  obtain ⟨r, p, hp, hinside⟩ := exists_dualBoundaryCycle_surrounding_connectedOddSet hfin ho hsF hconn
  have hlevel {u z} (hu : (dualBoundaryGraph F).Adj u z) : h u = k ∧ h z = k :=
    height_eq_of_oddSuperlevelCut hh hodd hk hs hseed hu
  have hvertex {x : Lattice} (hx : x ∈ p.support) :
      h x = k ∧ x ∈ (dualBoundaryGraph F).support := by
    rw [p.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil] at hx
    obtain ⟨e, he, hxe⟩ := hx
    induction e using Sym2.ind with
    | _ u z =>
      have hadj := p.adj_of_mem_edges he
      have hm : Sym2.Mem x s(u, z) := hxe
      rw [Sym2.mem_iff'] at hm
      rcases hm with rfl | rfl
      · exact ⟨(hlevel hadj).1, hadj.left_mem_support⟩
      · exact ⟨(hlevel hadj).2, hadj.right_mem_support⟩
  have hA {u z} (he : (dualBoundaryGraph F).Adj u z) : AgreementDiagonal h u z := by
    refine ⟨he.1, he.2.1, ?_⟩
    simp only [evenSpin, (hlevel he).1, (hlevel he).2]
  have C : ExactLevelAgreementCircuit h k p.support :=
    ⟨by simpa only [evenSpin, (hvertex p.start_mem_support).1] using
        signedAgreementCircuit_support_of_agreementDualCycle hp hA, fun _ hx => (hvertex hx).1⟩
  refine ⟨p.support, C, hinside C.1, ?_⟩
  intro u hu
  obtain ⟨z, hz⟩ := (hvertex hu).2
  exact exists_adjacent_in_set_of_dualBoundaryAdj hz

private lemma isOpen_boundedComplementInterior (P : Pick.LatticePolygon) :
    IsOpen (boundedComplementInterior P) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hopen : IsOpen (connectedComponentIn P.boundaryᶜ p) :=
    (Pick.boundary_isClosed P).isOpen_compl.connectedComponentIn
  refine Filter.mem_of_superset (hopen.mem_nhds (mem_connectedComponentIn hp.1)) ?_
  intro q hq
  exact ⟨connectedComponentIn_subset _ _ hq, connectedComponentIn_eq hq ▸ hp.2⟩

/-- A bounded complementary component of a trace inside a simple polygon
also lies inside that polygon. -/
theorem mem_interior_of_bounded_component_of_inside_trace
    (P : Pick.LatticePolygon) (hP : P.IsSimple) {T B : Set (ℝ × ℝ)}
    (hT : T ⊆ boundedComplementInterior P) (hB : IsPreconnected B)
    (hPB : P.boundary ⊆ B) (hBT : B ⊆ Tᶜ)
    {x : ℝ × ℝ} (hx : Bornology.IsBounded (connectedComponentIn Tᶜ x)) :
    x ∈ boundedComplementInterior P := by
  classical
  by_cases hxP : x ∈ P.boundary
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => (P.vert j).1)
      ⟨0, Finset.mem_univ 0⟩
    let q := Pick.toReal (P.vert i)
    have hqB : q ∈ B := hPB (by
      rw [Pick.LatticePolygon.boundary]
      exact Set.mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩)
    have hle {y : ℝ × ℝ} (hy : y ∈ boundedComplementInterior P) : y.1 ≤ q.1 := by
      by_contra! hn
      have hzero : P.winding y = 0 := by
        apply Pick.winding_eq_zero_of_right
        intro j
        have hj : (((P.vert j).1 : ℤ) : ℝ) ≤ q.1 := by
          change (((P.vert j).1 : ℤ) : ℝ) ≤ ((P.vert i).1 : ℝ)
          exact_mod_cast hi j (Finset.mem_univ j)
        exact hj.trans_lt hn
      exact ((mem_boundedComplementInterior_iff_winding P hP y).mp hy).2 hzero
    have hlt {y : ℝ × ℝ} (hy : y ∈ boundedComplementInterior P) : y.1 < q.1 := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_boundedComplementInterior P) y hy
      let z : ℝ × ℝ := (y.1 + ε / 2, y.2)
      have hz : z ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · simp only [Real.dist_eq, z, add_sub_cancel_left, abs_of_pos (half_pos hε)]
          linarith
        · simpa only [z, dist_self] using hε
      have hzle := hle (hball hz)
      change y.1 + ε / 2 ≤ q.1 at hzle
      linarith
    let R : Set (ℝ × ℝ) := Ici q.1 ×ˢ {q.2}
    have hRsub : R ⊆ Tᶜ := fun y hy hyT => (not_lt_of_ge hy.1) (hlt (hT hyT))
    have hqR : q ∈ R := ⟨mem_Ici.mpr le_rfl, rfl⟩
    have hRpre : IsPreconnected R := isPreconnected_Ici.prod isPreconnected_singleton
    have hqC := hB.subset_connectedComponentIn (hPB hxP) hBT hqB
    have hRin : R ⊆ connectedComponentIn Tᶜ x := by
      rw [connectedComponentIn_eq hqC]
      exact hRpre.subset_connectedComponentIn hqR hRsub
    have himage : Ici q.1 ⊆ Prod.fst '' R := fun r hr =>
      ⟨(r, q.2), ⟨hr, rfl⟩, rfl⟩
    exact (not_bddAbove_Ici q.1
      ((LipschitzWith.prod_fst.isBounded_image (hx.subset hRin)).bddAbove.mono himage)).elim
  · by_cases hbx : Bornology.IsBounded (connectedComponentIn P.boundaryᶜ x)
    · exact ⟨hxP, hbx⟩
    · exfalso
      refine hbx (hx.subset ?_)
      apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hxP)
      intro y hy hyT
      exact hbx ((connectedComponentIn_eq hy).symm ▸ (hT hyT).2)

/-- Every ordinary path with an edge has an odd vertex on its trace. -/
lemma exists_oddVertex_on_pathTrace {δ : List Lattice} (hlen : 2 ≤ δ.length)
    (hpath : δ.IsChain Adjacent) :
    ∃ v ∈ δ, OddFace v ∧ Pick.toReal v ∈ PathTrace δ := by
  have hcon := SquareIce.PartialCircuitBlocking.consecutive_getElem
    (show 0 + 1 < δ.length by omega)
  have hstep := Consecutive.rel hpath hcon
  have ht := mem_pathTrace_of_consecutive hcon
  rcases evenFace_or_oddFace (δ[0]'(by omega)) with he | ho
  · exact ⟨δ[1], Consecutive.right_mem hcon, oddFace_of_even_adjacent hstep he, ht.2⟩
  · exact ⟨δ[0], Consecutive.left_mem hcon, ho, ht.1⟩

/-- A high ordinary path enclosing a bounded region has an exact-level
agreement circuit outside it. We retain the superlevel component of the
chosen odd vertex along with the circuit. -/
theorem exists_exactLevelCircuit_enclosing_highPath
    {h : Lattice → ℤ} (hh : OneLipschitz h) (hodd : ∀ v, OddFace v → Odd (h v))
    {k : ℤ} (hk : Even k) (hfin : {v : Lattice | OddFace v ∧ k < h v}.Finite)
    {δ : List Lattice} (hpath : δ.IsChain Adjacent) (hhigh : ∀ v ∈ δ, k < h v)
    {v : Lattice} (hv : v ∈ δ) (hvodd : OddFace v) (hvTrace : Pick.toReal v ∈ PathTrace δ) :
    ∃ (γ : List Lattice) (C : ExactLevelAgreementCircuit h k γ),
      (∀ x : ℝ × ℝ, Bornology.IsBounded (connectedComponentIn (PathTrace δ)ᶜ x) →
        x ∈ boundedComplementInterior (agreementCircuitPolygon C.1)) ∧
      (∀ x ∈ oddSuperlevelComponent h k v,
        Pick.toReal x ∈ boundedComplementInterior (agreementCircuitPolygon C.1)) ∧
      (∀ u ∈ γ, ∃ x ∈ oddSuperlevelComponent h k v, Adjacent u x) := by
  have hvh := hhigh v hv
  have hsubset : oddSuperlevelComponent h k v ⊆ {v : Lattice | OddFace v ∧ k < h v} :=
    fun _ hu => oddSuperlevelComponent_odd_high hvodd hvh hu
  obtain ⟨γ, C, hγ, hhγ⟩ := exists_exactLevelCircuit_surrounding_oddSuperlevelComponent
    hh hodd hk hvodd hvh (hfin.subset hsubset)
  let P := agreementCircuitPolygon C.1
  have hvI := hγ v Relation.ReflTransGen.refl
  have hdis : Disjoint (PathTrace δ) (PathTrace γ) := by
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨z, hz, hz'⟩ := exists_common_vertex_of_ordinary_cross_trace_intersection
      (hpath.imp fun {_ _} he => ordinaryAdjacent_of_adjacent he)
      (C.1.path.2.imp fun {_ _} he => he.1) ⟨hy, hy'⟩
    exact (hhigh z hz).ne (C.2 z hz').symm
  have hPB := SquareIce.PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace C.1
  have htrace : PathTrace δ ⊆ P.boundaryᶜ :=
    fun _ hy hy' => Set.disjoint_left.mp hdis hy (hPB hy')
  have hinside : PathTrace δ ⊆ boundedComplementInterior P := by
    intro x hx
    have hxc := (isPreconnected_pathTrace δ).subset_connectedComponentIn hvTrace htrace hx
    exact ⟨htrace hx, connectedComponentIn_eq hxc ▸ hvI.2⟩
  refine ⟨γ, C, ?_, hγ, hhγ⟩
  exact fun _ hx => mem_interior_of_bounded_component_of_inside_trace P
    (agreementCircuitPolygon_isSimple C.1) hinside (isPreconnected_pathTrace γ) hPB
    (disjoint_left.mp hdis.symm) hx

/-- The higher contour lies strictly inside the lower contour when both
are constructed from superlevel components of the same odd seed. -/
theorem exactLevelCircuit_strictly_nested_of_superlevel
    {h : Lattice → ℤ} {k l : ℤ} (hkl : k < l) {seed : Lattice}
    {γ δ : List Lattice} (C : ExactLevelAgreementCircuit h k γ)
    (D : ExactLevelAgreementCircuit h l δ)
    (hC : ∀ v ∈ oddSuperlevelComponent h k seed,
      Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon C.1))
    (hD : ∀ u ∈ δ, ∃ v ∈ oddSuperlevelComponent h l seed, Adjacent u v) :
    boundedComplementInterior (agreementCircuitPolygon D.1) ⊂
      boundedComplementInterior (agreementCircuitPolygon C.1) := by
  let P := agreementCircuitPolygon C.1
  let Q := agreementCircuitPolygon D.1
  have hvertex (u : Lattice) (hu : u ∈ δ) :
      Pick.toReal u ∈ boundedComplementInterior P := by
    obtain ⟨v, hv, huv⟩ := hD u hu
    have hvI := hC v (oddSuperlevelComponent_antitone h seed hkl.le hv)
    by_contra huI
    have huγ := mem_circuit_of_adjacent_inside_outside C.1 (adjacent_symm huv) hvI huI
    exact hkl.ne ((C.2 u huγ).symm.trans (D.2 u hu))
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil δ (nonempty_of_signedAgreementCircuit D.1)
  have huQ := toReal_mem_agreementCircuitPolygon_boundary_of_mem D.1 hu
  have hPB := SquareIce.PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace C.1
  have hQB := SquareIce.PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace D.1
  have hd := disjoint_pathTrace_exactLevelAgreementCircuit_of_ne hkl.ne C D
  have hoff : PathTrace δ ⊆ P.boundaryᶜ := fun _ hp hp' =>
    disjoint_left.mp hd.symm hp (hPB hp')
  have hinside : PathTrace δ ⊆ boundedComplementInterior P := by
    intro p hp
    have hpc := (isPreconnected_pathTrace δ).subset_connectedComponentIn (hQB huQ) hoff hp
    exact ⟨hoff hp, connectedComponentIn_eq hpc ▸ (hvertex u hu).2⟩
  refine ⟨?_, fun hr => (hr (hvertex u hu)).1 huQ⟩
  intro z hz
  apply mem_interior_of_bounded_component_of_inside_trace P
    (agreementCircuitPolygon_isSimple C.1) hinside (isPreconnected_pathTrace γ)
    hPB (disjoint_left.mp hd)
  exact hz.2.subset (connectedComponentIn_mono z (compl_subset_compl.mpr hQB))

/-- Increasing height gives strictly smaller interiors in the family. -/
def IntermediateLevelCircuitFamily.StrictlyNested
    {h : Lattice → ℤ} {seed : Lattice} {r R : ℕ}
    (F : IntermediateLevelCircuitFamily h seed r R) : Prop :=
  ∀ ⦃i j : Fin 44⦄, i < j →
    boundedComplementInterior (agreementCircuitPolygon (F.exactLevel j).1) ⊂
      boundedComplementInterior (agreementCircuitPolygon (F.exactLevel i).1)

/-- The first two levels are a positive circuit followed by a negative
circuit inside it. -/
def IntermediateLevelCircuitFamily.toNestedAlternatingCircuits
    {h : Lattice → ℤ} {seed : Lattice} {r R : ℕ}
    (F : IntermediateLevelCircuitFamily h seed r R) (hF : F.StrictlyNested) :
    JordanNestedAlternatingCircuits h seed r R where
  outer := F.circuit 0
  inner := F.circuit 1
  outer_ann := F.annulus 0
  inner_ann := F.annulus 1
  outer_signed := F.positive_of_even_index 0 (j := 0) (by decide)
  inner_signed := F.negative_of_odd_index 1 (j := 0) (by decide)
  inner_inside := F.surrounds 1
  nested := (hF (show (0 : Fin 44) < 1 by decide)).1

end SquareIce.DKKLMIntermediateLevelGeometry
