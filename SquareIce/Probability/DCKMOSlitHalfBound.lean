import SquareIce.Probability.DCKMOSlitDomainComparison

/-!
# The comparison probability in the reflected slit domain

We compare the low crossing with its counterpart in the reflected
domain. A walk from the stopped path to the opposite bottom segment
excludes the high crossing from the central slit. The three
comparisons are those in DCKMO Lemma 3.5 (DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinkaPlanarFKG SquareIce.DCKMOQuadParity SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private def belowStripFace (x : Lattice) : Lattice := (x.1, x.2 - 1)

private theorem belowStripFace_adj (x : Lattice) : latticeGraph.Adj (belowStripFace x) x :=
  Or.inr (Or.inr (Or.inl (Prod.ext rfl (by change x.2 = x.2 - 1 + 1; omega))))

/-- The bottom-to-bottom separation also applies to crossings which
return to their starting row. Extend both walks down by one row before
applying the separation result. -/
theorem stripCrossing_intersects_bottomWalk_of_rows {a b u v : Lattice}
    (p : latticeGraph.Walk a b) (hab : a.2 < b.2)
    (hP : ∀ x ∈ p.support, a.2 ≤ x.2)
    (q : latticeGraph.Walk u v) (hu : u.2 = a.2) (hv : v.2 = a.2)
    (huv : u.1 < a.1 ∧ a.1 < v.1)
    (hQ : ∀ x ∈ q.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2) :
    ∃ x ∈ p.support, x ∈ q.support := by
  classical
  let P := Walk.cons (belowStripFace_adj a) p.bypass
  let Q := Walk.cons (belowStripFace_adj u) (q.concat (belowStripFace_adj v).symm)
  have ha' : (belowStripFace a).2 = a.2 - 1 := rfl
  have hP' (x : Lattice) (hx : x ∈ P.support) : x = belowStripFace a ∨ x ∈ p.support :=
    (List.mem_cons.mp hx).imp_right (fun h => p.support_bypass_subset_support h)
  have hQ' (x : Lattice) (hx : x ∈ Q.support) :
      x = belowStripFace u ∨ x ∈ q.support ∨ x = belowStripFace v := by
    simp only [Q, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hx
    exact hx
  have hp : P.IsPath := by
    apply Walk.IsPath.mk'
    refine List.nodup_cons.mpr ⟨?_, p.bypass_isPath.support_nodup⟩
    intro h
    have hp := hP _ (p.support_bypass_subset_support h)
    omega
  have hPL (x : Lattice) (hx : x ∈ P.support) : (belowStripFace a).2 ≤ x.2 := by
    rcases hP' x hx with rfl | hx
    · exact le_rfl
    · have := hP x hx
      omega
  have hPC (x : Lattice) (hx : x ∈ P.support) (hy : x.2 = (belowStripFace a).2) :
      x = belowStripFace a := by
    rcases hP' x hx with h | hx
    · exact h
    · have := hP x hx
      omega
  have hQR (x : Lattice) (hx : x ∈ Q.support) : (belowStripFace a).2 ≤ x.2 ∧ x.2 ≤ b.2 := by
    rcases hQ' x hx with rfl | hx | rfl
    · change a.2 - 1 ≤ u.2 - 1 ∧ u.2 - 1 ≤ b.2
      omega
    · have := hQ x hx
      omega
    · change a.2 - 1 ≤ v.2 - 1 ∧ v.2 - 1 ≤ b.2
      omega
  obtain ⟨x, hx, hy⟩ := stripCrossing_intersects_bottomWalk P hp (by omega) hPL hPC Q
    (by change u.2 - 1 = a.2 - 1; omega) (by change v.2 - 1 = a.2 - 1; omega) huv hQR
  rcases hP' x hx with rfl | hx
  · rcases hQ' _ hy with h | h | h
    · have he := congrArg Prod.fst h
      change a.1 = u.1 at he
      omega
    · have hp := hQ _ h
      omega
    · have he := congrArg Prod.fst h
      change a.1 = v.1 at he
      omega
  · rcases hQ' _ hy with rfl | hy | rfl
    · have hp := hP _ hx
      change a.2 ≤ u.2 - 1 at hp
      omega
    · exact ⟨x, hx, hy⟩
    · have hp := hP _ hx
      change a.2 ≤ v.2 - 1 at hp
      omega


/-- The outer law gives the low crossing of the reflected region
probability at least one half after the two-unit loss of the pulling
comparison. The two comparison arcs have height at most one on the
common boundary. -/
theorem reflectedSlit_outer_low_probability_ge_half {a b : Lattice} {m K t : ℤ}
    (p : latticeGraph.Walk a b) (ha : a.1 < m) (hb : b.1 = m)
    (hp : p.IsPath) (hbot : ∀ x ∈ p.support, x.2 = a.2 → x = a)
    (hleft : ∀ x ∈ p.support, x ≠ b → x.1 < m)
    {V W : Set Lattice} (hV : V = latticeCycleInterior (reflectedSlitCycle p ha.le hb)) (hVW : V ⊆ W)
    [Fintype (generatedFaceDomain V)] [Fintype (generatedFaceDomain W)]
    (X : NonnegativeExactBoundary (generatedFaceDomain W)) [Admissible X.data]
    (hXB : X.B = generatedFaceBoundary W) (hKe : Even K) (hK : 1 ≤ K)
    (hcap : ∀ x ∈ X.B, X.ξ x ≤ K) (ht : t < K) (hmargin : K + 1 ≤ 2 * (t - 2))
    (hcommon : ∀ x : generatedFaceDomain V,
      (x.1 ∈ p.support ∨ x.1.2 = a.2 ∧ m ≤ x.1.1 ∧ x.1.1 ≤ 2 * m - a.1) →
      Set.inclusion (generatedFaceDomain_mono hVW) x ∈ X.B ∧
        X.ξ (Set.inclusion (generatedFaceDomain_mono hVW) x) ≤ 1) :
    let D := generatedFaceDomain V
    let E := generatedFaceDomain W
    let i := Set.inclusion (generatedFaceDomain_mono hVW)
    let A : Set D := {x | x.1 ∈ p.support}
    let B : Set D := {x | x.1.2 = a.2 ∧ m ≤ x.1.1 ∧ x.1.1 ≤ 2 * m - a.1}
    (1 / 2 : ℝ) ≤ (planarSignedUniformMeasure X.data).real
      {g | Crossing (i '' (Set.univ : Set D)) (i '' A) (i '' B)
        (planarGraph E).Adj (fun u => g.1.1 u ≤ t)} := by
  subst V
  intro D E i A B
  let V := latticeCycleInterior (reflectedSlitCycle p ha.le hb)
  let _ : Fintype V := (latticeCycleInterior_finite (reflectedSlitCycle p ha.le hb)).fintype
  obtain ⟨Y, hY, hYB, hYcap, hYagree, hpull⟩ :=
    exists_slit_pulled_low_comparison hVW X hXB hKe hK hcap
  let _ : Admissible Y.data := hY
  have hsmall (x : D) (hx : x ∈ A ∪ B) : Y.ξ x ≤ 1 := by
    obtain ⟨hxb, hsmall⟩ := hcommon x hx
    have hu := mem_generatedFaceBoundary_of_outer_boundary hVW x (hXB ▸ hxb)
    exact (hYagree x (hYB.symm ▸ hu) hxb).trans_le hsmall
  let C := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
    (generatedFaceBoundary V) Y.ξ
  let e := generatedFaceExactBoundaryEquivSigned Y hYB
  let _ : Finite C := Finite.of_equiv (SignedHom Y.data) e.symm
  let _ : Nonempty C := Nonempty.map e.symm inferInstance
  have hs : (1 / 2 : ℝ) ≤ finiteUniformMass
      (fun f : C => Crossing Set.univ A B (generatedFaceGraph V).Adj (fun u => f.1 u ≤ t - 2)) :=
    reflectedSlit_one_half_le_low_crossing_of_bounds p ha hb hp hbot hleft hmargin Y.ξ
      (fun x hx => hYcap x (hYB.symm ▸ hx)) hsmall
  have hm := generatedFace_exactBoundary_mass_eq_measureReal Y hYB
    (fun g => Crossing Set.univ A B (generatedFaceGraph V).Adj (fun u => g u ≤ t - 2))
  rw [hm] at hs
  have hmono : {g : SignedHom Y.data | Crossing Set.univ A B (generatedFaceGraph V).Adj
      (fun u => g.1.1 u ≤ t - 2)} ⊆
      {g : SignedHom Y.data | Crossing Set.univ A B (planarGraph D).Adj
        (fun u => g.1.1 u ≤ t - 2)} := by
    rintro g ⟨path, hne, hstart, hend, hpoints, hchain⟩
    exact ⟨path, hne, hstart, hend, hpoints, hchain.imp (fun _ _ hu => hu.1)⟩
  exact hs.trans ((measureReal_mono hmono).trans
    (hpull Set.univ A B t ht (fun u hu => (hcommon u (.inl hu)).1)))


/-- A crossing list on a planar graph gives an ambient lattice walk
with the same endpoints and the same face restrictions. -/
theorem exists_lattice_walk_of_planarCrossing {D : Set Lattice} {S A B : Set D}
    {P : D → Prop} (h : Crossing S A B (planarGraph D).Adj P) :
    ∃ u ∈ A, ∃ v ∈ B, ∃ p : latticeGraph.Walk u.1 v.1,
      ∀ x ∈ p.support, ∃ y : D, y.1 = x ∧ y ∈ S ∧ P y := by
  obtain ⟨path, hne, hu, hv, hpts, hchain⟩ := h
  let w : (planarGraph D).Walk (path.head hne) (path.getLast hne) :=
    Walk.ofSupport path hne hchain
  let f : planarGraph D →g latticeGraph := ⟨Subtype.val, fun h => h⟩
  refine ⟨_, hu, _, hv, w.map f, ?_⟩
  intro x hx
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y, rfl, hpts y ?_⟩
  change y ∈ (Walk.ofSupport path hne hchain).support at hy
  rwa [Walk.support_ofSupport] at hy

/-- Using the low crossing of the reflected region we bound the high
crossing of the central slit in the enlarged domain. High paths may
return to the bottom row before crossing the strip. -/
theorem reflectedSlit_outer_high_probability_le_half {a b : Lattice} {m K t hi N : ℤ}
    (p : latticeGraph.Walk a b) (ha : a.1 < m) (hb : b.1 = m)
    (hp : p.IsPath) (hbot : ∀ x ∈ p.support, x.2 = a.2 → x = a)
    (hleft : ∀ x ∈ p.support, x ≠ b → x.1 < m)
    {V W : Set Lattice} (hV : V = latticeCycleInterior (reflectedSlitCycle p ha.le hb)) (hVW : V ⊆ W)
    [Fintype (generatedFaceDomain V)] [Fintype (generatedFaceDomain W)]
    (X : NonnegativeExactBoundary (generatedFaceDomain W)) [Admissible X.data]
    (hXB : X.B = generatedFaceBoundary W) (hKe : Even K) (hK : 1 ≤ K)
    (hcap : ∀ x ∈ X.B, X.ξ x ≤ K) (ht : t < K) (hmargin : K + 1 ≤ 2 * (t - 2))
    (hcommon : ∀ x : generatedFaceDomain V,
      (x.1 ∈ p.support ∨ x.1.2 = a.2 ∧ m ≤ x.1.1 ∧ x.1.1 ≤ 2 * m - a.1) →
      Set.inclusion (generatedFaceDomain_mono hVW) x ∈ X.B ∧
        X.ξ (Set.inclusion (generatedFaceDomain_mono hVW) x) ≤ 1)
    (hrows : ∀ x ∈ generatedFaceDomain W, a.2 ≤ x.2 ∧ x.2 ≤ N) (hN : a.2 < N)
    (hlo : 1 ≤ t) (hhi : t < hi)
    (S A B : Set (generatedFaceDomain W))
    (hA : ∀ u ∈ A, u.1.2 = a.2 ∧ a.1 < u.1.1 ∧ u.1.1 < m)
    (hB : ∀ v ∈ B, v.1.2 = N) :
    (planarSignedUniformMeasure X.data).real
      (posCrossingEvent S A B (planarGraph (generatedFaceDomain W)).Adj
        (fun (f : SignedHom X.data) x => f.1.1 x) hi) ≤ 1 / 2 := by
  classical
  subst V
  let V := latticeCycleInterior (reflectedSlitCycle p ha.le hb)
  let D := generatedFaceDomain V
  let E := generatedFaceDomain W
  let i := Set.inclusion (generatedFaceDomain_mono hVW)
  let A' : Set D := {x | x.1 ∈ p.support}
  let B' : Set D := {x | x.1.2 = a.2 ∧ m ≤ x.1.1 ∧ x.1.1 ≤ 2 * m - a.1}
  let H := posCrossingEvent S A B (planarGraph E).Adj (fun (f : SignedHom X.data) x => f.1.1 x) hi
  let L := {g : SignedHom X.data | Crossing (i '' (Set.univ : Set D)) (i '' A') (i '' B')
      (planarGraph E).Adj (fun u => g.1.1 u ≤ t)}
  let μ := planarSignedUniformMeasure X.data
  have hL : (1 / 2 : ℝ) ≤ μ.real L :=
    reflectedSlit_outer_low_probability_ge_half p ha hb hp hbot hleft rfl hVW X hXB hKe hK
      hcap ht hmargin hcommon
  let δ := reflectedSlitCycle p ha.le hb
  have hδ := reflectedSlitCycle_isCycle p ha hb hp hbot hleft
  let _ : Fintype V := (latticeCycleInterior_finite δ).fintype
  have hmemP (x : Lattice) (hx : x ∈ p.support) : x ∈ D := by
    have hxδ : x ∈ δ.support := (Walk.mem_support_append_iff _ _).mpr (Or.inl hx)
    obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hδ.not_nil).mp hxδ
    have he' : e ∈ ambientGeneratedFaceBoundaryEdges V := by
      rw [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hδ.isTrail]
      exact List.mem_toFinset.mpr he
    exact mem_generatedFaceDomain_of_ambient_boundary he' hxe
  have hd : H ⊆ Lᶜ := by
    intro g hgH hgL
    obtain ⟨u, hu, v, hv, q, hq⟩ := exists_lattice_walk_of_planarCrossing (show
      Crossing S A B (planarGraph E).Adj (fun x => hi ≤ g.1.1 x) from hgH)
    obtain ⟨x₀, hx₀, y₀, hy₀, w, hw⟩ := exists_lattice_walk_of_planarCrossing (show
      Crossing (i '' (Set.univ : Set D)) (i '' A') (i '' B') (planarGraph E).Adj
        (fun x => g.1.1 x ≤ t) from hgL)
    obtain ⟨x', hx', ex⟩ := hx₀
    obtain ⟨y', hy', ey⟩ := hy₀
    have hxP : x₀.1 ∈ p.support := (congrArg Subtype.val ex) ▸ hx'
    have hyR : y₀.1.2 = a.2 ∧ m ≤ y₀.1.1 ∧ y₀.1.1 ≤ 2 * m - a.1 :=
      (congrArg Subtype.val ey) ▸ hy'
    let pre := p.takeUntil x₀.1 hxP
    let r := pre.append w
    have hu₀ := hA u hu
    have hv₀ := hB v hv
    have hqrow (x : Lattice) (hx : x ∈ q.support) : u.1.2 ≤ x.2 := by
      obtain ⟨j, rfl, _, _⟩ := hq x hx
      exact hu₀.1.symm ▸ (hrows _ j.2).1
    have hr (x : Lattice) (hx : x ∈ r.support) :
        ∃ z : E, z.1 = x ∧ a.2 ≤ x.2 ∧ x.2 ≤ N ∧ g.1.1 z ≤ t := by
      rcases (Walk.mem_support_append_iff pre w).mp hx with hx | hx
      · have hxp := p.support_takeUntil_subset_support hxP hx
        let z : D := ⟨x, hmemP x hxp⟩
        have hc := hcommon z (Or.inl hxp)
        have hh := (X.signedCondition_data_iff g.1).mp g.2 (i z) hc.1
        exact ⟨i z, rfl, (hrows x (i z).2).1, (hrows x (i z).2).2, hh.trans_le (hc.2.trans hlo)⟩
      · obtain ⟨z, rfl, _, h⟩ := hw x hx
        exact ⟨z, rfl, (hrows _ z.2).1, (hrows _ z.2).2, h⟩
    obtain ⟨z, hzq, hzr⟩ := stripCrossing_intersects_bottomWalk_of_rows q
      (by omega) hqrow r hu₀.1.symm (hyR.1.trans hu₀.1.symm)
      ⟨hu₀.2.1, hu₀.2.2.trans_le hyR.2.1⟩ (fun x hx => by
        obtain ⟨_, _, h₁, h₂, _⟩ := hr x hx
        exact ⟨hu₀.1.symm ▸ h₁, hv₀.symm ▸ h₂⟩)
    obtain ⟨j, hj, _, hhigh⟩ := hq z hzq
    obtain ⟨j', hj', _, _, hlow⟩ := hr z hzr
    have he : j = j' := Subtype.ext (hj.trans hj'.symm)
    exact (not_le_of_gt hhi) (hhigh.trans (he.symm ▸ hlow))
  calc
    μ.real H ≤ μ.real Lᶜ := measureReal_mono hd
    _ = 1 - μ.real L := by rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    _ ≤ 1 / 2 := by linarith

end SquareIce.RaySpinka.DCKMOBoundaryPushing
