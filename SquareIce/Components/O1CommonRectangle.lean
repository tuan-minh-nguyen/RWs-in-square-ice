import SquareIce.TorusLimit.O1PhysicalBandAssembly
import SquareIce.Components.ActualCircuitAnnulusContactAssembly
import SquareIce.TorusLimit.PolarGeometry

set_option warningAsError true

/-! # A common rectangle for nested component crossings

Using the innermost component and the lattice dual fills, we find one
rectangle crossed by the exterior circuits of all components in the band. -/

open scoped BigOperators ENNReal
open Set Classical MeasureTheory Filter
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.Analysis.O2NativeCelwideTwoCircuit
open SquareIce.OrderedRectangleCrossings

namespace SquareIce.TorusLimit.O1PhysicalNesting

noncomputable section

/-- A component contained in a box has its entire dual fill in the
same box, even when the centre is not a representative of the component.
Use the already proved exterior geometry with this centre. -/
theorem physical_fill_subset_box {h : Lattice → ℤ} (C : Comp h)
    (x : Lattice) (R : ℕ)
    (hsub : C.1 ⊆ (centeredFaceBox x R : Set Lattice)) :
    C.fill ⊆ (centeredFaceBox x R : Set Lattice) := by
  have hc : complementComponent h C.representative ⊆
      (centeredFaceBox x R : Set Lattice) := by
    rw [C.complementComponent_representative]
    exact hsub
  let G : ExteriorGeometry
      (componentForm 1 (evenSpin h) (complementComponent h C.representative)) :=
    centeredExteriorGeometry (seed := x) (R := R)
      (centeredContained_of_subset_centeredFaceBox hc)
  exact dualFill_subset_exteriorGeometry C.finite_complementComponent_representative G

/-- The exact physical radius, not a bound on seed displacement. -/
theorem physical_radius_le_of_component_subset_box {ω : Environment}
    (C : Comp (normalizedHeight ω)) (x : Lattice) (R : ℕ)
    (hsub : C.1 ⊆ (centeredFaceBox x R : Set Lattice)) :
    dualRadius (normalizedHeight ω) C.representative
        C.finite_complementComponent_representative ≤ 1+2*(R : ℝ) := by
  let i : OddFaceIndex := ⟨C.representative,C.2.2.choose_spec.1⟩
  exact dualRadius_le_one_add_two_mul_of_dualFill_subset_centeredFaceBox i
    C.finite_complementComponent_representative (physical_fill_subset_box C x R hsub)

/-- The innermost component has a vertex outside the box of radius `2n`
when its dual radius exceeds `t - 2`. -/
theorem physical_exists_far_vertex_of_radius_bound {ω : Environment}
    (C : Comp (normalizedHeight ω)) (x : Lattice) {t : ℝ} (ht : 32≤t)
    (hr : t - 2 < dualRadius (normalizedHeight ω) C.representative
        C.finite_complementComponent_representative) :
    ∃ v∈C.1, v∉centeredFaceBox x (2*crossingN t) := by
  classical
  by_contra hn
  have hsub : C.1 ⊆ (centeredFaceBox x (2*crossingN t) : Set Lattice) := by
    intro v hv
    by_contra hvout
    exact hn ⟨v,hv,hvout⟩
  have hbound := physical_radius_le_of_component_subset_box C x _ hsub
  push_cast at hbound
  have hn := cast_crossingN_le (show 0≤t by linarith)
  linarith

theorem physical_exists_far_vertex {ω : Environment}
    (C : Comp (normalizedHeight ω)) (x : Lattice) {t : ℝ} (ht : 32≤t)
    (hr : t < dualRadius (normalizedHeight ω) C.representative
        C.finite_complementComponent_representative) :
    ∃ v∈C.1, v∉centeredFaceBox x (2*crossingN t) :=
  physical_exists_far_vertex_of_radius_bound C x ht (by linarith)

/-- Every vertex of the actual exterior circuit is adjacent to a face
of its component. Since both the observation face and that component
face belong to the fill, the exterior vertex lies at distance <=2t. -/
theorem physical_exterior_dist_le {h : Lattice → ℤ}
    {C : Comp h} (E : NativeExteriorEnclosure C) {x a : Lattice} {t : ℝ}
    (hx : C.potential x≠0)
    (hr : dualRadius h C.representative C.finite_complementComponent_representative≤2*t)
    (ha : a∈E.walk.support) :
    lInfinityDist a x≤2*t := by
  obtain ⟨v,hv,hav⟩ := exterior_vertex_adjacent E ha
  have hvc : v∈complementComponent h C.representative := by
    rwa [C.complementComponent_representative]
  have hvfill := complementComponent_subset_dualFill C.2.2.choose_spec.1
    C.finite_complementComponent_representative hvc
  have hxfill := mem_dualFill_of_componentPotential_ne_zero
    C.finite_complementComponent_representative hx
  have hdist := dist_le_dualRadius_sub_one C.finite_complementComponent_representative
    hxfill hvfill
  have hav' : dist (integerToPlane a) (integerToPlane v)≤1 := by
    rw [dist_integerToPlane,lInfinityDist,max_le_iff]
    have h1 : |a.1-v.1|≤(1 : ℤ) := by
      rw [abs_le]
      rw [adjacent_iff_coords] at hav
      rcases hav with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> omega
    have h2 : |a.2-v.2|≤(1 : ℤ) := by
      rw [abs_le]
      rw [adjacent_iff_coords] at hav
      rcases hav with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> omega
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  rw [← dist_integerToPlane]
  exact (dist_triangle _ (integerToPlane v) _).trans (by linarith)

/-- The factor 24n in the literal four rectangles is sufficient.
The assertion holds on the entire actual exterior circuit. -/
theorem physical_exterior_order_bound {h : Lattice → ℤ}
    {C : Comp h} (E : NativeExteriorEnclosure C) {x a : Lattice} {t : ℝ}
    (ht : 32≤t) (hx : C.potential x≠0)
    (hr : dualRadius h C.representative C.finite_complementComponent_representative≤2*t)
    (ha : a∈E.walk.support) (d : Fin 4) :
    -(24*(crossingN t : ℤ))≤crossingOrder d (a-x) ∧
      crossingOrder d (a-x)≤24*(crossingN t : ℤ) := by
  have hd := physical_exterior_dist_le E hx hr ha
  have hb := hd.trans (two_t_le_twentyFour_crossingN ht)
  rw [lInfinityDist,max_le_iff] at hb
  have h1 : |a.1-x.1|≤24*(crossingN t : ℤ) := by exact_mod_cast hb.1
  have h2 : |a.2-x.2|≤24*(crossingN t : ℤ) := by exact_mod_cast hb.2
  rw [abs_le] at h1 h2
  fin_cases d <;> simp [crossingOrder] <;> omega

/-- Two points bracket a rectangle in its published traversal direction.
In the north and west rectangles the traversal starts on the far side.
We do not reverse the published order convention. -/
def Brackets (x z : Lattice) (n : ℕ) (d : Fin 4) : Prop :=
  (crossingProgress d (x-x)≤crossingStart n d ∧
    crossingStart n d+(n : ℤ)≤crossingProgress d (z-x)) ∨
  (crossingProgress d (z-x)≤crossingStart n d ∧
    crossingStart n d+(n : ℤ)≤crossingProgress d (x-x))

theorem exists_bracket_direction {x z : Lattice} {n : ℕ}
    (hz : z∉centeredFaceBox x (2*n)) :
    ∃ d : Fin 4, Brackets x z n d := by
  rw [mem_centeredFaceBox] at hz
  by_cases he : 2*(n : ℤ)<z.1-x.1
  · refine ⟨0,Or.inl ?_⟩
    simp [crossingProgress,crossingStart] ; omega
  by_cases hw : z.1-x.1 < -(2*(n : ℤ))
  · refine ⟨2,Or.inr ?_⟩
    simp [crossingProgress,crossingStart] ; omega
  by_cases hn : 2*(n : ℤ)<z.2-x.2
  · refine ⟨1,Or.inr ?_⟩
    simp [crossingProgress,crossingStart] ; omega
  by_cases hs : z.2-x.2 < -(2*(n : ℤ))
  · refine ⟨3,Or.inl ?_⟩
    simp [crossingProgress,crossingStart] ; omega
  exfalso
  apply hz
  push_cast
  omega

/-- An interior point with progress <=a forces a circuit vertex
with progress <=a, by the vanishing of winding in the opposite half-plane. -/
theorem exists_progress_le_of_inside
    {h : Lattice → ℤ} {sign : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h sign γ) {x z : Lattice}
    (hz : Pick.toReal z∈boundedComplementInterior (agreementCircuitPolygon C))
    (d : Fin 4) (a : ℤ) (ha : crossingProgress d (z-x)≤a) :
    ∃ v∈γ, crossingProgress d (v-x)≤a := by
  classical
  let _ : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast]
    have := C.2.2.2
    omega⟩
  have hw := ((mem_boundedComplementInterior_iff_winding _
    (agreementCircuitPolygon_isSimple C) _).mp hz).2
  by_contra hno
  have hp (i : ZMod (agreementCircuitPolygon C).n) :
      crossingProgress d (z-x) <
        crossingProgress d ((agreementCircuitPolygon C).vert i-x) := by
    have hi : ¬ crossingProgress d ((agreementCircuitPolygon C).vert i-x)≤a :=
      fun h => hno ⟨_,agreementCircuitPolygon_vert_mem' C i,h⟩
    omega
  apply hw
  fin_cases d
  · apply Pick.winding_eq_zero_of_left
    intro i
    have hi := hp i
    simp [crossingProgress] at hi
    change (z.1 : ℝ) < (((agreementCircuitPolygon C).vert i).1 : ℝ)
    exact_mod_cast (show z.1<((agreementCircuitPolygon C).vert i).1 by omega)
  · apply Pick.winding_eq_zero_of_above
    intro i
    have hi := hp i
    simp [crossingProgress] at hi
    change (((agreementCircuitPolygon C).vert i).2 : ℝ) ≤ (z.2 : ℝ)
    exact_mod_cast (show ((agreementCircuitPolygon C).vert i).2≤z.2 by omega)
  · apply Pick.winding_eq_zero_of_left
    intro i
    have hi := hp i
    simp [crossingProgress] at hi
    change (z.1 : ℝ) < (((agreementCircuitPolygon C).vert i).1 : ℝ)
    exact_mod_cast (show z.1<((agreementCircuitPolygon C).vert i).1 by omega)
  · apply Pick.winding_eq_zero_of_above
    intro i
    have hi := hp i
    simp [crossingProgress] at hi
    change (((agreementCircuitPolygon C).vert i).2 : ℝ) ≤ (z.2 : ℝ)
    exact_mod_cast (show ((agreementCircuitPolygon C).vert i).2≤z.2 by omega)

/-- The other end of the same progress interval. -/
theorem exists_progress_ge_of_inside
    {h : Lattice → ℤ} {sign : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h sign γ) {x z : Lattice}
    (hz : Pick.toReal z∈boundedComplementInterior (agreementCircuitPolygon C))
    (d : Fin 4) (a : ℤ) (ha : a≤crossingProgress d (z-x)) :
    ∃ v∈γ, a≤crossingProgress d (v-x) := by
  classical
  let _ : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast]
    have := C.2.2.2
    omega⟩
  have hw := ((mem_boundedComplementInterior_iff_winding _
    (agreementCircuitPolygon_isSimple C) _).mp hz).2
  by_contra hno
  have hp (i : ZMod (agreementCircuitPolygon C).n) :
      crossingProgress d ((agreementCircuitPolygon C).vert i-x) <
        crossingProgress d (z-x) := by
    have hi : ¬ a≤crossingProgress d ((agreementCircuitPolygon C).vert i-x) :=
      fun h => hno ⟨_,agreementCircuitPolygon_vert_mem' C i,h⟩
    omega
  apply hw
  fin_cases d
  · apply Pick.winding_eq_zero_of_right
    intro i
    have hi := hp i
    simp [crossingProgress] at hi
    change (((agreementCircuitPolygon C).vert i).1 : ℝ) < (z.1 : ℝ)
    exact_mod_cast (show ((agreementCircuitPolygon C).vert i).1<z.1 by omega)
  · apply Pick.winding_eq_zero_of_below
    intro i
    have hi := hp i
    simp [crossingProgress] at hi
    change (z.2 : ℝ) < (((agreementCircuitPolygon C).vert i).2 : ℝ)
    exact_mod_cast (show z.2<((agreementCircuitPolygon C).vert i).2 by omega)
  · apply Pick.winding_eq_zero_of_right
    intro i
    have hi := hp i
    simp [crossingProgress] at hi
    change (((agreementCircuitPolygon C).vert i).1 : ℝ) < (z.1 : ℝ)
    exact_mod_cast (show ((agreementCircuitPolygon C).vert i).1<z.1 by omega)
  · apply Pick.winding_eq_zero_of_below
    intro i
    have hi := hp i
    simp [crossingProgress] at hi
    change (z.2 : ℝ) < (((agreementCircuitPolygon C).vert i).2 : ℝ)
    exact_mod_cast (show z.2<((agreementCircuitPolygon C).vert i).2 by omega)

/-- Both rectangle sides are bracketed by actual circuit vertices. -/
theorem physical_bracket_vertices
    {h : Lattice → ℤ} {C : Comp h} (E : NativeExteriorEnclosure C)
    {x z : Lattice} {n : ℕ} {d : Fin 4}
    (hx : Pick.toReal x∈boundedComplementInterior (agreementCircuitPolygon E.signedCircuit))
    (hz : Pick.toReal z∈boundedComplementInterior (agreementCircuitPolygon E.signedCircuit))
    (hb : Brackets x z n d) :
    (∃ a∈E.walk.support,crossingProgress d (a-x)≤crossingStart n d) ∧
      (∃ a∈E.walk.support,crossingStart n d+(n : ℤ)≤crossingProgress d (a-x)) := by
  rcases hb with hb|hb
  · exact ⟨exists_progress_le_of_inside E.signedCircuit hx d _ hb.1,
      exists_progress_ge_of_inside E.signedCircuit hz d _ hb.2⟩
  · exact ⟨exists_progress_le_of_inside E.signedCircuit hz d _ hb.1,
      exists_progress_ge_of_inside E.signedCircuit hx d _ hb.2⟩

/-- One common direction for a finite nonempty same-scale physical family,
obtained from its actual innermost component. Every circuit has the
necessary extreme vertices and full transverse containment. -/
theorem physical_common_rectangle_of_radius_bounds
    {ω : Environment} (E : ∀ C : Comp (normalizedHeight ω),NativeExteriorEnclosure C)
    (N : DKKLMInput (physicalGeometry E)) (x : Lattice) {t : ℝ} (ht : 32≤t)
    (s : Finset (Comp (normalizedHeight ω))) (hne : s.Nonempty)
    (hs : (physicalGeometry E).FiniteActiveAt s x)
    (hscale : ∀ C∈s,t - 2<(physicalGeometry E).radius C ∧
      (physicalGeometry E).radius C≤2*t) :
    ∃ d : Fin 4, ∀ C∈s,
      (∃ a∈(E C).walk.support,crossingProgress d (a-x)≤crossingStart (crossingN t) d) ∧
      (∃ a∈(E C).walk.support,crossingStart (crossingN t) d+(crossingN t : ℤ)≤
        crossingProgress d (a-x)) ∧
      (∀ a∈(E C).walk.support,
        -(24*(crossingN t : ℤ))≤crossingOrder d (a-x) ∧
          crossingOrder d (a-x)≤24*(crossingN t : ℤ)) := by
  classical
  let G := physicalGeometry E
  let _ := G.intervalLinearOrder N x s hs
  let i : s := (G.intervalEnumeration N x s hs) ⟨0,by
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr hne⟩
  have hi : ∀ c : s,G.interior i.1⊆G.interior c.1 := by
    intro c
    have hle : i≤c := by
      rw [← (G.intervalEnumeration N x s hs).apply_symm_apply c]
      apply (G.intervalEnumeration N x s hs).monotone
      exact Nat.zero_le _
    exact hle
  obtain ⟨z,hz,hfar⟩ :=
    physical_exists_far_vertex_of_radius_bound i.1 x ht (hscale i.1 i.2).1
  obtain ⟨d,hd⟩ := exists_bracket_direction hfar
  have hzin : Pick.toReal z∈G.interior i.1 :=
    (E i.1).mem_interior_of_mem_component hz
  refine ⟨d,?_⟩
  intro C hC
  have hx := hs ⟨C,hC⟩
  have hz' : Pick.toReal z∈G.interior C := hi ⟨C,hC⟩ hzin
  obtain ⟨ha,hb⟩ := physical_bracket_vertices (E C)
    ((E C).mem_interior_of_potential_ne_zero hx) hz' hd
  exact ⟨ha,hb,fun a ha => physical_exterior_order_bound (E C) ht hx
    (hscale C hC).2 ha d⟩

/-- One common rectangle for the dual-radius band `(t, 2 * t]`. -/
theorem physical_common_rectangle
    {ω : Environment} (E : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
    (N : DKKLMInput (physicalGeometry E)) (x : Lattice) {t : ℝ} (ht : 32 ≤ t)
    (s : Finset (Comp (normalizedHeight ω))) (hne : s.Nonempty)
    (hs : (physicalGeometry E).FiniteActiveAt s x)
    (hscale : ∀ C ∈ s, t < (physicalGeometry E).radius C ∧
      (physicalGeometry E).radius C ≤ 2 * t) :
    ∃ d : Fin 4, ∀ C ∈ s,
      (∃ a ∈ (E C).walk.support, crossingProgress d (a - x) ≤ crossingStart (crossingN t) d) ∧
      (∃ a ∈ (E C).walk.support, crossingStart (crossingN t) d + (crossingN t : ℤ) ≤
        crossingProgress d (a - x)) ∧
      (∀ a ∈ (E C).walk.support,
        -(24 * (crossingN t : ℤ)) ≤ crossingOrder d (a - x) ∧
          crossingOrder d (a - x) ≤ 24 * (crossingN t : ℤ)) := by
  apply physical_common_rectangle_of_radius_bounds E N x ht s hne hs
  intro C hC
  obtain ⟨hlo, hup⟩ := hscale C hC
  exact ⟨by linarith, hup⟩

end
end SquareIce.TorusLimit.O1PhysicalNesting
