import SquareIce.SixVertex.Cylinder.ClusterRevelation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Components of the exterior-conditioned cylinder

We restrict the exterior-conditioned height ensemble to the connected
components of the unrevealed faces. Any family of separately realized
restrictions gives a valid height when joined to the fixed exterior.
This proves the product decomposition of the uniform ensemble.
-/

set_option autoImplicit false
set_option warningAsError true

open Finset
open SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

open scoped Classical

noncomputable section
variable {N m k : ℕ}

/-- The graph of unrevealed faces with edges between faces sharing a side. -/
def cylinderFaceGraph (D : Finset (Fin (N + 1) × Fin (m + 1))) : SimpleGraph D where
  Adj u v := u ≠ v ∧ CylinderFaceAdjacent u.1 v.1
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, cylinderFaceAdjacent_symm h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

theorem cylinderFaceGraph_component_eq_of_adjacent
    {D : Finset (Fin (N + 1) × Fin (m + 1))} {u v : D} (h : CylinderFaceAdjacent u.1 v.1) :
    (cylinderFaceGraph D).connectedComponentMk u = (cylinderFaceGraph D).connectedComponentMk v := by
  by_cases hu : u = v
  · rw [hu]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (G := cylinderFaceGraph D) ⟨hu, h⟩

/-- All restrictions of the actual exterior-conditioned ensemble to one
connected component of the unrevealed faces. -/
def cylinderComponentHeights (N m k : ℕ) (a : ℤ) (D : Finset (Fin (N + 1) × Fin (m + 1)))
    (ξ : Fin (N + 1) → Fin (m + 1) → ℤ) (c : (cylinderFaceGraph D).ConnectedComponent) :
    Finset (c.supp → ℤ) :=
  (conditionedCylinderHeights N m k a D ξ).image fun f v => f v.1.1.1 v.1.1.2


/-- A component restriction is admissible exactly when it has unit increments
on its edges and to the fixed exterior, and keeps the anchor if present. -/
theorem mem_cylinderComponentHeights_iff (hhalf : 2 * k = N + 1)
    (a : ℤ) (D : Finset (Fin (N + 1) × Fin (m + 1)))
    {ξ : Fin (N + 1) → Fin (m + 1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k a)
    (c : (cylinderFaceGraph D).ConnectedComponent) (g : c.supp → ℤ) :
    g ∈ cylinderComponentHeights N m k a D ξ c ↔
      (∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 → |g u - g v| = 1) ∧
      (∀ (u : c.supp) (v : Fin (N + 1) × Fin (m + 1)), v ∉ D →
        CylinderFaceAdjacent u.1.1 v → |g u - ξ v.1 v.2| = 1) ∧
      (∀ u : c.supp, u.1.1 = (0, 0) → g u = a) := by
  constructor
  · intro hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hF, hfix⟩ := Finset.mem_filter.mp hf
    have hvalid := (mem_cylinderHeightFinset_iff hhalf a).mp hF
    refine ⟨fun u v h => cylinderHeight_adjacent_unit hvalid.2 h, ?_, ?_⟩
    · intro u v hv h
      rw [← hfix v hv]
      exact cylinderHeight_adjacent_unit hvalid.2 h
    · intro u hu
      dsimp only
      rw [hu]
      exact hvalid.1
  · rintro ⟨hinside, hedge, hroot⟩
    let U : Set (Fin (N + 1) × Fin (m + 1)) :=
      {v | ∃ u : c.supp, u.1.1 = v}
    let F (i : Fin (N + 1)) (j : Fin (m + 1)) : ℤ :=
      if h : (i, j) ∈ U then g h.choose else ξ i j
    have hin (u : c.supp) : F u.1.1.1 u.1.1.2 = g u := by
      have h : u.1.1 ∈ U := ⟨u, rfl⟩
      change (if h : u.1.1 ∈ U then g h.choose else ξ u.1.1.1 u.1.1.2) = _
      rw [dif_pos h]
      exact congrArg g (Subtype.ext (Subtype.ext h.choose_spec))
    have hout (v : Fin (N + 1) × Fin (m + 1)) (h : v ∉ U) :
        F v.1 v.2 = ξ v.1 v.2 := by
      change (if h : v ∈ U then g h.choose else ξ v.1 v.2) = _
      exact dif_neg h
    have hOutside (u : c.supp) (v : Fin (N + 1) × Fin (m + 1))
        (h : CylinderFaceAdjacent u.1.1 v) (hv : v ∉ U) : v ∉ D := by
      intro hD
      let w : D := ⟨v, hD⟩
      have he := cylinderFaceGraph_component_eq_of_adjacent (u := u.1) (v := w) h
      exact hv ⟨⟨w, he.symm.trans u.2⟩, rfl⟩
    have hvalid := (mem_cylinderHeightFinset_iff hhalf a).mp hξ
    have h0 : F 0 0 = a := by
      by_cases h : (0, 0) ∈ U
      · obtain ⟨v, hv⟩ := h
        have hh := hin v
        rw [hv] at hh
        exact hh.trans (hroot v hv)
      · exact (hout (0, 0) h).trans hvalid.1
    have hunit (u v : Fin (N + 1) × Fin (m + 1)) (h : CylinderFaceAdjacent u v) :
        |F u.1 u.2 - F v.1 v.2| = 1 := by
      by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
      · obtain ⟨u', rfl⟩ := hu
        obtain ⟨v', rfl⟩ := hv
        rw [hin u', hin v']
        exact hinside u' v' h
      · obtain ⟨u', rfl⟩ := hu
        rw [hin u', hout v hv]
        exact hedge u' v (hOutside u' v h hv) h
      · obtain ⟨v', rfl⟩ := hv
        have h' := cylinderFaceAdjacent_symm h
        rw [hout u hu, hin v', abs_sub_comm]
        exact hedge v' u (hOutside v' u h' hu) h'
      · rw [hout u hu, hout v hv]
        exact cylinderHeight_adjacent_unit hvalid.2 h
    have hmem : F ∈ conditionedCylinderHeights N m k a D ξ := by
      refine Finset.mem_filter.mpr ⟨(mem_cylinderHeightFinset_iff hhalf a).mpr ⟨h0, ?_, ?_⟩, ?_⟩
      · intro i j
        exact hunit (nxt i, j) (i, j) (Or.inl ⟨rfl, Or.inl rfl⟩)
      · intro i j
        exact hunit (i, j.succ) (i, j.castSucc) (Or.inr ⟨rfl, Or.inr rfl⟩)
      · intro v hv
        apply hout
        rintro ⟨u, rfl⟩
        exact hv u.1.2
    exact Finset.mem_image.mpr ⟨F, hmem, funext hin⟩

/-- The exact finite height law after fixing the exterior is the product
of the restrictions to its unrevealed components. Any separately realized
component restrictions can be glued to the same fixed exterior. -/
def conditionedCylinderHeightComponentEquiv (hhalf : 2 * k = N + 1) (a : ℤ)
    (D : Finset (Fin (N + 1) × Fin (m + 1)))
    {ξ : Fin (N + 1) → Fin (m + 1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k a) :
    conditionedCylinderHeights N m k a D ξ ≃
      ((c : (cylinderFaceGraph D).ConnectedComponent) → cylinderComponentHeights N m k a D ξ c) := by
  let G := cylinderFaceGraph D
  let E := conditionedCylinderHeights N m k a D ξ
  let A (c : G.ConnectedComponent) := cylinderComponentHeights N m k a D ξ c
  let T (f : E) (c : G.ConnectedComponent) : A c :=
    ⟨fun v => f.1 v.1.1.1 v.1.1.2, Finset.mem_image.mpr ⟨f.1, f.2, rfl⟩⟩
  refine Equiv.ofBijective T ⟨?_, ?_⟩
  · intro f g he
    apply Subtype.ext
    funext i j
    by_cases hij : (i, j) ∈ D
    · let v : D := ⟨(i, j), hij⟩
      let c := G.connectedComponentMk v
      have h := congrFun (congrArg (fun z : A c => z.1) (congrFun he c)) ⟨v, rfl⟩
      exact h
    · exact ((Finset.mem_filter.mp f.2).2 (i, j) hij).trans
        ((Finset.mem_filter.mp g.2).2 (i, j) hij).symm
  · intro H
    have hreal (c : G.ConnectedComponent) :
        ∃ f ∈ E, (fun v : c.supp => f v.1.1.1 v.1.1.2) = (H c).1 :=
      Finset.mem_image.mp (H c).2
    choose f hf hval using hreal
    have hbase := (mem_cylinderHeightFinset_iff hhalf a).mp hξ
    have hunit (c : G.ConnectedComponent) :=
      (mem_cylinderHeightFinset_iff hhalf a).mp (Finset.mem_filter.mp (hf c)).1
    have hfix (c : G.ConnectedComponent) := (Finset.mem_filter.mp (hf c)).2
    let g (i : Fin (N + 1)) (j : Fin (m + 1)) :=
      if hv : (i, j) ∈ D then f (G.connectedComponentMk ⟨(i, j), hv⟩) i j else ξ i j
    have hgIn (u : Fin (N + 1) × Fin (m + 1)) (hu : u ∈ D) :
        g u.1 u.2 = f (G.connectedComponentMk ⟨u, hu⟩) u.1 u.2 := by
      change (if hv : u ∈ D then f (G.connectedComponentMk ⟨u, hv⟩) u.1 u.2 else ξ u.1 u.2) = _
      exact dif_pos hu
    have hgOut (u : Fin (N + 1) × Fin (m + 1)) (hu : u ∉ D) :
        g u.1 u.2 = ξ u.1 u.2 := by
      change (if hv : u ∈ D then f (G.connectedComponentMk ⟨u, hv⟩) u.1 u.2 else ξ u.1 u.2) = _
      exact dif_neg hu
    have hroot : g 0 0 = a := by
      by_cases h : (0, 0) ∈ D
      · exact (hgIn (0, 0) h).trans (hunit _).1
      · exact (hgOut (0, 0) h).trans hbase.1
    have hedge (u v : Fin (N + 1) × Fin (m + 1)) (huv : CylinderFaceAdjacent u v) :
        |g u.1 u.2 - g v.1 v.2| = 1 := by
      by_cases hu : u ∈ D <;> by_cases hv : v ∈ D
      · rw [hgIn u hu, hgIn v hv]
        have hc := cylinderFaceGraph_component_eq_of_adjacent (D := D)
          (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv
        change G.connectedComponentMk ⟨u, hu⟩ = G.connectedComponentMk ⟨v, hv⟩ at hc
        rw [hc]
        exact cylinderHeight_adjacent_unit (hunit _).2 huv
      · rw [hgIn u hu, hgOut v hv, ← hfix (G.connectedComponentMk ⟨u, hu⟩) v hv]
        exact cylinderHeight_adjacent_unit (hunit _).2 huv
      · rw [hgOut u hu, hgIn v hv, ← hfix (G.connectedComponentMk ⟨v, hv⟩) u hu]
        exact cylinderHeight_adjacent_unit (hunit _).2 huv
      · rw [hgOut u hu, hgOut v hv]
        exact cylinderHeight_adjacent_unit hbase.2 huv
    have hg : g ∈ E := by
      refine Finset.mem_filter.mpr ⟨(mem_cylinderHeightFinset_iff hhalf a).mpr ⟨hroot, ?_, ?_⟩, hgOut⟩
      · intro i j
        exact hedge (nxt i, j) (i, j) (Or.inl ⟨rfl, Or.inl rfl⟩)
      · intro i j
        exact hedge (i, j.succ) (i, j.castSucc) (Or.inr ⟨rfl, Or.inr rfl⟩)
    refine ⟨⟨g, hg⟩, ?_⟩
    funext c
    apply Subtype.ext
    funext v
    change g v.1.1.1 v.1.1.2 = (H c).1 v
    rw [hgIn v.1.1 v.1.2]
    have hc : G.connectedComponentMk v.1 = c := v.2
    change f (G.connectedComponentMk v.1) v.1.1.1 v.1.1.2 = _
    rw [hc]
    exact congrFun (hval c) v

@[simp] theorem conditionedCylinderHeightComponentEquiv_apply (hhalf : 2 * k = N + 1)
    (a : ℤ) (D : Finset (Fin (N + 1) × Fin (m + 1))) {ξ : Fin (N + 1) → Fin (m + 1) → ℤ}
    (hξ : ξ ∈ cylinderHeightFinset N m k a) (f : conditionedCylinderHeights N m k a D ξ)
    (c : (cylinderFaceGraph D).ConnectedComponent) (v : c.supp) :
    (conditionedCylinderHeightComponentEquiv hhalf a D hξ f c).1 v = f.1 v.1.1.1 v.1.1.2 :=
  rfl

theorem cylinderComponentHeights_nonempty
    (a : ℤ) (D : Finset (Fin (N + 1) × Fin (m + 1)))
    {ξ : Fin (N + 1) → Fin (m + 1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k a)
    (c : (cylinderFaceGraph D).ConnectedComponent) :
    (cylinderComponentHeights N m k a D ξ c).Nonempty :=
  ⟨fun v => ξ v.1.1.1 v.1.1.2,
    Finset.mem_image.mpr ⟨ξ, Finset.mem_filter.mpr ⟨hξ, fun _ _ => rfl⟩, rfl⟩⟩

/-- The count of exterior-conditioned heights is the product of the counts
of their component restrictions. -/
theorem card_conditionedCylinderHeights_eq_prod (hhalf : 2 * k = N + 1)
    (a : ℤ) (D : Finset (Fin (N + 1) × Fin (m + 1))) {ξ : Fin (N + 1) → Fin (m + 1) → ℤ}
    (hξ : ξ ∈ cylinderHeightFinset N m k a) :
    let _inst : Fintype (cylinderFaceGraph D).ConnectedComponent := Fintype.ofFinite _
    (conditionedCylinderHeights N m k a D ξ).card =
      ∏ c : (cylinderFaceGraph D).ConnectedComponent, (cylinderComponentHeights N m k a D ξ c).card := by
  let : Fintype (cylinderFaceGraph D).ConnectedComponent := Fintype.ofFinite _
  have h := Nat.card_congr (conditionedCylinderHeightComponentEquiv hhalf a D hξ)
  rw [Nat.card_pi] at h
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using h

end
end SquareIce.Environment.Torus.SixVertexRowTrace
