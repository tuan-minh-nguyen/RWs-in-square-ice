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

/-- Filtering a finite ensemble is equivalent to restricting its members
to those satisfying the event. -/
def filterSubtypeEquiv {α : Type*} (E : Finset α) (P : α → Prop) :
    (E.filter P : Finset α) ≃ {f : E // P f.1} where
  toFun f := ⟨⟨f.1, (Finset.mem_filter.mp f.2).1⟩, (Finset.mem_filter.mp f.2).2⟩
  invFun f := ⟨f.1.1, Finset.mem_filter.mpr ⟨f.1.2, f.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- After fixing the exterior heights, the probability of simultaneous
events on the components is the product of the component probabilities. -/
theorem conditionedCylinderHeights_probability_eq_prod (hhalf : 2 * k = N + 1)
    (a : ℤ) (D : Finset (Fin (N + 1) × Fin (m + 1))) {ξ : Fin (N + 1) → Fin (m + 1) → ℤ}
    (hξ : ξ ∈ cylinderHeightFinset N m k a) (P : (Fin (N + 1) → Fin (m + 1) → ℤ) → Prop)
    (Q : ∀ c : (cylinderFaceGraph D).ConnectedComponent, (c.supp → ℤ) → Prop)
    (hP : ∀ f ∈ conditionedCylinderHeights N m k a D ξ,
      P f ↔ ∀ c, Q c (fun x => f x.1.1.1 x.1.1.2)) :
    let E := conditionedCylinderHeights N m k a D ξ
    let _ : Fintype (cylinderFaceGraph D).ConnectedComponent := Fintype.ofFinite _
    ((E.filter P).card : ℝ) / E.card =
      ∏ c : (cylinderFaceGraph D).ConnectedComponent,
        let A := cylinderComponentHeights N m k a D ξ c
        ((A.filter (Q c)).card : ℝ) / A.card := by
  intro E _
  let C := (cylinderFaceGraph D).ConnectedComponent
  let A (c : C) := cylinderComponentHeights N m k a D ξ c
  let e : E ≃ ((c : C) → A c) := conditionedCylinderHeightComponentEquiv hhalf a D hξ
  let e₁ : {f : E // P f.1} ≃ {g : (c : C) → A c // ∀ c, Q c (g c).1} :=
    e.subtypeEquiv (fun f => hP f.1 f.2)
  let e₂ : {g : (c : C) → A c // ∀ c, Q c (g c).1} ≃ ((c : C) → {u : A c // Q c u.1}) :=
    { toFun := fun g c => ⟨g.1 c, g.2 c⟩
      invFun := fun g => ⟨fun c => (g c).1, fun c => (g c).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₃ := Equiv.piCongrRight fun c : C => (filterSubtypeEquiv (A c) (Q c)).symm
  have hcount := Nat.card_congr ((filterSubtypeEquiv E P).trans (e₁.trans (e₂.trans e₃)))
  rw [Nat.card_pi] at hcount
  have hnum : (E.filter P).card = ∏ c : C, ((A c).filter (Q c)).card := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcount
  have htotal : E.card = ∏ c : C, (A c).card :=
    card_conditionedCylinderHeights_eq_prod hhalf a D hξ
  change ((E.filter P).card : ℝ) / E.card = ∏ c : C, (((A c).filter (Q c)).card : ℝ) / (A c).card
  rw [hnum, htotal]
  simp only [Nat.cast_prod, Finset.prod_div_distrib]

/-- A uniform bound for the component probabilities bounds the probability
of an event that requires all the selected component events. -/
theorem conditionedCylinderHeights_probability_le_pow (hhalf : 2 * k = N + 1)
    (a : ℤ) (D : Finset (Fin (N + 1) × Fin (m + 1))) {ξ : Fin (N + 1) → Fin (m + 1) → ℤ}
    (hξ : ξ ∈ cylinderHeightFinset N m k a) (J : Finset (cylinderFaceGraph D).ConnectedComponent)
    (P : (Fin (N + 1) → Fin (m + 1) → ℤ) → Prop)
    (Q : ∀ c : (cylinderFaceGraph D).ConnectedComponent, (c.supp → ℤ) → Prop)
    (hP : ∀ f ∈ conditionedCylinderHeights N m k a D ξ,
      P f → ∀ c ∈ J, Q c (fun x => f x.1.1.1 x.1.1.2))
    {q : ℝ} (hQ : ∀ c ∈ J, let A := cylinderComponentHeights N m k a D ξ c
      ((A.filter (Q c)).card : ℝ) / A.card ≤ q) :
    let E := conditionedCylinderHeights N m k a D ξ
    ((E.filter P).card : ℝ) / E.card ≤ q ^ J.card := by
  intro E
  let C := (cylinderFaceGraph D).ConnectedComponent
  let _ : Fintype C := Fintype.ofFinite _
  let A (c : C) := cylinderComponentHeights N m k a D ξ c
  let Q' (c : C) (g : c.supp → ℤ) := c ∈ J → Q c g
  let P' (f : Fin (N + 1) → Fin (m + 1) → ℤ) := ∀ c ∈ J, Q c (fun x => f x.1.1.1 x.1.1.2)
  let _ : DecidablePred P' := fun f => Classical.propDecidable (P' f)
  let p' (c : C) : ℝ := (((A c).filter (Q' c)).card : ℝ) / (A c).card
  have hsubset : E.filter P ⊆ E.filter P' := by
    intro f hf
    obtain ⟨hfE, hPf⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨hfE, hP f hfE hPf⟩
  have hnum : ((E.filter P).card : ℝ) ≤ ((E.filter P').card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  have hprod : ((E.filter P').card : ℝ) / E.card = ∏ c : C, p' c := by
    dsimp only [p', A]
    convert conditionedCylinderHeights_probability_eq_prod hhalf a D hξ P' Q' (fun _ _ => Iff.rfl) using 7
  have hone (c : C) (hc : c ∉ J) : p' c = 1 := by
    have hf : (A c).filter (Q' c) = A c := filter_eq_self.mpr (fun _ _ h => (hc h).elim)
    have hA : ((A c).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr (cylinderComponentHeights_nonempty a D hξ c)).ne'
    simp only [p', hf, div_self hA]
  have hbound (c : C) (hc : c ∈ J) : p' c ≤ q := by
    simpa only [p', Q', hc, true_implies, A] using hQ c hc
  calc
    _ ≤ ((E.filter P').card : ℝ) / E.card := div_le_div_of_nonneg_right hnum (by positivity)
    _ = ∏ c : C, p' c := hprod
    _ = ∏ c ∈ J, p' c := (Finset.prod_subset (Finset.subset_univ J) (fun c _ hc => hone c hc)).symm
    _ ≤ ∏ _ ∈ J, q := Finset.prod_le_prod (fun c _ => by dsimp [p']; positivity) hbound
    _ = _ := Finset.prod_const _

/-- Revealing more faces in a cylinder with fixed exterior heights leaves
the uniform law with the new exterior trace. -/
theorem conditionedCylinderHeights_filter_eq_of_subset (a : ℤ)
    {D E : Finset (Fin (N + 1) × Fin (m + 1))} (hED : E ⊆ D)
    {ξ η : Fin (N + 1) → Fin (m + 1) → ℤ} (hη : η ∈ conditionedCylinderHeights N m k a D ξ) :
    (conditionedCylinderHeights N m k a D ξ).filter (fun f => ∀ v ∉ E, f v.1 v.2 = η v.1 v.2) =
      conditionedCylinderHeights N m k a E η := by
  ext f
  simp only [conditionedCylinderHeights, Finset.mem_filter] at hη ⊢
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun v hv => ?_⟩, h.2⟩⟩
  exact (h.2 v (fun he => hv (hED he))).trans (hη.2 v hv)

end
end SquareIce.Environment.Torus.SixVertexRowTrace
