import SquareIce.DCKMO.Circuit.ComponentBoundary
import SquareIce.DCKMO.Circuit.SliceObservation
import SquareIce.DCKMO.Strip.CappedCrossing

/-!
# The law on a lifted component after an exterior observation

We identify the actual cylinder restriction with the exact planar law
on the component and its neighbours. The prescribed planar values are
the observed values at those neighbours and at the original anchor
whenever it is present.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Finset Filter MeasureTheory Topology SquareIce Environment InfiniteVolume SimpleGraph
open SquareIce.Environment.Torus.SixVertexBridge SquareIce.Environment.Torus.SixVertexRowTrace
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.DCKMOBoundaryPushing
open SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.DCKMOStripBoundary
open scoped Classical

namespace SquareIce.RaySpinka.DCKMOCylinderComponentLaw

noncomputable section

variable {N m k : ℕ}

private abbrev Face (N m : ℕ) := Fin (N + 1) × Fin (m + 1)

variable {D : Finset (Face N m)} (c : (cylinderFaceGraph D).ConnectedComponent)

private def faces : Set (Face N m) := Set.range (fun u : c.supp => u.1.1)

/-- The component together with every face incident to one of its edges. -/
def cylinderComponentClosure : Set (Face N m) :=
  faces c ∪ {v | ∃ u : c.supp, CylinderFaceAdjacent u.1.1 v}

private theorem notMem_of_mem_closure_of_notMem_faces {v : Face N m}
    (hv : v ∈ cylinderComponentClosure c) (hvc : v ∉ faces c) : v ∉ D := by
  intro hvD
  obtain ⟨u, hu⟩ := hv.resolve_left hvc
  let w : D := ⟨v, hvD⟩
  have he := cylinderFaceGraph_component_eq_of_adjacent (u := u.1) (v := w) hu
  exact hvc ⟨⟨w, he.symm.trans u.2⟩, rfl⟩

variable (e : cylinderComponentClosure c ↪ Lattice)

private abbrev closureEquiv : cylinderComponentClosure c ≃ Set.range e :=
  Equiv.ofInjective e e.injective

/-- The image of a free face in the planar component. -/
def cylinderComponentPlanarFace (u : c.supp) : Set.range e :=
  closureEquiv c e ⟨u.1.1, Or.inl ⟨u, rfl⟩⟩

private def cylinderFaceOf (v : Set.range e) : Face N m :=
  ((closureEquiv c e).symm v).1

@[simp] private theorem cylinderFaceOf_planarFace (u : c.supp) :
    cylinderFaceOf c e (cylinderComponentPlanarFace c e u) = u.1.1 := by
  simp [cylinderFaceOf, cylinderComponentPlanarFace]

/-- The fixed faces in the lifted component, including the anchor. -/
def cylinderComponentPlanarBoundary : Set (Set.range e) :=
  {v | cylinderFaceOf c e v ∉ faces c ∨ cylinderFaceOf c e v = (0, 0)}

/-- The actual observed trace on the planar domain. -/
def cylinderComponentPlanarTrace (ξ : Fin (N + 1) → Fin (m + 1) → ℤ) (v : Set.range e) : ℤ :=
  ξ (cylinderFaceOf c e v).1 (cylinderFaceOf c e v).2

private theorem cylinderFaceOf_adjacent_iff
    (he : ∀ u v : cylinderComponentClosure c, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (e u) (e v))
    (u v : Set.range e) :
    CylinderFaceAdjacent (cylinderFaceOf c e u) (cylinderFaceOf c e v) ↔ ColoringAdjacent u.1 v.1 := by
  obtain ⟨u, rfl⟩ := (closureEquiv c e).surjective u
  obtain ⟨v, rfl⟩ := (closureEquiv c e).surjective v
  change CylinderFaceAdjacent (((closureEquiv c e).symm ((closureEquiv c e) u)).1)
    (((closureEquiv c e).symm ((closureEquiv c e) v)).1) ↔ ColoringAdjacent (e u) (e v)
  simpa only [Equiv.symm_apply_apply] using he u v

/-- Uniform cylinder component heights and induced planar heights with
the observed exterior values are in bijection. -/
theorem exists_cylinderComponentInducedBoundaryEquiv (hhalf : 2 * k = N + 1)
    {ξ : Fin (N + 1) → Fin (m + 1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k 0)
    (he : ∀ u v : cylinderComponentClosure c, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (e u) (e v))
    (hpar : ∀ v : cylinderComponentClosure c, (e v).1 + (e v).2 ≡
      (v.1.1.val : ℤ) + (v.1.2.val : ℤ) [ZMOD 2]) :
    ∃ φ : cylinderComponentHeights N m k 0 D ξ c ≃
        ExactBoundaryHeight (planarGraph (Set.range e)) (fun x => x.1.1 + x.1.2)
          (cylinderComponentPlanarBoundary c e) (cylinderComponentPlanarTrace c e ξ),
      ∀ g u, (φ g).1 (cylinderComponentPlanarFace c e u) = g.1 u := by
  let C := cylinderComponentHeights N m k 0 D ξ c
  let E := Set.range e
  let j := cylinderComponentPlanarFace c e
  let B := cylinderComponentPlanarBoundary c e
  let trace := cylinderComponentPlanarTrace c e ξ
  let Q := ExactBoundaryHeight (planarGraph E) (fun x => x.1.1 + x.1.2) B trace
  have hreal (g : C) : ∃ f ∈ conditionedCylinderHeights N m k 0 D ξ,
      (fun x : c.supp => f x.1.1.1 x.1.1.2) = g.1 :=
    by simpa only [C, cylinderComponentHeights, Finset.mem_image] using g.2
  have hξ₀ := ((mem_cylinderHeightFinset_iff hhalf 0).mp hξ).1
  let extend (g : C) : Q := by
    let f := (hreal g).choose
    have hf := Finset.mem_filter.mp (hreal g).choose_spec.1
    have hvalid := (mem_cylinderHeightFinset_iff hhalf 0).mp hf.1
    refine ⟨fun v => f (cylinderFaceOf c e v).1 (cylinderFaceOf c e v).2, ?_, ?_, ?_⟩
    · intro u v huv
      exact cylinderHeight_adjacent_unit hvalid.2 ((cylinderFaceOf_adjacent_iff c e he u v).mpr huv)
    · intro v
      obtain ⟨w, rfl⟩ := (closureEquiv c e).surjective v
      simp only [cylinderFaceOf, Equiv.symm_apply_apply]
      have hp := unit_height_parity hvalid.2 w.1.1 w.1.2
      rw [hvalid.1, zero_add] at hp
      exact hp.trans ((hpar w).symm)
    · intro v hv
      change f (cylinderFaceOf c e v).1 (cylinderFaceOf c e v).2 =
        ξ (cylinderFaceOf c e v).1 (cylinderFaceOf c e v).2
      rcases hv with hv | hv
      · exact hf.2 _ (notMem_of_mem_closure_of_notMem_faces c ((closureEquiv c e).symm v).2 hv)
      · rw [hv]
        exact hvalid.1.trans hξ₀.symm
  have hExtend (g : C) (u : c.supp) : (extend g).1 (j u) = g.1 u := by
    change (hreal g).choose (cylinderFaceOf c e (cylinderComponentPlanarFace c e u)).1
      (cylinderFaceOf c e (cylinderComponentPlanarFace c e u)).2 = _
    rw [cylinderFaceOf_planarFace]
    exact congrFun (hreal g).choose_spec.2 u
  let restrict (g : Q) : C := by
    refine ⟨fun u => g.1 (j u), (mem_cylinderComponentHeights_iff hhalf 0 D hξ c _).mpr ⟨?_, ?_, ?_⟩⟩
    · intro u v huv
      apply g.2.1 (j u) (j v)
      apply (cylinderFaceOf_adjacent_iff c e he _ _).mp
      simpa only [j, cylinderFaceOf_planarFace] using huv
    · intro u v hv huv
      let w := closureEquiv c e ⟨v, Or.inr ⟨u, huv⟩⟩
      have hw : cylinderFaceOf c e w = v := by simp [cylinderFaceOf, w]
      have hwB : w ∈ B := by
        apply Or.inl
        rw [hw]
        rintro ⟨u', rfl⟩
        exact hv u'.1.2
      have htrace : g.1 w = ξ v.1 v.2 := by
        simpa only [trace, cylinderComponentPlanarTrace, hw] using g.2.2.2 w hwB
      rw [← htrace]
      apply g.2.1 (j u) w
      apply (cylinderFaceOf_adjacent_iff c e he (j u) w).mp
      rw [hw, show cylinderFaceOf c e (j u) = u.1.1 from cylinderFaceOf_planarFace c e u]
      exact huv
    · intro u hu
      have hb : j u ∈ B := Or.inr ((cylinderFaceOf_planarFace c e u).trans hu)
      have htrace : g.1 (j u) = ξ 0 0 := by
        simpa only [trace, cylinderComponentPlanarTrace, j, cylinderFaceOf_planarFace, hu] using
          g.2.2.2 (j u) hb
      exact htrace.trans hξ₀
  refine ⟨⟨extend, restrict, fun g => Subtype.ext (funext (hExtend g)), ?_⟩, hExtend⟩
  intro g
  apply Subtype.ext
  funext v
  by_cases h : cylinderFaceOf c e v ∈ faces c
  · obtain ⟨u, hu⟩ := h
    have hv : j u = v := (Equiv.eq_symm_apply _).mp (Subtype.ext hu)
    rw [← hv]
    exact hExtend (restrict g) u
  · exact ((extend (restrict g)).2.2.2 v (Or.inl h)).trans (g.2.2.2 v (Or.inl h)).symm

/-- A free face strictly between the ends of the cylinder has all four
planar neighbours in the lifted closed component. -/
theorem cylinderComponentPlanarFace_adjacent_mem (hN : 2 < N + 1)
    (he : ∀ u v : cylinderComponentClosure c, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (e u) (e v))
    (left : ℤ) (hcol : ∀ v : cylinderComponentClosure c, cylinderColumn (N + 1) ((e v).1 + left) = v.1.1)
    (offset : ℤ) (hrow : ∀ v : cylinderComponentClosure c, (e v).2 + offset = (v.1.2.val : ℤ))
    (u : c.supp) (hu₀ : 0 < u.1.1.2.val) (hu₁ : u.1.1.2.val < m)
    {z : Lattice} (hz : ColoringAdjacent (cylinderComponentPlanarFace c e u).1 z) : z ∈ Set.range e := by
  let w : cylinderComponentClosure c := ⟨u.1.1, Or.inl ⟨u, rfl⟩⟩
  have hz' := (coloringAdjacent_iff (e w) z).mp (show ColoringAdjacent (e w) z from hz)
  have hy := hrow w
  have hzrow : 0 ≤ z.2 + offset ∧ z.2 + offset ≤ (m : ℤ) := by
    rcases hz' with ⟨hh, _⟩ | ⟨_, hh | hh⟩ <;>
      change (e w).2 + offset = (u.1.1.2.val : ℤ) at hy <;> omega
  let row : Fin (m + 1) := ⟨(z.2 + offset).toNat, by omega⟩
  have hrowz : (row.val : ℤ) = z.2 + offset := Int.toNat_of_nonneg hzrow.1
  let v : Face N m := (cylinderColumn (N + 1) (z.1 + left), row)
  have hv : CylinderFaceAdjacent u.1.1 v := by
    have hy₀ : (u.1.1.2.val : ℤ) = (e w).2 + offset := (hrow w).symm
    rcases hz' with ⟨hh, hx | hx⟩ | ⟨hx, hh | hh⟩
    · refine Or.inl ⟨Fin.ext (show u.1.1.2.val = row.val from by omega), Or.inl ?_⟩
      change u.1.1.1 = nxt (cylinderColumn (N + 1) (z.1 + left))
      rw [← cylinderColumn_succ, show z.1 + left + 1 = (e w).1 + left by omega]
      exact (hcol w).symm
    · refine Or.inl ⟨Fin.ext (show u.1.1.2.val = row.val from by omega), Or.inr ?_⟩
      change cylinderColumn (N + 1) (z.1 + left) = nxt u.1.1.1
      rw [show z.1 + left = (e w).1 + left + 1 by omega, cylinderColumn_succ, hcol w]
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · change u.1.1.1 = cylinderColumn (N + 1) (z.1 + left)
        rw [← hx, hcol w]
      · change u.1.1.2.val + 1 = row.val
        omega
    · refine Or.inr ⟨?_, Or.inr ?_⟩
      · change u.1.1.1 = cylinderColumn (N + 1) (z.1 + left)
        rw [← hx, hcol w]
      · change row.val + 1 = u.1.1.2.val
        omega
  let v' : cylinderComponentClosure c := ⟨v, Or.inr ⟨u, hv⟩⟩
  have hcol' : cylinderColumn (N + 1) ((e v').1 + left) = cylinderColumn (N + 1) (z.1 + left) := hcol v'
  have hrow' : (e v').2 + offset = (row.val : ℤ) := hrow v'
  have hz'' := (coloringAdjacent_iff (e w) (e v')).mp ((he w v').mp hv)
  have hclose : -2 ≤ z.1 - (e v').1 ∧ z.1 - (e v').1 ≤ 2 := by
    rcases hz' with ⟨_, hx | hx⟩ | ⟨hx, _⟩ <;>
      rcases hz'' with ⟨_, hx' | hx'⟩ | ⟨hx', _⟩ <;> omega
  have hdvd : ((N + 1 : ℕ) : ℤ) ∣ z.1 - (e v').1 := by
    rw [show z.1 - (e v').1 = (z.1 + left) - ((e v').1 + left) by ring]
    apply Int.modEq_iff_dvd.mp
    apply (ZMod.intCast_eq_intCast_iff _ _ (N + 1)).mp
    exact (ZMod.finEquiv (N + 1)).symm.injective hcol'
  have hx : (e v').1 = z.1 := by
    by_contra hne
    have hh := Int.natAbs_le_of_dvd_ne_zero hdvd (sub_ne_zero.mpr (Ne.symm hne))
    rw [Int.natAbs_natCast] at hh
    omega
  exact ⟨v', Prod.ext hx (by omega)⟩

/-- A high crossing of an exterior-conditioned cylinder component is
bounded by the flat middle-strip crossing probability when the entire
component lies between the two outer rows and its observed neighbours
are at or below the cap. -/
theorem cylinderComponentHeights_crossing_le_middleStrip {n : ℕ} (hn : 0 < n)
    (hhalf : 2 * k = N + 1) (hN : 2 < N + 1)
    {ξ : Fin (N + 1) → Fin (m + 1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k 0)
    (he : ∀ u v : cylinderComponentClosure c, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (e u) (e v))
    {left : ℤ} (hl : Even left)
    (hcol : ∀ v : cylinderComponentClosure c, cylinderColumn (N + 1) ((e v).1 + left) = v.1.1)
    {offset : ℤ} (ho : Even offset) (ho₀ : 0 ≤ offset) (ho₁ : offset + 3 * (n : ℤ) ≤ m)
    (hrow : ∀ v : cylinderComponentClosure c, (e v).2 + offset = (v.1.2.val : ℤ))
    (hrows : ∀ u : c.supp, 0 < (cylinderComponentPlanarFace c e u).1.2 ∧
      (cylinderComponentPlanarFace c e u).1.2 < 3 * (n : ℤ))
    {cap level : ℤ} (hcap : Even cap) (hcap₀ : 0 ≤ cap) (hlevel : 0 < level)
    (htrace : ∀ v ∈ cylinderComponentClosure c, v ∉ D → ξ v.1 v.2 ≤ cap)
    (I : Set ℤ) {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    let C := cylinderComponentHeights N m k 0 D ξ c
    let _ : Nonempty ↥C := (cylinderComponentHeights_nonempty 0 D hξ c).coe_sort
    let j := cylinderComponentPlanarFace c e
    finiteUniformMass (fun g : C => Crossing
      {x | (n : ℤ) ≤ (j x).1.2 ∧ (j x).1.2 ≤ 2 * (n : ℤ)}
      {x | (j x).1.2 = (n : ℤ) ∧ (j x).1.1 ∈ I} {x | (j x).1.2 = 2 * (n : ℤ)}
      c.toSimpleGraph.Adj (fun x => level + 2 + cap ≤ g.1 x)) ≤
      2 * (ν : Measure (StripHeights (flatStripReference (3 * n)))).real (middleStripVerticalEvent I level) := by
  intro C hC j
  let E := Set.range e
  let B := cylinderComponentPlanarBoundary c e
  let trace := cylinderComponentPlanarTrace c e ξ
  let H := ExactBoundaryHeight (planarGraph E) (fun x => x.1.1 + x.1.2) B trace
  have hpar (v : cylinderComponentClosure c) : (e v).1 + (e v).2 ≡
      (v.1.1.val : ℤ) + (v.1.2.val : ℤ) [ZMOD 2] := by
    have h := cylinderColumn_modEq hhalf _ _ (hcol v)
    have h₀ := Int.even_iff.mp hl
    have h₁ := Int.even_iff.mp ho
    have h₂ := hrow v
    simp only [Int.ModEq] at h ⊢
    omega
  obtain ⟨f, hf⟩ := exists_cylinderComponentInducedBoundaryEquiv c e hhalf hξ he hpar
  let _ : Finite H := Finite.of_equiv C f
  let _ : Nonempty H := Nonempty.map f hC
  let _ : Fintype E := (Set.finite_range e).fintype
  let w : ℤ := (∑ x : E, x.1.1.natAbs : ℕ)
  have hxb (x : E) : -w ≤ x.1.1 ∧ x.1.1 ≤ w := by
    have h := Finset.single_le_sum (f := fun z : E => z.1.1.natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    dsimp only [w]
    omega
  have hfclose (u : c.supp) (z : Lattice) (hz : ColoringAdjacent (j u).1 z) : z ∈ E := by
    have h := hrow (⟨u.1.1, Or.inl ⟨u, rfl⟩⟩ : cylinderComponentClosure c)
    change (j u).1.2 + offset = (u.1.1.2.val : ℤ) at h
    obtain ⟨hlo, hhi⟩ := hrows u
    change 0 < (j u).1.2 at hlo
    change (j u).1.2 < 3 * (n : ℤ) at hhi
    exact cylinderComponentPlanarFace_adjacent_mem c e hN he left hcol offset hrow u (by omega) (by omega) hz
  have hEmb (v : E) (hv : cylinderFaceOf c e v ∈ faces c) : ∃ u : c.supp, j u = v := by
    obtain ⟨u, hu⟩ := hv
    exact ⟨u, (Equiv.eq_symm_apply _).mp (Subtype.ext hu)⟩
  have hsep (v : E) (hv : v ∉ B) (z : Lattice) (hz : ColoringAdjacent v.1 z) : z ∈ E := by
    obtain ⟨u, rfl⟩ := hEmb v (not_not.mp (mt Or.inl hv))
    exact hfclose u z hz
  have hrowE (v : E) : 0 ≤ v.1.2 ∧ v.1.2 ≤ ((3 * n : ℕ) : ℤ) := by
    by_cases hv : cylinderFaceOf c e v ∈ faces c
    · obtain ⟨u, rfl⟩ := hEmb v hv
      obtain ⟨h₀, h₁⟩ := hrows u
      change 0 < (j u).1.2 at h₀
      change (j u).1.2 < 3 * (n : ℤ) at h₁
      omega
    · obtain ⟨u, h⟩ := ((closureEquiv c e).symm v).2.resolve_left hv
      have hu := (cylinderFaceOf_adjacent_iff c e he (j u) v).mp
        (by rw [show cylinderFaceOf c e (j u) = u.1.1 from cylinderFaceOf_planarFace c e u]; exact h)
      have hh := (coloringAdjacent_iff _ _).mp hu
      obtain ⟨h₀, h₁⟩ := hrows u
      change 0 < (j u).1.2 at h₀
      change (j u).1.2 < 3 * (n : ℤ) at h₁
      omega
  have hD : E ⊆ stripRectangle (-w) w (3 * n) :=
    fun z hz => ⟨hxb ⟨z, hz⟩, hrowE ⟨z, hz⟩⟩
  have hodd : OddParityPropagating E := by
    intro v hv
    have hall : ∃ z : E, ColoringAdjacent v.1 z.1 := by
      by_cases h : cylinderFaceOf c e v ∈ faces c
      · obtain ⟨u, rfl⟩ := hEmb v h
        have hnorth : ColoringAdjacent (j u).1 (north (j u).1) := Or.inr (Or.inr (Or.inl rfl))
        exact ⟨⟨north (j u).1, hfclose u _ hnorth⟩, hnorth⟩
      · obtain ⟨u, hu⟩ := ((closureEquiv c e).symm v).2.resolve_left h
        have hadj : latticeGraph.Adj (j u).1 v.1 := (cylinderFaceOf_adjacent_iff c e he (j u) v).mp
          (by rw [show cylinderFaceOf c e (j u) = u.1.1 from cylinderFaceOf_planarFace c e u]; exact hu)
        exact ⟨j u, hadj.symm⟩
    obtain ⟨z, hz⟩ := hall
    exact ⟨z, not_not.mp (mt (evenVertex_iff_not_of_adjacent hz).mpr hv), hz⟩
  have hcapB (v : E) (hv : v ∈ B) : trace v ≤ cap := by
    rcases hv with hv | hv
    · exact htrace _ ((closureEquiv c e).symm v).2
        (notMem_of_mem_closure_of_notMem_faces c ((closureEquiv c e).symm v).2 hv)
    · simpa only [trace, cylinderComponentPlanarTrace, hv, ((mem_cylinderHeightFinset_iff hhalf 0).mp hξ).1]
        using hcap₀
  let A (g : C) := Crossing {x | (n : ℤ) ≤ (j x).1.2 ∧ (j x).1.2 ≤ 2 * (n : ℤ)}
    {x | (j x).1.2 = (n : ℤ) ∧ (j x).1.1 ∈ I} {x | (j x).1.2 = 2 * (n : ℤ)}
    c.toSimpleGraph.Adj (fun x => level + 2 + cap ≤ g.1 x)
  let A' (g : H) := Crossing {x : E | (n : ℤ) ≤ x.1.2 ∧ x.1.2 ≤ 2 * (n : ℤ)}
    {x | x.1.2 = (n : ℤ) ∧ x.1.1 ∈ I} {x | x.1.2 = 2 * (n : ℤ)}
    (planarGraph E).Adj (fun x => level + 2 + cap ≤ g.1 x)
  have hmap (g : C) (hg : A g) : A' (f g) := by
    obtain ⟨p, hne, ha, ht, hmem, hchain⟩ := hg
    refine ⟨p.map j, fun hp => hne (List.map_eq_nil_iff.mp hp), ?_, ?_, ?_, ?_⟩
    · rwa [List.head_map]
    · rwa [List.getLast_map]
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      refine ⟨(hmem x hx).1, ?_⟩
      change level + 2 + cap ≤ (f g).1 (cylinderComponentPlanarFace c e x)
      exact (hf g x).symm ▸ (hmem x hx).2
    · apply (List.isChain_map _).mpr
      refine hchain.imp fun u v huv => (cylinderFaceOf_adjacent_iff c e he (j u) (j v)).mp ?_
      rw [show cylinderFaceOf c e (j u) = u.1.1 from cylinderFaceOf_planarFace c e u,
        show cylinderFaceOf c e (j v) = v.1.1 from cylinderFaceOf_planarFace c e v]
      exact huv.2
  let g : {g : C // A g} → {g : H // A' g} := fun g => ⟨f g.1, hmap g.1 g.2⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))
  have hmass : finiteUniformMass A ≤ finiteUniformMass A' := by
    unfold finiteUniformMass
    rw [Nat.card_congr f]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_le_card_of_injective g hg) (by positivity)
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  exact hmass.trans (cappedInducedBoundary_middleStrip_crossing_le hn ((neg_nonpos.mpr hw).trans hw)
    hD hodd B trace hsep hcap hlevel hcapB I hφ hν)

/-- After the high-path observation, each new fixed neighbour is below
the cap. The old fixed neighbours keep the original exterior bound. -/
theorem cylinderComponentClosure_height_le_of_superlevelObservation
    (D : Finset (Face N m)) (starts : Set D) (cap : ℤ) (f : Fin (N + 1) → Fin (m + 1) → ℤ)
    (hboundary : ∀ u ∈ D, ∀ v ∉ D, CylinderFaceAdjacent u v → f v.1 v.2 ≤ cap)
    (c : (cylinderFaceGraph (cylinderSuperlevelInterior D starts cap f)).ConnectedComponent)
    (v : Face N m) (hv : v ∈ cylinderComponentClosure c)
    (hv' : v ∉ cylinderSuperlevelInterior D starts cap f) : f v.1 v.2 ≤ cap := by
  have hnot : v ∉ faces c := by
    rintro ⟨u, rfl⟩
    exact hv' u.1.2
  obtain ⟨u, huv⟩ := hv.resolve_left hnot
  have huD := cylinderSuperlevelInterior_subset D starts cap f u.1.2
  by_cases hvD : v ∈ D
  · let x : D := ⟨u.1.1, huD⟩
    let y : D := ⟨v, hvD⟩
    have hyx : (cylinderFaceGraph D).Adj y x := by
      refine ⟨fun h => hv' ?_, cylinderFaceAdjacent_symm huv⟩
      have he : v = u.1.1 := congrArg Subtype.val h
      rw [he]
      exact u.1.2
    exact cylinderSuperlevelInterior_neighbor_height_le (u := x) (v := y) u.1.2 hv' hyx
  · exact hboundary u.1.1 huD v hvD huv

/-- On the actual alternating revelation, the subsequent high-path
observation gives capped planar component laws in strips of height
`3 * n`. The embedding uses the original lift, translated by the
specified even column and the lower row of the triple. -/
theorem exists_planar_capped_components_of_alternatingRevelation {s n t : ℕ}
    (hhalf : 2 * k = N + 1) (hs : 0 < s) (hn : 0 < n) (hm : m + 1 = t * (3 * n))
    {S : Fin (2 * s) → Fin (N + 1)} {K : ℤ} (hK : 2 < K)
    {ξ : Fin (N + 1) → Fin (m + 2) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt ξ K s S)
    {cap : ℤ} (hcap : 2 ≤ cap) :
    let R := cylinderAlternatingZeroStarts (m := m) S
    let D := (cylinderClosedLowerCluster ξ 1 R)ᶜ
    ∃ base : ((cylinderLowerCluster ξ 1 R)ᶜ : Finset (Face N (m + 1))) ↪ Lattice,
      (2 < N + 1 → ∀ c : (cylinderFaceGraph D).ConnectedComponent,
        HasLiftedComponentBoundary (cylinderComponentExteriorLift base c)
          (conditionedCylinderHeights N (m + 1) k 0 D ξ) 4) ∧
      ∀ (starts : Set D) (_ : ∀ x : D, 3 * n ∣ x.1.2.val → x ∈ starts)
        (η : Fin (N + 1) → Fin (m + 2) → ℤ) (_ : η ∈ conditionedCylinderHeights N (m + 1) k 0 D ξ)
        (c : (cylinderFaceGraph (cylinderSuperlevelInterior D starts cap η)).ConnectedComponent)
        (left : ℤ),
        ∃ j < t, ∃ e : cylinderComponentClosure c ↪ Lattice,
          (∀ v : cylinderComponentClosure c, ∃ w : ((cylinderLowerCluster ξ 1 R)ᶜ : Finset (Face N (m + 1))),
            w.1 = v.1 ∧ e v = ((base w).1 - left, (base w).2 - (j * (3 * n) : ℕ))) ∧
          (∀ u v : cylinderComponentClosure c, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (e u) (e v)) ∧
          (∀ v : cylinderComponentClosure c, cylinderColumn (N + 1) ((e v).1 + left) = v.1.1 ∧
            (e v).2 + (j * (3 * n) : ℕ) = (v.1.2.val : ℤ)) ∧
          (∀ u : c.supp, 0 < (cylinderComponentPlanarFace c e u).1.2 ∧
            (cylinderComponentPlanarFace c e u).1.2 < 3 * (n : ℤ)) ∧
          (∀ v ∈ cylinderComponentClosure c, v ∉ cylinderSuperlevelInterior D starts cap η →
            η v.1 v.2 ≤ cap) := by
  intro R D
  obtain ⟨base, hbase, hbaseAdj⟩ := exists_planarEmbedding_alternatingExterior hhalf hs hK hξ hA
  have hcircuit (hN : 2 < N + 1) :=
    hasLiftedComponentBoundary_of_alternatingRevelation hhalf hN hξ base hbase
      (fun u v h => (coloringAdjacent_iff _ _).mpr ((hbaseAdj u v).mp h))
  refine ⟨base, hcircuit, ?_⟩
  intro starts hstarts η hη c left
  obtain ⟨j, hj, hrows⟩ := cylinderSuperlevelInterior_component_in_triple hn hm hstarts c
  have hfree (u : c.supp) : u.1.1 ∈ D := cylinderSuperlevelInterior_subset D starts cap η u.1.2
  have hclosed (v : cylinderComponentClosure c) : v.1 ∈ (cylinderLowerCluster ξ 1 R)ᶜ := by
    apply Finset.mem_compl.mpr
    intro hv
    rcases v.2 with ⟨u, hu⟩ | ⟨u, hu⟩
    · apply Finset.mem_compl.mp (hfree u)
      change u.1.1 = v.1 at hu
      rw [hu]
      exact cylinderLowerCluster_subset_closed ξ 1 R hv
    · exact (Finset.mem_compl.mp (hfree u))
        (cylinderClosedLowerCluster_of_adjacent hv (cylinderFaceAdjacent_symm hu))
  let e : cylinderComponentClosure c ↪ Lattice :=
    ⟨fun v => ((base ⟨v.1, hclosed v⟩).1 - left, (base ⟨v.1, hclosed v⟩).2 - (j * (3 * n) : ℕ)),
      by
        intro x y he
        have hx := congrArg Prod.fst he
        have hy := congrArg Prod.snd he
        change (base ⟨x.1, hclosed x⟩).1 - left = (base ⟨y.1, hclosed y⟩).1 - left at hx
        change (base ⟨x.1, hclosed x⟩).2 - (j * (3 * n) : ℕ) =
          (base ⟨y.1, hclosed y⟩).2 - (j * (3 * n) : ℕ) at hy
        have h : base ⟨x.1, hclosed x⟩ = base ⟨y.1, hclosed y⟩ := Prod.ext (by omega) (by omega)
        exact Subtype.ext (congrArg (fun z : ((cylinderLowerCluster ξ 1 R)ᶜ : Finset (Face N (m + 1))) =>
          z.1) (base.injective h))⟩
  have hcoords (v : cylinderComponentClosure c) : cylinderColumn (N + 1) ((e v).1 + left) = v.1.1 ∧
      (e v).2 + (j * (3 * n) : ℕ) = (v.1.2.val : ℤ) := by
    change cylinderColumn (N + 1) ((base ⟨v.1, hclosed v⟩).1 - left + left) = v.1.1 ∧
      (base ⟨v.1, hclosed v⟩).2 - (j * (3 * n) : ℕ) + (j * (3 * n) : ℕ) = (v.1.2.val : ℤ)
    simpa only [sub_add_cancel] using hbase ⟨v.1, hclosed v⟩
  refine ⟨j, hj, e, fun v => ⟨⟨v.1, hclosed v⟩, rfl, rfl⟩, ?_, hcoords, ?_, ?_⟩
  · intro u v
    let x := base ⟨u.1, hclosed u⟩
    let y := base ⟨v.1, hclosed v⟩
    change CylinderFaceAdjacent u.1 v.1 ↔
      ColoringAdjacent (x.1 - left, x.2 - (j * (3 * n) : ℕ))
        (y.1 - left, y.2 - (j * (3 * n) : ℕ))
    rw [hbaseAdj ⟨u.1, hclosed u⟩ ⟨v.1, hclosed v⟩, coloringAdjacent_iff]
    change
      ((x.2 = y.2 ∧ (x.1 = y.1 + 1 ∨ y.1 = x.1 + 1)) ∨
        (x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2))) ↔ _
    dsimp only
    omega
  · intro u
    let w : cylinderComponentClosure c := ⟨u.1.1, Or.inl ⟨u, rfl⟩⟩
    have hr := (hcoords w).2
    have hlo : ((j * (3 * n) : ℕ) : ℤ) < (u.1.1.2.val : ℤ) := by exact_mod_cast (hrows u).1
    have hhi : (u.1.1.2.val : ℤ) < ((j * (3 * n) : ℕ) : ℤ) + 3 * (n : ℤ) := by
      have h := (hrows u).2
      rw [Nat.add_mul, one_mul] at h
      exact_mod_cast h
    change 0 < (e w).2 ∧ (e w).2 < 3 * (n : ℤ)
    change (e w).2 + (j * (3 * n) : ℕ) = (u.1.1.2.val : ℤ) at hr
    omega
  · apply cylinderComponentClosure_height_le_of_superlevelObservation
    intro _ _ v hv _
    have hfix := (Finset.mem_filter.mp (show η ∈ (cylinderHeightFinset N (m + 1) k 0).filter _ from hη)).2
    rw [hfix v hv]
    have hunit := ((mem_cylinderHeightFinset_iff hhalf 0).mp hξ).2
    have hv' : v ∈ cylinderClosedLowerCluster ξ 1 R := by simpa only [D, Finset.mem_compl, not_not] using hv
    exact (cylinderClosedLowerCluster_height_le hunit 1 R hv').trans hcap

end

end SquareIce.RaySpinka.DCKMOCylinderComponentLaw
