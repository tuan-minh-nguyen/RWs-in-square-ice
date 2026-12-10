import SquareIce.Probability.DCKMOStripExtremal
import SquareIce.Probability.DCKMOGeneratedStrip

/-!
# Exterior observation of the leftmost strip crossing

A strip crossing is determined by finitely many height comparisons
along each possible path. The possible paths form a countable set.
The stability under interior changes then identifies the event that
a prescribed crossing is leftmost as an event of the exterior heights.
We apply the strip spatial Markov identity on this event.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology
open SquareIce Environment InfiniteVolume SimpleGraph
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOQuadParity SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The event that a given path is the leftmost crossing is measurable
for a family of measurable heights. -/
theorem measurableSet_isLeftmostStripCrossing {Ω : Type*} [MeasurableSpace Ω]
    {l r : ℤ} {n : ℕ} {I J : Set ℤ} {k : ℤ} (H : Ω → Lattice → ℤ)
    (hH : ∀ x, Measurable (fun ω => H ω x)) (p : latticeGraph.Walk (r, 0) (r, (n : ℤ))) :
    MeasurableSet {ω | IsLeftmostStripCrossing l r n I J (H ω) k p} := by
  classical
  let C := stripRightClosingArc r n
  let E := stripEntranceEdges n I J
  let U (ω) := stripExtremalVertices l r n (H ω) k
  let _ : Countable (latticeGraph.Walk (r, 0) (r, (n : ℤ))) :=
    (Walk.edges_injective (G := latticeGraph) (u := (r, 0)) (v := (r, (n : ℤ)))).countable
  have hconst (A : Prop) : MeasurableSet ({ω : Ω | A} : Set Ω) := by
    by_cases h : A <;> simp [h]
  have hU (x : Lattice) : MeasurableSet {ω | x ∈ U ω} := by
    have hheight : MeasurableSet {ω | H ω x ≤ k} :=
      (hH x) measurableSet_Iic
    exact (hconst (x ∈ Set.Icc l r ×ˢ Set.Icc (0 : ℤ) n)).inter
        ((hconst (x.2 = 0)).union ((hconst (x.2 = n)).union
          ((hconst (x.1 < r)).inter hheight)))
  have hB (q : latticeGraph.Walk (r, 0) (r, (n : ℤ))) :
      MeasurableSet {ω | BoundaryCrossing C (U ω) E q} := by
    have hs : MeasurableSet {ω : Ω | ∀ x ∈ q.support, x ∈ U ω} := by
      have Hs := MeasurableSet.iInter (fun x : {x : Lattice // x ∈ q.support} => hU x.1)
      convert Hs using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    have hEq : {ω | BoundaryCrossing C (U ω) E q} =
        {ω : Ω | (q.append C).IsCycle} ∩ {ω : Ω | ∀ x ∈ q.support, x ∈ U ω} ∩
          {ω : Ω | ∀ e ∈ q.edges, e ∈ E} := by
      ext ω
      exact ⟨fun h => ⟨⟨h.isCycle, h.support_mem⟩, h.edges_mem⟩,
        fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [hEq]
    exact ((hconst _).inter hs).inter (hconst _)
  have hgreat (q : latticeGraph.Walk (r, 0) (r, (n : ℤ))) :
      MeasurableSet {ω : Ω | BoundaryCrossing C (U ω) E q →
        latticeCycleInterior (q.append C) ⊆ latticeCycleInterior (p.append C)} := by
    by_cases hq : latticeCycleInterior (q.append C) ⊆ latticeCycleInterior (p.append C)
    · simp [hq]
    · simpa only [hq, imp_false, Set.compl_ofPred] using (hB q).compl
  change MeasurableSet {ω | BoundaryCrossing C (U ω) E p ∧ ∀ q, BoundaryCrossing C (U ω) E q →
      latticeCycleInterior (q.append C) ⊆ latticeCycleInterior (p.append C)}
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (hB p).inter (MeasurableSet.iInter hgreat)

/-- Extend a height from the strip to the ambient lattice by the
constant zero outside the strip. -/
noncomputable def stripHeightExtension {n : ℕ} (h : stripFaces n → ℤ) (x : Lattice) : ℤ := by
  classical
  exact if hx : x ∈ stripFaces n then h ⟨x, hx⟩ else 0

/-- Every measurable predicate invariant under changes strictly
inside a generated domain is an event of the observed strip heights. -/
theorem exists_measurable_observedStripPredicate {n : ℕ} {V : Set Lattice}
    (hDS : generatedFaceDomain V ⊆ stripFaces n) (P : (Lattice → ℤ) → Prop)
    (hstable : ∀ f g, (∀ x, ¬ faceCorners x ⊆ V → f x = g x) → (P f ↔ P g))
    (hP : ∀ (H : (heightTraceExterior hDS (generatedFaceBoundary V) → ℤ) → Lattice → ℤ),
      (∀ x, Measurable (fun g => H g x)) → MeasurableSet {g | P (H g)}) :
    let X := heightTraceExterior hDS (generatedFaceBoundary V)
    ∃ F : Set (X → ℤ), MeasurableSet F ∧
      ∀ h : stripFaces n → ℤ, P (stripHeightExtension h) ↔ X.domRestrict h ∈ F := by
  classical
  intro X
  let fill (g : X → ℤ) (x : stripFaces n) : ℤ := if hx : x ∈ X then g ⟨x, hx⟩ else 0
  let H (g : X → ℤ) := stripHeightExtension (fill g)
  have hH (x : Lattice) : Measurable (fun g : X → ℤ => H g x) := by
    by_cases hx : x ∈ stripFaces n
    · by_cases hx' : (⟨x, hx⟩ : stripFaces n) ∈ X
      · simpa only [H, stripHeightExtension, dif_pos hx, fill, dif_pos hx'] using
          (measurable_pi_apply (⟨⟨x, hx⟩, hx'⟩ : X) : Measurable (fun g : X → ℤ => g ⟨⟨x, hx⟩, hx'⟩))
      · simpa only [H, stripHeightExtension, dif_pos hx, fill, dif_neg hx'] using
          (measurable_const : Measurable (fun _ : X → ℤ => (0 : ℤ)))
    · simpa only [H, stripHeightExtension, dif_neg hx] using
        (measurable_const : Measurable (fun _ : X → ℤ => (0 : ℤ)))
  refine ⟨{g | P (H g)}, hP H hH, ?_⟩
  intro h
  change P (stripHeightExtension h) ↔ P (H (X.domRestrict h))
  apply hstable
  intro x hx
  by_cases hxS : x ∈ stripFaces n
  · have hxX : (⟨x, hxS⟩ : stripFaces n) ∈ X := by
      by_cases hxD : x ∈ generatedFaceDomain V
      · exact Or.inr ⟨⟨x, hxD⟩, hx, rfl⟩
      · exact Or.inl hxD
    simp only [H, stripHeightExtension, dif_pos hxS, fill, dif_pos hxX]
    rfl
  · simp only [H, stripHeightExtension, dif_neg hxS]

/-- The exterior and boundary heights of a generated region contained
on the right of the selected path determine a measurable event of
the leftmost strip crossing. -/
theorem exists_measurable_isLeftmostStripCrossing_exterior {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n)
    (I J : Set ℤ) (k : ℤ) (p : latticeGraph.Walk (r, 0) (r, (n : ℤ)))
    {V : Set Lattice} (hDS : generatedFaceDomain V ⊆ stripFaces n)
    (hV : V ⊆ latticeCycleInterior (p.append (stripRightClosingArc r n))) :
    let X := heightTraceExterior hDS (generatedFaceBoundary V)
    ∃ F : Set (X → ℤ), MeasurableSet F ∧
      ∀ h : stripFaces n → ℤ,
        IsLeftmostStripCrossing l r n I J (stripHeightExtension h) k p ↔ X.domRestrict h ∈ F := by
  apply exists_measurable_observedStripPredicate hDS
    (fun h => IsLeftmostStripCrossing l r n I J h k p)
  · exact fun _ _ => isLeftmostStripCrossing_congr_of_agree hlr hn hV
  · exact fun H hH => measurableSet_isLeftmostStripCrossing H hH p

/-- With the domain trace fixed to a realised strip trace, conditioning
on the leftmost path leaves the uniform height law in any generated
region contained in the enclosed region. The joint identity also
applies to conditioning events of probability zero. -/
theorem generatedFace_stripProbability_leftmost_spatialMarkov {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    {l r : ℤ} (hlr : l < r) (hn : 1 < n)
    (I J : Set ℤ) (k : ℤ) (p : latticeGraph.Walk (r, 0) (r, (n : ℤ)))
    {V : Set Lattice} {u v : ℤ} (hD : generatedFaceDomain V ⊆ stripRectangle u v n)
    (hV : V ⊆ latticeCycleInterior (p.append (stripRightClosingArc r n))) (f : StripHeights ref)
    (P : (generatedFaceDomain V → ℤ) → Prop) :
    let hDS := hD.trans (stripRectangle_subset_stripFaces u v n)
    let ξ := restrictToSubset hDS f.1
    let A := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ
    let _ : Finite A := (finite_nonempty_generatedFaceTrace_of_stripHeight hbound hD f).1
    let _ : Nonempty A := (finite_nonempty_generatedFaceTrace_of_stripHeight hbound hD f).2
    let μ : Measure (StripHeights ref) := ν
    let Obs := {g : StripHeights ref |
      (∀ x ∈ generatedFaceBoundary V, restrictToSubset hDS g.1 x = ξ x) ∧
      IsLeftmostStripCrossing l r n I J (stripHeightExtension g.1) k p}
    μ.real (Obs ∩ {g | P (restrictToSubset hDS g.1)}) =
      finiteUniformMass (fun g : A => P g.1) * μ.real Obs := by
  let hDS := hD.trans (stripRectangle_subset_stripFaces u v n)
  let ξ := restrictToSubset hDS f.1
  let A := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
    (generatedFaceBoundary V) ξ
  let _ : Finite A := (finite_nonempty_generatedFaceTrace_of_stripHeight hbound hD f).1
  let _ : Nonempty A := (finite_nonempty_generatedFaceTrace_of_stripHeight hbound hD f).2
  let X := heightTraceExterior hDS (generatedFaceBoundary V)
  let μ : Measure (StripHeights ref) := ν
  let Obs := {g : StripHeights ref |
    (∀ x ∈ generatedFaceBoundary V, restrictToSubset hDS g.1 x = ξ x) ∧
    IsLeftmostStripCrossing l r n I J (stripHeightExtension g.1) k p}
  change μ.real (Obs ∩ _) = finiteUniformMass (fun g : A => P g.1) * μ.real Obs
  obtain ⟨F, hF, hselect⟩ := exists_measurable_isLeftmostStripCrossing_exterior hlr hn I J k p hDS hV
  have hObs : Obs = {g : StripHeights ref |
      (∀ x ∈ generatedFaceBoundary V, restrictToSubset hDS g.1 x = ξ x) ∧ X.domRestrict g.1 ∈ F} := by
    ext g
    exact and_congr_right (fun _ => hselect g.1)
  rw [hObs]
  exact generatedFace_referenceStripProbability_limit_spatialMarkov href hpar hbound hφ hν hD ξ
    (fun _ _ h _ => f.2.1 h) P F hF

end SquareIce.RaySpinka.DCKMOBoundaryPushing
