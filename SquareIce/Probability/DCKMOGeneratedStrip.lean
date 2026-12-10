import SquareIce.Probability.DCKMOStripMarkov
import SquareIce.Probability.DCKMOQuadProbability

/-!
# The conditional strip law on a generated domain

For the square-ice strip, the spatial Markov law inside a generated
domain is the exact uniform law on the source graph used in DCKMO
Lemma 3.3. Any induced edges absent from that graph join two prescribed
boundary faces, whose increments already agree with the observed trace.
This identifies the two representations used in DCKMO Lemma 3.5
(DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Set Topology
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

variable {V : Set Lattice}

/-- On a compatible trace the exact uniform law can be expressed on
the generated graph or on the induced graph of its faces. -/
def generatedFaceTraceEquiv (ξ : generatedFaceDomain V → ℤ)
    (hξ : ∀ x y : generatedFaceDomain V, ColoringAdjacent x.1 y.1 →
      ¬ generatedFaceAdjacent V x.1 y.1 → |ξ x - ξ y| = 1) :
    heightsWithTrace (generatedFaceBoundary V) ξ ≃
      ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
        (generatedFaceBoundary V) ξ where
  toFun f := ⟨f.1, fun _ _ h => f.2.1 h.1, f.2.2.1, f.2.2.2⟩
  invFun f := ⟨f.1, by
    intro x y hxy
    by_cases h : generatedFaceAdjacent V x.1 y.1
    · exact f.2.1 x y h
    · obtain ⟨hx, hy⟩ := mem_generatedFaceBoundary_of_missing_edge x y hxy h
      rw [f.2.2.2 x hx, f.2.2.2 y hy]
      exact hξ x y hxy h, f.2.2.1, f.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem mem_generatedFaceBoundary_of_stripRow {n : ℕ}
    (hD : generatedFaceDomain V ⊆ stripFaces n) (x : generatedFaceDomain V)
    (hx : x.1 ∈ stripBoundary n) : x ∈ generatedFaceBoundary V := by
  rcases hx with hx | hx
  · apply mem_generatedFaceBoundary_of_adjacent_outside x (v := (x.1.1, x.1.2 - 1))
    · intro h
      have hy : 0 ≤ x.1.2 - 1 := (hD h).2.1
      omega
    · exact Or.inr (Or.inr (Or.inr (by simp [north])))
  · apply mem_generatedFaceBoundary_of_adjacent_outside x (v := north x.1)
    · intro h
      have hy : x.1.2 + 1 ≤ (n : ℤ) := (hD h).2.2
      omega
    · exact Or.inr (Or.inr (Or.inl rfl))

/-- A trace realised by a strip height has a finite nonempty completion
set on the generated face graph. Each completion pastes into the strip,
so the uniform height bound from the bottom row applies. -/
theorem finite_nonempty_generatedFaceTrace_of_stripHeight {n M : ℕ}
    {ref : stripFaces n → ℤ} (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {u v : ℤ} (hD : generatedFaceDomain V ⊆ stripRectangle u v n) (f : StripHeights ref) :
    let hDS := hD.trans (stripRectangle_subset_stripFaces u v n)
    let ξ := restrictToSubset hDS f.1
    let A := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ
    Finite A ∧ Nonempty A := by
  intro hDS ξ A
  let D := generatedFaceDomain V
  let B := generatedFaceBoundary V
  let H := heightsWithTrace B ξ
  let Z := Set.Icc (-(M : ℤ) - n) ((M : ℤ) + n)
  let _ : Finite D := ((Set.finite_Icc u v).prod (Set.finite_Icc (0 : ℤ) n)).subset hD
  let _ : Finite Z := Set.finite_Icc _ _
  have hξ : ∀ x y : D, ColoringAdjacent x.1 y.1 →
      ¬ generatedFaceAdjacent V x.1 y.1 → |ξ x - ξ y| = 1 := fun _ _ h _ => f.2.1 h
  let e := generatedFaceTraceEquiv ξ hξ
  have hpaste (g : H) := pasteHeight_valid hDS B
    (fun x _ h hxy => mem_generatedFaceBoundary_of_adjacent_outside x h hxy)
    f.2.1 g.2.1 f.2.2.1 g.2.2.1 g.2.2.2
  have hbox (g : H) (x : D) : g.1 x ∈ Z := by
    have hb (y : stripFaces n) (hy : y.1.2 = 0) : |pasteHeight f.1 g.1 y| ≤ (M : ℤ) := by
      have hfy : f.1 y = ref y := f.2.2.2 y (Or.inl hy)
      by_cases hyD : y.1 ∈ D
      · let z : D := ⟨y.1, hyD⟩
        have hz : z ∈ B := mem_generatedFaceBoundary_of_stripRow hDS z (Or.inl hy)
        have he : Set.inclusion hDS z = y := rfl
        rw [← he, pasteHeight_apply_inside, g.2.2.2 z hz]
        change |f.1 (Set.inclusion hDS z)| ≤ (M : ℤ)
        rw [he, hfy]
        exact hbound y hy
      · rw [pasteHeight_apply_outside _ _ _ hyD, hfy]
        exact hbound y hy
    have hm := abs_height_le_of_bounded_bottom (hpaste g).1 hb (Set.inclusion hDS x)
    have hval := pasteHeight_apply_inside hDS f.1 g.1 x
    have hlt : |g.1 x| ≤ (M : ℤ) + n := hval ▸ hm
    have hLo := (abs_le.mp hlt).1
    exact ⟨by omega, (abs_le.mp hlt).2⟩
  let _ : Finite H := Finite.of_injective (fun g : H => fun x : D => (⟨g.1 x, hbox g x⟩ : Z))
    (fun _ _ h => Subtype.ext (funext fun x => congrArg Subtype.val (congrFun h x)))
  have hH : Nonempty H :=
    ⟨⟨ξ, fun {_ _} h => f.2.1 h, fun x => f.2.2.1 (Set.inclusion hDS x), fun _ _ => rfl⟩⟩
  exact ⟨Finite.of_equiv H e, Nonempty.map e hH⟩

/-- Conditioning the strip law on a generated domain's trace and any
measurable observation of its exterior gives the exact normalized
count on its generated face graph. -/
theorem generatedFace_referenceStripProbability_limit_spatialMarkov {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    {u v : ℤ} (hD : generatedFaceDomain V ⊆ stripRectangle u v n)
    (ξ : generatedFaceDomain V → ℤ)
    (hξ : ∀ x y : generatedFaceDomain V, ColoringAdjacent x.1 y.1 →
      ¬ generatedFaceAdjacent V x.1 y.1 → |ξ x - ξ y| = 1)
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ)]
    (P : (generatedFaceDomain V → ℤ) → Prop) :
    let B := generatedFaceBoundary V
    let hDS := hD.trans (stripRectangle_subset_stripFaces u v n)
    let X := heightTraceExterior hDS B
    ∀ F : Set (X → ℤ), MeasurableSet F →
      let μ : Measure (StripHeights ref) := ν
      let Obs := {h : StripHeights ref | (∀ x ∈ B, restrictToSubset hDS h.1 x = ξ x) ∧
        X.domRestrict h.1 ∈ F}
      μ.real (Obs ∩ {h | P (restrictToSubset hDS h.1)}) =
        finiteUniformMass (fun g : ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
          B ξ => P g.1) * μ.real Obs := by
  intro B hDS X F hF μ Obs
  let e := generatedFaceTraceEquiv ξ hξ
  let _ : Finite (heightsWithTrace B ξ) := Finite.of_equiv _ e.symm
  let _ : Nonempty (heightsWithTrace B ξ) := Nonempty.map e.symm inferInstance
  rw [referenceStripProbability_limit_spatialMarkov href hpar hbound hφ hν hD B
    (fun x _ hy hxy => mem_generatedFaceBoundary_of_adjacent_outside x hy hxy)
    (mem_generatedFaceBoundary_of_stripRow hDS) ξ P F hF]
  congr 1
  unfold finiteUniformMass
  have eP : {g : heightsWithTrace B ξ // P g.1} ≃
      {g : ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2) B ξ // P g.1} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr eP, Nat.card_congr e]

end SquareIce.RaySpinka.DCKMOBoundaryPushing
