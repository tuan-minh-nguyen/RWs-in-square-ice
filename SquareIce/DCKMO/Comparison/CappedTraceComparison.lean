import SquareIce.DCKMO.Bridge.StripLimit
import SquareIce.DCKMO.Bridge.StripComparison

/-!
# Comparison of a capped strip trace with the flat boundary

In the domain between the two low side crossings, subtract an even
cap from the height. The realised boundary values are then at most
the checkerboard values zero and one. The exact uniform law with
this trace is bounded above by the flat law for increasing events.
-/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory SimpleGraph SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.SignedCrossingSign SquareIce.DCKMOQuadParity SquareIce.DCKMOStripBoundary
open SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.AbsoluteCrossingSelection

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing
open NonnegativeExactBoundary

private def exactBoundaryHeight_sub_even {A : Type*} (G : SimpleGraph A) (parity : A → ℤ)
    (B : Set A) (ξ : A → ℤ) {c : ℤ} (hc : Even c) :
    ExactBoundaryHeight G parity B ξ ≃ ExactBoundaryHeight G parity B (fun x => ξ x - c) where
  toFun f := ⟨fun x => f.1 x - c, fun x y h => by
    dsimp only
    rw [sub_sub_sub_cancel_right]
    exact f.2.1 x y h, fun x => by
    have he := Int.even_iff.mp hc
    have hx := f.2.2.1 x
    dsimp only
    omega, fun x hx => by
    change f.1 x - c = ξ x - c
    rw [f.2.2.2 x hx]⟩
  invFun f := ⟨fun x => f.1 x + c, fun x y h => by
    dsimp only
    rw [add_sub_add_right_eq_sub]
    exact f.2.1 x y h, fun x => by
    have he := Int.even_iff.mp hc
    have hx := f.2.2.1 x
    dsimp only
    omega, fun x hx => by
    change f.1 x + c = ξ x
    rw [f.2.2.2 x hx]
    exact sub_add_cancel _ _⟩
  left_inv _ := Subtype.ext (funext fun _ => sub_add_cancel _ _)
  right_inv _ := Subtype.ext (funext fun _ => add_sub_cancel_right _ _)

/-- The checkerboard boundary of a generated domain. -/
def flatGeneratedBoundary (V : Set Lattice) : NonnegativeExactBoundary (generatedFaceDomain V) :=
  ⟨generatedFaceBoundary V, fun x => flatFaceHeight x.1, fun x _ => (flatFaceHeight_bounds x.1).1⟩

theorem flatGeneratedBoundary_admissible {V : Set Lattice} {u v : ℤ} {n : ℕ}
    (hD : generatedFaceDomain V ⊆ stripRectangle u v n) :
    Admissible (flatGeneratedBoundary V).data := by
  let _ : Fintype (generatedFaceDomain V) :=
    (((Set.finite_Icc u v).prod (Set.finite_Icc (0 : ℤ) n)).subset hD).fintype
  let f₀ : PlanarHeight (generatedFaceDomain V) := ⟨fun x => flatFaceHeight x.1,
    (fun {x y} h => (isHeight_iff_adjacent _).mp flatFaceHeight_isHeight x.1 y.1 h),
    fun x hx => Int.even_iff.mpr ((flatFaceHeight_modEq x.1).eq.trans (Int.even_iff.mp hx))⟩
  exact generatedFace_exactBoundary_admissible f₀ (fun x _ => (flatFaceHeight_bounds x.1).1)

/-- For any realized boundary trace bounded above by an even cap, the
height after subtracting the cap is dominated by the flat law on the
same generated domain. -/
theorem cappedExactBoundary_mass_le_flat {V : Set Lattice} {u v : ℤ} {n : ℕ}
    (hD : generatedFaceDomain V ⊆ stripRectangle u v n) [Fintype (generatedFaceDomain V)]
    (ξ : generatedFaceDomain V → ℤ)
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ)]
    {c : ℤ} (hc : Even c) (hcap : ∀ x ∈ generatedFaceBoundary V, ξ x ≤ c)
    (P : (generatedFaceDomain V → ℤ) → Prop)
    (hP : ∀ h g, h ≤ g → P h → P g) :
    let A := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) ξ
    let X := flatGeneratedBoundary V
    let _ : Admissible X.data := flatGeneratedBoundary_admissible hD
    finiteUniformMass (fun g : A => P (fun x => g.1 x - c)) ≤
      (planarSignedUniformMeasure X.data).real {g | P g.1.1} := by
  intro A X hX
  let _ : Admissible X.data := hX
  let B := generatedFaceBoundary V
  let G := generatedFaceGraph V
  let p : generatedFaceDomain V → ℤ := fun x => x.1.1 + x.1.2
  let C := ExactBoundaryHeight G p B (fun x => ξ x - c)
  let e : A ≃ C := exactBoundaryHeight_sub_even G p B ξ hc
  let _ : Finite C := Finite.of_equiv A e
  let _ : Nonempty C := Nonempty.map e (inferInstance : Nonempty A)
  let Q := ExactBoundaryHeight G p B X.ξ
  let eFlat : Q ≃ SignedHom X.data := generatedFaceExactBoundaryEquivSigned X rfl
  let _ : Finite Q := Finite.of_equiv _ eFlat.symm
  let _ : Nonempty Q := Nonempty.map eFlat.symm hX.nonempty
  have hmass : finiteUniformMass (fun g : A => P (fun x => g.1 x - c)) =
      finiteUniformMass (fun g : C => P g.1) := by
    let eP : {g : A // P (fun x => g.1 x - c)} ≃ {g : C // P g.1} :=
      e.subtypeEquiv (fun _ => Iff.rfl)
    unfold finiteUniformMass
    rw [Nat.card_congr e, Nat.card_congr eP]
  rw [hmass, ← generatedFace_exactBoundary_mass_eq_measureReal X rfl P]
  exact exactBoundaryHeight_cbc G p B (fun x => ξ x - c) X.ξ
    (fun x hx => (sub_nonpos.mpr (hcap x hx)).trans (X.nonneg x hx)) P hP

/-- A capped observation of a height sampled on the full strip has
the same comparison with the flat law. -/
theorem cappedStripTrace_mass_le_flat {V : Set Lattice} {u v : ℤ} {n : ℕ}
    (hD : generatedFaceDomain V ⊆ stripRectangle u v n) [Fintype (generatedFaceDomain V)]
    (f : StripHeights (flatStripReference n)) {c : ℤ} (hc : Even c)
    (hcap : ∀ x ∈ generatedFaceBoundary V, f.1 (Set.inclusion
      (hD.trans (stripRectangle_subset_stripFaces u v n)) x) ≤ c)
    (P : (generatedFaceDomain V → ℤ) → Prop)
    (hP : ∀ h g, h ≤ g → P h → P g) :
    let hDS := hD.trans (stripRectangle_subset_stripFaces u v n)
    let ξ := restrictToSubset hDS f.1
    let A := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) ξ
    let _ : Finite A := (finite_nonempty_generatedFaceTrace_of_stripHeight (flatStripReference_bound n) hD f).1
    let _ : Nonempty A := (finite_nonempty_generatedFaceTrace_of_stripHeight (flatStripReference_bound n) hD f).2
    let X := flatGeneratedBoundary V
    let _ : Admissible X.data := flatGeneratedBoundary_admissible hD
    finiteUniformMass (fun g : A => P (fun x => g.1 x - c)) ≤
      (planarSignedUniformMeasure X.data).real {g | P g.1.1} := by
  intro _ ξ A hAf hAn _ _
  let _ : Finite A := hAf
  let _ : Nonempty A := hAn
  exact cappedExactBoundary_mass_le_flat hD ξ hc hcap P hP

/-- The crossing comparison used for a domain between low crossings
in DCKMO Lemma 4.5. Subtracting an even upper bound on the trace and
enlarging the domain costs two units in the height and a factor of two
in the probability. -/
theorem cappedExactBoundary_crossing_le_two_mul_outer {V W : Set Lattice} {u v : ℤ} {n : ℕ}
    (hVW : V ⊆ W) (hW : generatedFaceDomain W ⊆ stripRectangle u v n)
    [Fintype (generatedFaceDomain V)] [Fintype (generatedFaceDomain W)]
    (ξ : generatedFaceDomain V → ℤ)
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ)]
    {c k : ℤ} (hc : Even c) (hk : 0 < k) (hcap : ∀ x ∈ generatedFaceBoundary V, ξ x ≤ c)
    (S A T : Set (generatedFaceDomain V)) :
    let C := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) ξ
    let X := flatGeneratedBoundary W
    let _ : Admissible X.data := flatGeneratedBoundary_admissible hW
    let i := Set.inclusion (generatedFaceDomain_mono hVW)
    finiteUniformMass (fun g : C => Crossing S A T (planarGraph (generatedFaceDomain V)).Adj
      (fun x => k + 2 + c ≤ g.1 x)) ≤
      2 * (planarSignedUniformMeasure X.data).real
        (posCrossingEvent (i '' S) (i '' A) (i '' T) (planarGraph (generatedFaceDomain W)).Adj
          (fun g x => g.1.1 x) k) := by
  intro C X hX i
  let _ : Admissible X.data := hX
  let hDE := generatedFaceDomain_mono hVW
  let hD := hDE.trans hW
  let Y := flatGeneratedBoundary V
  let _ : Admissible Y.data := flatGeneratedBoundary_admissible hD
  let P (g : generatedFaceDomain V → ℤ) :=
    Crossing S A T (planarGraph (generatedFaceDomain V)).Adj (fun x => k + 2 ≤ g x)
  have hP (f g : generatedFaceDomain V → ℤ) (hle : f ≤ g) : P f → P g := by
    rintro ⟨γ, hne, ha, ht, hmem, hstep⟩
    exact ⟨γ, hne, ha, ht, fun x hx => ⟨(hmem x hx).1, (hmem x hx).2.trans (hle x)⟩, hstep⟩
  have he : (fun g : C => Crossing S A T (planarGraph (generatedFaceDomain V)).Adj
      (fun x => k + 2 + c ≤ g.1 x)) = (fun g : C => P (fun x => g.1 x - c)) := by
    funext g
    dsimp only [P]
    congr 1
    exact funext fun x => propext (le_sub_iff_add_le.symm)
  have hbound (x : generatedFaceDomain V) (_ : x ∈ Y.B) :
      Y.ξ x ≤ (shiftedRaisedRestrictedBoundary X hDE Y.B).ξ x :=
    (flatFaceHeight_bounds x.1).2.trans (by
      change 1 ≤ X.raisedValue (i x) + 2
      have := X.raisedValue_lower (i x)
      omega)
  have hshared (x : generatedFaceDomain V) (hx : i x ∈ X.B) : x ∈ Y.B :=
    mem_generatedFaceBoundary_of_outer_boundary hVW x hx
  let hB := subset_fixedExteriorFaces X hDE Y.B hshared
  rw [he]
  refine (cappedExactBoundary_mass_le_flat hD ξ hc hcap P hP).trans ?_
  refine (boundaryCrossingProbability_le_raisedOuter_of_le X hDE Y hbound
    (fun x _ hy hxy => mem_generatedFaceBoundary_of_adjacent_outside x hy hxy) hB S A T k).trans ?_
  exact raisedBoundaryAdjacentCrossingProbability_le_two_mul_pos X
    (oddParityPropagating_generatedFaceDomain W) _ hB _ _ _ k hk

private def inducedExactBoundaryEquivSigned {D : Set Lattice} (Y : NonnegativeExactBoundary D)
    (hD : OddParityPropagating D) :
    ExactBoundaryHeight (planarGraph D) (fun x => x.1.1 + x.1.2) Y.B Y.ξ ≃ SignedHom Y.data where
  toFun f := by
    let g : PlanarHeight D := ⟨f.1, fun {_ _} h => f.2.1 _ _ h, fun x hx =>
      Int.even_iff.mpr ((f.2.2.1 x).trans (Int.even_iff.mp hx))⟩
    exact ⟨g, (Y.signedCondition_data_iff g).mpr f.2.2.2⟩
  invFun g := by
    refine ⟨g.1.1, fun _ _ h => g.1.2.1 h, ?_, (Y.signedCondition_data_iff g.1).mp g.2⟩
    intro x
    by_cases hx : EvenVertex x.1
    · exact (Int.even_iff.mp (g.1.2.2 x hx)).trans (Int.even_iff.mp hx).symm
    · have h := odd_height_value_of_oddParityPropagating hD g.1 x hx
      have hs : Odd (x.1.1 + x.1.2) := Int.not_even_iff_odd.mp hx
      exact (Int.odd_iff.mp h).trans (Int.odd_iff.mp hs).symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- The capped comparison also holds on an induced domain whose observed
boundary separates it from the exterior of the enclosing domain. This
allows the boundary to be obtained by exploring high paths. -/
theorem cappedInducedBoundary_crossing_le_two_mul_outer {D E : Set Lattice}
    [Fintype D] [Fintype E] (hD : OddParityPropagating D) (hE : OddParityPropagating E)
    (X : NonnegativeExactBoundary E) [Admissible X.data] (hDE : D ⊆ E)
    (B : Set D) (ξ : D → ℤ)
    [Finite (ExactBoundaryHeight (planarGraph D) (fun x => x.1.1 + x.1.2) B ξ)]
    [Nonempty (ExactBoundaryHeight (planarGraph D) (fun x => x.1.1 + x.1.2) B ξ)]
    (hsep : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (hshared : ∀ u : D, Set.inclusion hDE u ∈ X.B → u ∈ B)
    {c k : ℤ} (hc : Even c) (hk : 0 < k) (hcap : ∀ x ∈ B, ξ x ≤ c)
    (S A T : Set D) :
    let C := ExactBoundaryHeight (planarGraph D) (fun x => x.1.1 + x.1.2) B ξ
    let i := Set.inclusion hDE
    finiteUniformMass (fun g : C => Crossing S A T (planarGraph D).Adj (fun x => k + 2 + c ≤ g.1 x)) ≤
      2 * (planarSignedUniformMeasure X.data).real
        (posCrossingEvent (i '' S) (i '' A) (i '' T) (planarGraph E).Adj (fun g x => g.1.1 x) k) := by
  intro C i
  let G := planarGraph D
  let p : D → ℤ := fun x => x.1.1 + x.1.2
  let C' := ExactBoundaryHeight G p B (fun x => ξ x - c)
  let e : C ≃ C' := exactBoundaryHeight_sub_even G p B ξ hc
  let _ : Finite C' := Finite.of_equiv C e
  let _ : Nonempty C' := Nonempty.map e inferInstance
  let hB := subset_fixedExteriorFaces X hDE B hshared
  let Y := shiftedRaisedRestrictedBoundary X hDE B
  let _ : Admissible Y.data := shiftedRaisedRestrictedBoundary_admissible X hDE B hsep hB
  let A' := ExactBoundaryHeight G p B Y.ξ
  let eY : A' ≃ SignedHom Y.data := inducedExactBoundaryEquivSigned Y hD
  let _ : Finite A' := Finite.of_equiv (SignedHom Y.data) eY.symm
  let _ : Nonempty A' := Nonempty.map eY.symm inferInstance
  let P (f : D → ℤ) := Crossing S A T G.Adj (fun x => k + 2 ≤ f x)
  have hP (f g : D → ℤ) (h : f ≤ g) : P f → P g := by
    rintro ⟨γ, hne, ha, ht, hmem, hstep⟩
    exact ⟨γ, hne, ha, ht, fun x hx => ⟨(hmem x hx).1, (hmem x hx).2.trans (h x)⟩, hstep⟩
  have hshift : finiteUniformMass (fun g : C =>
      Crossing S A T G.Adj (fun x => k + 2 + c ≤ g.1 x)) = finiteUniformMass (fun g : C' => P g.1) := by
    let s := e.subtypeEquiv (p := fun g : C => Crossing S A T G.Adj (fun x => k + 2 + c ≤ g.1 x))
      (q := fun g : C' => P g.1) (fun g => by
        change Crossing S A T G.Adj (fun x => k + 2 + c ≤ g.1 x) ↔
          Crossing S A T G.Adj (fun x => k + 2 ≤ g.1 x - c)
        simp only [le_sub_iff_add_le])
    unfold finiteUniformMass
    rw [Nat.card_congr e, Nat.card_congr s]
  have hmass : finiteUniformMass (fun g : A' => P g.1) =
      (planarSignedUniformMeasure Y.data).real
        (posCrossingEvent S A T G.Adj (fun g x => g.1.1 x) (k + 2)) := by
    rw [planarSignedUniformMeasure_real_eq_natCard_div]
    unfold finiteUniformMass
    let s := eY.subtypeEquiv (p := fun g : A' => P g.1)
      (q := fun g : SignedHom Y.data => P g.1.1) (fun _ => Iff.rfl)
    rw [Nat.card_congr eY, Nat.card_congr s]
    rfl
  rw [hshift]
  refine (exactBoundaryHeight_cbc G p B (fun x => ξ x - c) Y.ξ
    (fun x hx => (sub_nonpos.mpr (hcap x hx)).trans (Y.nonneg x hx)) P hP).trans ?_
  rw [hmass, ← raisedBoundaryCrossingProbability_eq_restricted X hDE B hsep hB S A T k]
  exact raisedBoundaryAdjacentCrossingProbability_le_two_mul_pos X hE _ hB _ _ _ k hk

/-- The slit estimate for the exact observed trace of an outer slice.
Subtracting two makes its side values at most zero. Using boundary
comparison with the maximum of that shifted trace and the flat height,
we allow the original trace to have negative values. -/
theorem inducedExactBoundary_high_probability_le_slits {V : Set Lattice}
    [Fintype (generatedFaceDomain V)] {n : ℕ} (hn : 0 < n)
    {u v w i K t : ℤ} (huv : u ≤ v) (hD : generatedFaceDomain V ⊆ stripRectangle u v n)
    (hw : 0 ≤ w) (hwidth : 68 * w ≤ (n : ℤ)) (hK : 7776 ≤ K) (ht : (7775 * K + 7775) / 7776 ≤ t)
    (ξ : generatedFaceDomain V → ℤ)
    [Finite (ExactBoundaryHeight (planarGraph (generatedFaceDomain V)) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ)]
    [Nonempty (ExactBoundaryHeight (planarGraph (generatedFaceDomain V)) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ)]
    (hside : ∀ x ∈ generatedFaceBoundary V, x.1 ∉ stripBoundary n → ξ x ≤ 2)
    (hcap : ∀ x ∈ generatedFaceBoundary V, ξ x ≤ K + 2)
    (hcones : ∀ x ∈ generatedFaceBoundary V, x.1 ∈ stripBoundary n → ∀ y ∈ flatOffSlits n w i,
      ξ x ≤ flatFaceHeight y + (|x.1.1 - y.1| + |x.1.2 - y.2|) + 2)
    (A T : Set (generatedFaceDomain V))
    (hA : ∀ x ∈ A, x.1.2 = 0 ∧ x.1.1 ∈ Set.Icc 0 w)
    (hT : ∀ x ∈ T, x.1.2 = (n : ℤ) ∧ x.1.1 ∈ Set.Icc i (i + w)) :
    let G := planarGraph (generatedFaceDomain V)
    let H := ExactBoundaryHeight G (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) ξ
    finiteUniformMass (fun g : H => Crossing Set.univ A T G.Adj (fun x => t + 4 ≤ g.1 x)) ≤
      1 - 1 / 7776 := by
  intro G H
  let D := generatedFaceDomain V
  let B := generatedFaceBoundary V
  let parity (x : D) := x.1.1 + x.1.2
  let C := ExactBoundaryHeight G parity B (fun x => ξ x - 2)
  let e : H ≃ C := exactBoundaryHeight_sub_even G parity B ξ (by decide : Even (2 : ℤ))
  let _ : Finite C := Finite.of_equiv H e
  let _ : Nonempty C := Nonempty.map e inferInstance
  let f : C := Classical.choice inferInstance
  let z (x : D) := max (f.1 x) (flatFaceHeight x.1)
  have hz₀ (x : D) : 0 ≤ z x := (flatFaceHeight_bounds x.1).1.trans (le_max_right _ _)
  have hzpar (x : D) : z x % 2 = parity x % 2 := by
    simp only [z, max_def]
    split
    · exact (flatFaceHeight_modEq x.1).eq
    · exact f.2.2.1 x
  let h : PlanarHeight D :=
    ⟨z, fun {x y} hxy => (unitSteps_min_max (f.2.1 x y hxy)
      ((isHeight_iff_adjacent _).mp flatFaceHeight_isHeight _ _ hxy)
      ((f.2.2.1 x).trans (flatFaceHeight_modEq x.1).eq.symm)
      ((f.2.2.1 y).trans (flatFaceHeight_modEq y.1).eq.symm)).2,
      fun x hx => Int.even_iff.mpr ((hzpar x).trans (Int.even_iff.mp hx))⟩
  let X : NonnegativeExactBoundary D := ⟨B, z, fun x _ => hz₀ x⟩
  let _ : Admissible X.data := generatedFace_exactBoundary_admissible h (fun x _ => hz₀ x)
  let Y := ExactBoundaryHeight G parity B X.ξ
  let F : Y ≃ SignedHom X.data :=
    inducedExactBoundaryEquivSigned X (oddParityPropagating_generatedFaceDomain V)
  let _ : Finite Y := Finite.of_equiv (SignedHom X.data) F.symm
  let _ : Nonempty Y := Nonempty.map F.symm (Admissible.nonempty (C := X.data))
  let P (g : D → ℤ) := Crossing univ A T G.Adj (fun x => t + 2 ≤ g x)
  have hP (a b : D → ℤ) (hab : a ≤ b) : P a → P b := by
    rintro ⟨p, hne, ha, hb, hp, hchain⟩
    exact ⟨p, hne, ha, hb, fun x hx => ⟨(hp x hx).1, (hp x hx).2.trans (hab x)⟩, hchain⟩
  have hTrace (x : D) (hx : x ∈ B) : f.1 x = ξ x - 2 := f.2.2.2 x hx
  have hcompare := exactBoundaryHeight_cbc G parity B (fun x => ξ x - 2) X.ξ
    (fun x hx => by
      change ξ x - 2 ≤ max (f.1 x) (flatFaceHeight x.1)
      rw [← hTrace x hx]
      exact le_max_left _ _) P hP
  have hshift : finiteUniformMass (fun g : H => Crossing univ A T G.Adj (fun x => t + 4 ≤ g.1 x)) =
      finiteUniformMass (fun g : C => P g.1) := by
    have hp (g : H) : (fun x => t + 4 ≤ g.1 x) = (fun x => t + 2 ≤ (e g).1 x) := by
      funext x
      change (t + 4 ≤ g.1 x) = (t + 2 ≤ g.1 x - 2)
      exact propext (by omega)
    let eP : {g : H // Crossing univ A T G.Adj (fun x => t + 4 ≤ g.1 x)} ≃
        {g : C // P g.1} := e.subtypeEquiv (fun g => by
      change Crossing univ A T G.Adj (fun x => t + 4 ≤ g.1 x) ↔
        Crossing univ A T G.Adj (fun x => t + 2 ≤ (e g).1 x)
      rw [hp g])
    unfold finiteUniformMass
    rw [Nat.card_congr e, Nat.card_congr eP]
  have hmeasure : finiteUniformMass (fun g : Y => P g.1) =
      (planarSignedUniformMeasure X.data).real {g | P g.1.1} := by
    rw [planarSignedUniformMeasure_real_eq_natCard_div]
    let eP : {g : Y // P g.1} ≃ {g : SignedHom X.data // P g.1.1} :=
      F.subtypeEquiv (fun g => Iff.rfl)
    unfold finiteUniformMass
    rw [Nat.card_congr eP, Nat.card_congr F]
    rfl
  have hs₁ (x : D) (hx : x ∈ X.B) (hxrow : x.1 ∉ stripBoundary n) : X.ξ x ≤ 1 := by
    change max (f.1 x) (flatFaceHeight x.1) ≤ 1
    rw [hTrace x hx]
    exact max_le (by have := hside x hx hxrow; omega) (flatFaceHeight_bounds x.1).2
  have hs₂ (x : D) (hx : x ∈ X.B) : X.ξ x ≤ K := by
    change max (f.1 x) (flatFaceHeight x.1) ≤ K
    rw [hTrace x hx]
    exact max_le (by have := hcap x hx; omega) ((flatFaceHeight_bounds x.1).2.trans (by omega))
  have hs₃ (x : D) (hx : x ∈ X.B) (hxrow : x.1 ∈ stripBoundary n)
      (y : Lattice) (hy : y ∈ flatOffSlits n w i) :
      X.ξ x ≤ flatFaceHeight y + (|x.1.1 - y.1| + |x.1.2 - y.2|) := by
    change max (f.1 x) (flatFaceHeight x.1) ≤ _
    rw [hTrace x hx]
    refine max_le (by have := hcones x hx hxrow y hy; omega) ?_
    have hd := (le_abs_self (flatFaceHeight x.1 - flatFaceHeight y)).trans
      (flatFaceHeight_abs_sub_le x.1 y)
    omega
  rw [hshift]
  refine hcompare.trans ?_
  rw [hmeasure]
  exact generatedDomain_high_probability_le_slits hn huv hD hw hwidth hK ht X rfl
    hs₁ hs₂ hs₃ A T hA hT

end SquareIce.RaySpinka.DCKMOBoundaryPushing
