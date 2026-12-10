import SquareIce.Probability.DCKMOStripSideDomainLaw

/-!
# The north rectangle of the flat square

The flat domain obtained from the strip is moved into the north part
of a square of side length `24n`. The horizontal crossing probability
is compared by boundary pushing, with loss two in height and factor
two in probability. This is the comparison following DCKMO (3.15),
DOI 10.4171/JEMS/1436.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SimpleGraph SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.SignedCrossingSign SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity
open SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.AbsoluteCrossingSelection

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

open NonnegativeExactBoundary

noncomputable section

private def faceRowTranslation (d : ℤ) : Lattice ≃ Lattice where
  toFun x := (x.1, x.2 + d)
  invFun x := (x.1, x.2 - d)
  left_inv x := Prod.ext rfl (add_sub_cancel_right x.2 d)
  right_inv x := Prod.ext rfl (sub_add_cancel x.2 d)

private theorem faceRowTranslation_adj (d : ℤ) (x y : Lattice) :
    ColoringAdjacent x y ↔ ColoringAdjacent (faceRowTranslation d x) (faceRowTranslation d y) := by
  simp only [ColoringAdjacent, faceRowTranslation, Equiv.coe_fn_mk, east, north, Prod.ext_iff]
  omega

/-- The square is centered at `(9n, 12n)` in the strip's horizontal
placement. Only the vertical translation is needed for the north rectangle. -/
abbrev stripComparisonSquare (n : ℕ) : Set Lattice :=
  stripRectangle (-(3 * (n : ℤ))) (21 * (n : ℤ)) (24 * n)

def stripComparisonNorth (n : ℕ) : Set Lattice :=
  Set.Icc 0 (18 * (n : ℤ)) ×ˢ Set.Icc (18 * (n : ℤ)) (21 * (n : ℤ))

abbrev stripComparisonSquareBoundary (n : ℕ) : NonnegativeExactBoundary (stripComparisonSquare n) :=
  flatExactStripBoundary (-(3 * (n : ℤ))) (21 * (n : ℤ)) (24 * n)

private theorem stripRectangle_boundary_adjacent_outside {l r : ℤ} {n : ℕ}
    (x : stripRectangle l r n) (hx : x ∈ (flatExactStripBoundary l r n).B) :
    ∃ y : Lattice, y ∉ stripRectangle l r n ∧ ColoringAdjacent x.1 y := by
  change (x.1.2 = 0 ∨ x.1.2 = (n : ℤ)) ∨ x.1.1 = l ∨ x.1.1 = r at hx
  rcases hx with (hx | hx) | hx | hx
  · refine ⟨(x.1.1, x.1.2 - 1), ?_, Or.inr (Or.inr (Or.inr (Prod.ext rfl ?_)))⟩
    · intro h
      have hh : 0 ≤ x.1.2 - 1 := h.2.1
      omega
    · change x.1.2 - 1 + 1 = x.1.2
      omega
  · refine ⟨north x.1, ?_, Or.inr (Or.inr (Or.inl rfl))⟩
    intro h
    have hh : x.1.2 + 1 ≤ (n : ℤ) := h.2.2
    omega
  · refine ⟨(x.1.1 - 1, x.1.2), ?_, Or.inr (Or.inl (Prod.ext ?_ rfl))⟩
    · intro h
      have hh : l ≤ x.1.1 - 1 := h.1.1
      omega
    · change x.1.1 - 1 + 1 = x.1.1
      omega
  · refine ⟨east x.1, ?_, Or.inl rfl⟩
    intro h
    have hh : x.1.1 + 1 ≤ r := h.1.2
    omega

/-- The probability of the high north crossing under the flat law
on the square of side length `24n`. -/
def flatSquareNorthCrossingProbability {n : ℕ} (hn : 0 < n) (t : ℤ) : ℝ :=
  let _ : Fintype (stripComparisonSquare n) := (Set.finite_Icc _ _ |>.prod (Set.finite_Icc _ _)).fintype
  let _ : Admissible (stripComparisonSquareBoundary n).data := flatExactStripBoundary_admissible (by omega)
  (planarSignedUniformMeasure (stripComparisonSquareBoundary n).data).real
    {g | faceCrossing (stripComparisonNorth n) Prod.fst 0 (18 * (n : ℤ)) (fun x => t ≤ g.1.1 x)}

/-- A crossing at height `t + 2` in the flat comparison domain has
probability at most twice that of the north crossing at height `t`. -/
theorem flat_sideDomain_crossing_le_two_mul_squareNorth {n : ℕ} (hn : 0 < n)
    {V : Set Lattice} (hD : generatedFaceDomain V ⊆ stripRectangle (0 - ((3 * n : ℕ) : ℤ))
      (18 * (n : ℤ) + ((3 * n : ℕ) : ℤ)) (3 * n)) {t : ℤ} (ht : 0 < t) :
    flatGeneratedHorizontalProbability hD 0 (18 * (n : ℤ)) (t + 2) ≤
      2 * flatSquareNorthCrossingProbability hn t := by
  classical
  let D := generatedFaceDomain V
  let X₀ := flatGeneratedBoundary V
  let _ : Fintype D := (((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hD).fintype
  let _ : Admissible X₀.data := flatGeneratedBoundary_admissible hD
  let E := stripComparisonSquare n
  let X := stripComparisonSquareBoundary n
  let _ : Fintype E := (Set.finite_Icc _ _ |>.prod (Set.finite_Icc _ _)).fintype
  let _ : Admissible X.data := flatExactStripBoundary_admissible (by omega : 0 < 24 * n)
  let T := faceRowTranslation (18 * (n : ℤ))
  let D' := T '' D
  let e : D ≃ D' := T.image D
  let _ : Fintype D' := Fintype.ofEquiv D e
  let Y : NonnegativeExactBoundary D' :=
    ⟨e '' X₀.B, fun x => flatFaceHeight x.1, fun x _ => (flatFaceHeight_bounds x.1).1⟩
  have hadj (x y : D) : ColoringAdjacent x.1 y.1 ↔ ColoringAdjacent (e x).1 (e y).1 :=
    faceRowTranslation_adj _ x.1 y.1
  have hflat (x : D) : X₀.ξ x = Y.ξ (e x) := by
    change (x.1.1 + x.1.2) % 2 = (x.1.1 + (x.1.2 + 18 * (n : ℤ))) % 2
    omega
  have hpar (x : D) : EvenVertex x.1 ↔ EvenVertex (e x).1 := by
    rw [show EvenVertex x.1 = Even (x.1.1 + x.1.2) from rfl,
      show EvenVertex (e x).1 = Even ((e x).1.1 + (e x).1.2) from rfl, Int.even_iff, Int.even_iff]
    exact congrArg (· = 0) (hflat x) |>.to_iff
  let f := GeneratedApplication.signedHomTransport e X₀ Y hadj hpar
    (fun x => (e.injective.mem_set_image).symm) hflat
  let _ : Admissible Y.data := ⟨Finite.of_equiv (SignedHom X₀.data) f, Nonempty.map f inferInstance⟩
  have hDE : D' ⊆ E := by
    rintro _ ⟨x, hx, rfl⟩
    have hb := hD hx
    change (0 - ((3 * n : ℕ) : ℤ) ≤ x.1 ∧ x.1 ≤ 18 * (n : ℤ) + ((3 * n : ℕ) : ℤ)) ∧
      (0 ≤ x.2 ∧ x.2 ≤ ((3 * n : ℕ) : ℤ)) at hb
    change (-(3 * (n : ℤ)) ≤ x.1 ∧ x.1 ≤ 21 * (n : ℤ)) ∧
      (0 ≤ x.2 + 18 * (n : ℤ) ∧ x.2 + 18 * (n : ℤ) ≤ ((24 * n : ℕ) : ℤ))
    omega
  have hsep (x : D') (y : Lattice) (hy : y ∉ D') (hxy : ColoringAdjacent x.1 y) : x ∈ Y.B := by
    let u := e.symm x
    have huu : T u.1 = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
    have hz : T.symm y ∉ D := fun hz => hy ⟨_, hz, T.apply_symm_apply y⟩
    have ha : ColoringAdjacent u.1 (T.symm y) := by
      apply (faceRowTranslation_adj _ _ _).mpr
      change ColoringAdjacent (T u.1) (T (T.symm y))
      rwa [huu, Equiv.apply_symm_apply]
    exact ⟨u, mem_generatedFaceBoundary_of_adjacent_outside u hz ha, e.apply_symm_apply x⟩
  have hshared (x : D') (hx : Set.inclusion hDE x ∈ X.B) : x ∈ Y.B := by
    obtain ⟨y, hy, hxy⟩ := stripRectangle_boundary_adjacent_outside (Set.inclusion hDE x) hx
    exact hsep x y (fun hy' => hy (hDE hy')) hxy
  let S : Set D := {x | x.1 ∈ stripRectangle 0 (18 * (n : ℤ)) (3 * n)}
  let A : Set D := {x | x ∈ S ∧ x.1.1 = 0}
  let B : Set D := {x | x ∈ S ∧ x.1.1 = 18 * (n : ℤ)}
  let H : Set (SignedHom Y.data) := posCrossingEvent (e '' S) (e '' A) (e '' B)
    (planarGraph D').Adj (fun g x => g.1.1 x) (t + 2)
  have hinner : flatGeneratedHorizontalProbability hD 0 (18 * (n : ℤ)) (t + 2) ≤
      (planarSignedUniformMeasure Y.data).real H := by
    rw [← planarSignedUniformMeasure_real_preimage_equiv f H]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro g ⟨γ, hnγ, ha, hb, hm, hc⟩
    have hn : γ.map e ≠ [] := fun h => hnγ (List.map_eq_nil_iff.mp h)
    refine ⟨γ.map e, hn, ?_, ?_, ?_, (List.isChain_map _).mpr (hc.imp fun x y h => (hadj x y).mp h)⟩
    · rw [List.head_map]
      exact Set.mem_image_of_mem e ha
    · rw [List.getLast_map]
      exact Set.mem_image_of_mem e hb
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      refine ⟨Set.mem_image_of_mem e (hm y hy).1, ?_⟩
      change t + 2 ≤ (f g).1.1 (e y)
      rw [GeneratedApplication.signedHomTransport_apply]
      exact (hm y hy).2
  have hord (x : D') (_ : x ∈ Y.B) : Y.ξ x ≤ (shiftedRaisedRestrictedBoundary X hDE Y.B).ξ x := by
    change flatFaceHeight x.1 ≤ X.raisedValue (Set.inclusion hDE x) + 2
    have := X.raisedValue_lower (Set.inclusion hDE x)
    exact (flatFaceHeight_bounds x.1).2.trans (by omega)
  let i := Set.inclusion hDE
  let G := posCrossingEvent (i '' (e '' S)) (i '' (e '' A)) (i '' (e '' B))
    (planarGraph E).Adj (fun (g : SignedHom X.data) x => g.1.1 x) t
  have hout : (planarSignedUniformMeasure Y.data).real H ≤ 2 * (planarSignedUniformMeasure X.data).real G :=
    (X.boundaryCrossingProbability_le_raisedOuter_of_le hDE Y hord (fun x y hy hxy => hsep x y.1 hy hxy)
      (X.subset_fixedExteriorFaces hDE Y.B hshared) (e '' S) (e '' A) (e '' B) t).trans
    (X.raisedBoundaryAdjacentCrossingProbability_le_two_mul_pos (oddParityPropagating_stripRectangle (by omega))
      _ (X.subset_fixedExteriorFaces hDE Y.B hshared) _ _ _ t ht)
  have hS (x : E) (hx : x ∈ i '' (e '' S)) : x.1 ∈ stripComparisonNorth n := by
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
    have h : y.1 ∈ stripRectangle 0 (18 * (n : ℤ)) (3 * n) := hy
    refine ⟨h.1, ?_⟩
    have hrow : 0 ≤ y.1.2 ∧ y.1.2 ≤ ((3 * n : ℕ) : ℤ) := h.2
    change 18 * (n : ℤ) ≤ y.1.2 + 18 * (n : ℤ) ∧ y.1.2 + 18 * (n : ℤ) ≤ 21 * (n : ℤ)
    omega
  have hsub : G ⊆ {g : SignedHom X.data | faceCrossing (stripComparisonNorth n) Prod.fst 0
      (18 * (n : ℤ)) (fun x => t ≤ g.1.1 x)} := by
    have hside (z : ℤ) (x : E) (hx : x ∈ i '' (e '' {y : D | y ∈ S ∧ y.1.1 = z})) :
        x.1 ∈ stripComparisonNorth n ∧ x.1.1 = z := by
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
      exact ⟨hS _ ⟨_, ⟨y, hy.1, rfl⟩, rfl⟩, hy.2⟩
    rintro g ⟨γ, hnγ, ha, hb, hm, hc⟩
    exact ⟨γ, hnγ, hside 0 _ ha, hside (18 * (n : ℤ)) _ hb,
      fun x hx => ⟨hS x (hm x hx).1, (hm x hx).2⟩, hc⟩
  exact hinner.trans (hout.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by norm_num)))

/-- A vertical crossing in the central strip supplies the lower bound
for the north crossing under the flat square law. -/
theorem flatSquareNorthCrossingProbability_ge_middleStrip {n : ℕ} (hne : Even (n : ℤ))
    {K : ℤ} (hKn : K ≤ (n : ℤ)) (hK : 186624 ≤ K) (hKe : Even K)
    {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let p := μ.real (middleStripVerticalEvent (Set.Icc 0 (2 * ((n : ℤ) / 408))) (K - 1))
    let m := K / 15552 / 2
    let c := 2 * ((m + 3) / 2)
    (1 / 8 : ℝ) * ((1 / 62208 : ℝ) * (p / 48012) ^ 4) ^ 4000 ≤
      flatSquareNorthCrossingProbability (by omega : 0 < n) (2 * m - 3 - c) := by
  intro μ p m c
  obtain ⟨V, _, hD, h⟩ := exists_flat_domain_crossing_ge_middleStrip hne hKn (by omega) hKe hφ hν
  change (1 / 4 : ℝ) * ((1 / 62208 : ℝ) * (p / 48012) ^ 4) ^ 4000 ≤
    flatGeneratedHorizontalProbability hD 0 (18 * (n : ℤ)) (2 * m - 1 - c) at h
  have ht : 0 < 2 * m - 3 - c := by dsimp only [m, c]; omega
  have hlevel : 2 * m - 3 - c + 2 = 2 * m - 1 - c := by omega
  have hcomp := flat_sideDomain_crossing_le_two_mul_squareNorth (by omega : 0 < n) hD ht
  rw [hlevel] at hcomp
  let q := ((1 / 62208 : ℝ) * (p / 48012) ^ 4) ^ 4000
  let r := flatSquareNorthCrossingProbability (by omega : 0 < n) (2 * m - 3 - c)
  have hqr : (1 / 4 : ℝ) * q ≤ 2 * r := h.trans hcomp
  change (1 / 8 : ℝ) * q ≤ r
  calc
    (1 / 8 : ℝ) * q = (1 / 2 : ℝ) * ((1 / 4 : ℝ) * q) := by
      rw [← mul_assoc, show (1 / 2 : ℝ) * (1 / 4 : ℝ) = 1 / 8 by norm_num]
    _ ≤ (1 / 2 : ℝ) * (2 * r) := mul_le_mul_of_nonneg_left hqr (by norm_num)
    _ = r := by rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
