import SquareIce.Probability.DKKLMSquareCircuitLaw
import SquareIce.Probability.DCKMOStripBoundary

/-!
# Comparison between nested flat squares

On the perimeter of a smaller square the height under the larger flat
square law is bounded by one plus the separation of the perimeters.
Conditioning on that trace and shifting by an even integer compares the
two circuit probabilities. This is the scale adjustment in DCKMO,
Section 4.3, DOI 10.4171/JEMS/1436.
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.SignedCrossingSign SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

private theorem squareFaces_subset_of_side_bounds {a m b M : ℤ}
    (hleft : b ≤ a) (hright : a + m ≤ b + M) :
    squareFaces a m ⊆ squareFaces b M := by
  intro u hu
  simp only [squareFaces, Set.mem_ofPred_eq] at hu ⊢
  omega

private theorem exists_mem_outer_perimeter {a m b M : ℤ} (hleft : b ≤ a)
    (hright : a + m ≤ b + M) {u : Lattice} (hu : u ∈ squarePerimeter a m) :
    ∃ v ∈ squarePerimeter b M,
      |u.1 - v.1| + |u.2 - v.2| ≤ max (a - b) (b + M - (a + m)) := by
  have h := hu.1
  simp only [squareFaces, Set.mem_ofPred_eq] at h
  have hp := hu.2
  rcases hp with hl | hr | hb | ht
  · refine ⟨(b, u.2), ⟨?_, Or.inl rfl⟩, ?_⟩
    · simp only [squareFaces, Set.mem_ofPred_eq]
      omega
    · change |u.1 - b| + |u.2 - u.2| ≤ _
      rw [hl, sub_self, abs_zero, add_zero, abs_of_nonneg (sub_nonneg.mpr hleft)]
      exact le_max_left _ _
  · refine ⟨(b + M, u.2), ⟨?_, Or.inr (Or.inl rfl)⟩, ?_⟩
    · simp only [squareFaces, Set.mem_ofPred_eq]
      omega
    · change |u.1 - (b + M)| + |u.2 - u.2| ≤ _
      rw [hr, sub_self, abs_zero, add_zero, abs_of_nonpos (sub_nonpos.mpr hright), neg_sub]
      exact le_max_right _ _
  · refine ⟨(u.1, b), ⟨?_, Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩
    · simp only [squareFaces, Set.mem_ofPred_eq]
      omega
    · change |u.1 - u.1| + |u.2 - b| ≤ _
      rw [hb, sub_self, abs_zero, zero_add, abs_of_nonneg (sub_nonneg.mpr hleft)]
      exact le_max_left _ _
  · refine ⟨(u.1, b + M), ⟨?_, Or.inr (Or.inr (Or.inr rfl))⟩, ?_⟩
    · simp only [squareFaces, Set.mem_ofPred_eq]
      omega
    · change |u.1 - u.1| + |u.2 - (b + M)| ≤ _
      rw [ht, sub_self, abs_zero, zero_add, abs_of_nonpos (sub_nonpos.mpr hright), neg_sub]
      exact le_max_right _ _

private theorem abs_height_le_innerPerimeter {a m b M : ℤ} (hleft : b ≤ a)
    (hright : a + m ≤ b + M) (H : SignedHom (squareFlatBoundary b M).data)
    (u : squareFaces a m) (hu : u.1 ∈ squarePerimeter a m) :
    |H.1.1 (Set.inclusion (squareFaces_subset_of_side_bounds hleft hright) u)| ≤
      max (a - b) (b + M - (a + m)) + 1 := by
  obtain ⟨v, hv, hd⟩ := exists_mem_outer_perimeter hleft hright hu
  let X := Set.Icc b (b + M)
  let i : X ×ˢ X ⊆ squareFaces b M := fun _ h =>
    ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  have hu' := squareFaces_subset_of_side_bounds hleft hright u.2
  let x : X ×ˢ X := ⟨u.1, ⟨hu'.1, hu'.2.1⟩, ⟨hu'.2.2.1, hu'.2.2.2⟩⟩
  let y : X ×ˢ X := ⟨v, ⟨hv.1.1, hv.1.2.1⟩, ⟨hv.1.2.2.1, hv.1.2.2.2⟩⟩
  let g := planarHeightRestrict i H.1
  have hg : IsHeightOn (X ×ˢ X) g.1 := fun _ _ h => g.2.1 h
  have hdist := (abs_height_sub_le_latticeDistance hg x y).trans hd
  change |H.1.1 (Set.inclusion (squareFaces_subset_of_side_bounds hleft hright) u) -
    H.1.1 ⟨v, hv.1⟩| ≤ _ at hdist
  have hy := ((squareFlatBoundary b M).signedCondition_data_iff _).mp H.2 ⟨v, hv.1⟩ hv
  change H.1.1 ⟨v, hv.1⟩ = levelFloorValue 0 _ at hy
  have hylo := le_levelFloorValue 0 (⟨v, hv.1⟩ : squareFaces b M)
  have hyhi := levelFloorValue_le_add_one 0 (⟨v, hv.1⟩ : squareFaces b M)
  rw [abs_le] at hdist ⊢
  omega

private theorem int_mem_Icc_of_faceCentre_mem_Icc {a b v : ℤ}
    (hv : (v : ℝ) + 1 / 2 ∈ Set.Icc (a : ℝ) (b : ℝ)) : v ∈ Set.Icc a b := by
  refine ⟨?_, ?_⟩
  · by_contra! h
    have h' : (v : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (show v + 1 ≤ a by omega)
    linarith [hv.1]
  · exact_mod_cast (show (v : ℝ) ≤ (b : ℝ) by linarith [hv.2])

private theorem mem_squareFaces_of_faceCentre_mem_closedSquare {a m : ℤ} {v : Lattice} {R : ℝ}
    (hleft : (a : ℝ) ≤ -R) (hright : R ≤ ((a + m : ℤ) : ℝ))
    (hv : squareIceFaceCentre v ∈ closedSquare R) : v ∈ squareFaces a m := by
  obtain ⟨hx, hy⟩ := hv
  have hsubset := Set.Icc_subset_Icc hleft hright
  have hx' := int_mem_Icc_of_faceCentre_mem_Icc (v := v.1) (hsubset hx)
  have hy' := int_mem_Icc_of_faceCentre_mem_Icc (v := v.2) (hsubset hy)
  exact ⟨hx'.1, hx'.2, hy'.1, hy'.2⟩

private theorem positiveSquareAnnulusCircuitEvent_restrict_iff_of_radius_le {D : Set Lattice}
    {a m : ℤ} (i : squareFaces a m ⊆ D) {r R : ℝ}
    (hleft : (a : ℝ) ≤ -R) (hright : R ≤ ((a + m : ℤ) : ℝ)) (k : ℤ) (H : PlanarHeight D) :
    planarHeightRestrict i H ∈ positiveSquareAnnulusCircuitEvent (squareFaces a m) r R k ↔
      H ∈ positiveSquareAnnulusCircuitEvent D r R k := by
  constructor
  · rintro ⟨v, p, hp, h⟩
    refine ⟨v, p, hp, fun w hw => ?_⟩
    obtain ⟨hsmall, hk⟩ := h w hw
    exact ⟨i hsmall, hk⟩
  · rintro ⟨v, p, hp, h⟩
    refine ⟨v, p, hp, fun w hw => ?_⟩
    exact ⟨mem_squareFaces_of_faceCentre_mem_closedSquare hleft hright (hp.2.1 w hw).1,
      (h w hw).choose_spec⟩

/-- A bound on the separation of the perimeters gives an even height loss
for passing from a larger flat square to the smaller flat square. -/
theorem flatSquareCircuitProbability_le_of_nested_squares {a m b M s : ℤ}
    (hm : 0 ≤ m) (hleft : b < a) (hright : a + m < b + M)
    (hs : max (a - b) (b + M - (a + m)) + 1 ≤ s) (heven : Even s)
    (r R : ℝ) (hL : (a : ℝ) ≤ -R) (hR : R ≤ ((a + m : ℤ) : ℝ)) (k : ℤ) :
    flatSquareCircuitProbability b M (by omega) r R (k + s) ≤
      flatSquareCircuitProbability a m hm r R k := by
  let D := squareFaces a m
  let E := squareFaces b M
  let X := squareFlatBoundary a m
  let Y := squareFlatBoundary b M
  let _ : Fintype D := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite _
  let _ : Admissible X.data := squareFlatBoundary_admissible _ _ hm
  let _ : Admissible Y.data := squareFlatBoundary_admissible _ _ (by omega)
  let i : D ⊆ E := squareFaces_subset_of_side_bounds hleft.le hright.le
  let μ := planarSignedUniformMeasure Y.data
  let A : Set (SignedHom Y.data) := (fun g => g.1) ⁻¹' positiveSquareAnnulusCircuitEvent E r R (k + s)
  let f := boundaryTraceValues (C := Y.data) i X.B
  let _ : Fintype (Set.range f) := Fintype.ofFinite _
  let P := flatSquareCircuitProbability a m hm r R k
  have hsep (u : D) (v : E) (hv : v.1 ∉ D) (h : ColoringAdjacent u.1 v.1) : u ∈ X.B :=
    mem_squarePerimeter_of_adjacent_outside _ _ u.2 hv h
  have houter (u : D) (hu : Set.inclusion i u ∈ Y.data.boundary) : u ∈ X.B := by
    rw [NonnegativeExactBoundary.data_boundary] at hu
    have hv : u.1 ∈ squarePerimeter b M := hu
    have hu' := u.2
    simp only [D, squareFaces, Set.mem_ofPred_eq] at hu'
    rcases hv.2 with h | h | h | h <;> omega
  have hconditional (H : SignedHom Y.data) :
      μ.real (A ∩ boundaryTraceEvent i X.B H) / μ.real (boundaryTraceEvent i X.B H) ≤ P := by
    have hbound (u : D) (hu : u ∈ X.B) : |H.1.1 (Set.inclusion i u)| ≤ s :=
      (abs_height_le_innerPerimeter hleft.le hright.le H u hu).trans hs
    have h0 (u : D) (hu : u ∈ X.B) : 0 ≤ H.1.1 (Set.inclusion i u) + s := by
      have h := (abs_le.mp (hbound u hu)).1
      omega
    let Z := shiftedBoundaryTrace i X.B H s h0
    have hs0 : 0 ≤ 2 * s := by omega
    let X' := X.translate (2 * s) hs0
    have ht : Even (2 * s) := ⟨s, by ring⟩
    let _ : Admissible Z.data := shiftedBoundaryTrace_admissible i X.B H hsep houter s heven h0
    let _ : Admissible X'.data := translateAdmissible X _ hs0 ht
    let F := positiveSquareAnnulusCircuitEvent D r R (k + 2 * s)
    let A' : Set (SignedHom Z.data) := (fun g => g.1) ⁻¹' F
    let e := shiftedBoundaryTraceEquiv i X.B H s heven h0
    let T := boundaryTraceEvent i X.B H
    have hmem (g : T) : restrictBoundaryTrace i X.B H g ∈ e ⁻¹' A' ↔ g.1 ∈ A := by
      change heightTranslate s heven (planarHeightRestrict i g.1.1) ∈ F ↔ g.1 ∈ A
      dsimp only [F]
      rw [show k + 2 * s = (k + s) + s by ring]
      exact (heightTranslate_mem_positiveSquareAnnulusCircuitEvent_iff r R (k + s) s heven _).trans
        (positiveSquareAnnulusCircuitEvent_restrict_iff_of_radius_le i hL hR (k + s) g.1.1)
    have he : Subtype.val '' (restrictBoundaryTrace i X.B H ⁻¹' (e ⁻¹' A')) = A ∩ T := by
      ext g
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨(hmem g).mp hg, g.2⟩
      · intro hg
        exact ⟨⟨g, hg.2⟩, (hmem ⟨g, hg.2⟩).mpr hg.1, rfl⟩
    have horder : SignedBoundaryOrder Z.data X'.data := Z.data_mono rfl fun u hu => by
      have h := (abs_le.mp (hbound u hu)).2
      have hx := X.nonneg u hu
      change H.1.1 (Set.inclusion i u) + s ≤ 2 * s + X.ξ u
      omega
    have hflat : (planarSignedUniformMeasure X'.data).real ((fun g => g.1) ⁻¹' F) = P := by
      rw [← planarSignedUniformMeasure_real_preimage_equiv (translateEquiv X _ hs0 ht)]
      unfold P flatSquareCircuitProbability
      congr 1
      ext g
      exact heightTranslate_mem_positiveSquareAnnulusCircuitEvent_iff r R k (2 * s) ht g.1
    change μ.real (A ∩ T) / μ.real T ≤ P
    rw [← he, boundaryTrace_shifted_inner_real i X.B H hsep houter s heven h0 A', ← hflat]
    exact planarSignedUniformMeasure_real_mono_boundary _ _ horder F
      (increasing_positiveSquareAnnulusCircuitEvent _ r R (k + 2 * s))
  have hmass : ∑ ξ : Set.range f, μ.real (f ⁻¹' {ξ.1}) = 1 := by
    have h := planarSignedUniformMeasure_real_eq_sum_boundaryTrace i X.B
      (Set.univ : Set (SignedHom Y.data))
    simpa [f, μ] using h.symm
  change μ.real A ≤ P
  calc
    μ.real A = ∑ ξ : Set.range f,
        (μ.real (A ∩ f ⁻¹' {ξ.1}) / μ.real (f ⁻¹' {ξ.1})) * μ.real (f ⁻¹' {ξ.1}) :=
      planarSignedUniformMeasure_real_eq_sum_boundaryTrace_conditional i X.B A
    _ ≤ ∑ ξ : Set.range f, P * μ.real (f ⁻¹' {ξ.1}) := by
      refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      obtain ⟨H, hH⟩ := ξ.2
      rw [← hH, ← boundaryTraceEvent_eq_preimage i X.B H]
      exact hconditional H
    _ = P := by rw [← Finset.mul_sum, hmass, mul_one]

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
