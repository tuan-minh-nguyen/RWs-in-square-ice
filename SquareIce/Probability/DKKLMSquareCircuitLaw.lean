import SquareIce.Probability.DKKLMSquareRegion

set_option warningAsError true

/-!
# Conditioning and comparison for the square annulus circuit

The event consists of an ordinary nearest-neighbour circuit in the annulus
whose bounded complementary region contains the inner square.  We compare
the finite uniform law given each realized perimeter trace to the flat
`0,1` law in the inner square.  The comparison uses the signed
boundary-condition order and the spatial Markov law.  See DKKLM,
arXiv:2603.06268v1, Lemma 16.5, and Duminil-Copin, Karrila, Manolescu and
Oulamara, DOI 10.4171/jems/1436, Proposition 2.1 and Section 4.3.
-/

open MeasureTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.AbsoluteCrossingSelection

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

/-- The closed square of radius `r` about the origin in the embedding. -/
def closedSquare (r : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (-r) r ×ˢ Set.Icc (-r) r

/-- An ordinary circuit surrounds the inner square and all its face centres
lie in the specified annulus. -/
def ordinarySquareAnnulusCircuit (r R : ℝ) {v : (Set.univ : Set Lattice)}
    (p : (planarGraph Set.univ).Walk v v) : Prop :=
  p.IsCycle ∧
    (∀ u ∈ p.support, squareIceFaceCentre u.1 ∈ closedSquare R \ closedSquare r) ∧
    closedSquare r ⊆ boundedComplement (diagonalWalkTrace p)

/-- The increasing event of a circuit of faces at height at least `k`. -/
def positiveSquareAnnulusCircuitEvent (D : Set Lattice) (r R : ℝ) (k : ℤ) :
    Set (PlanarHeight D) :=
  {h | ∃ (v : (Set.univ : Set Lattice)) (p : (planarGraph Set.univ).Walk v v),
    ordinarySquareAnnulusCircuit r R p ∧
      ∀ u ∈ p.support, ∃ hu : u.1 ∈ D, k ≤ h.1 ⟨u.1, hu⟩}

theorem increasing_positiveSquareAnnulusCircuitEvent (D : Set Lattice)
    (r R : ℝ) (k : ℤ) : IncreasingEvent (positiveSquareAnnulusCircuitEvent D r R k) := by
  intro h h' hle hp
  obtain ⟨v, p, hp, hmem⟩ := hp
  refine ⟨v, p, hp, fun u hu => ?_⟩
  obtain ⟨huD, hk⟩ := hmem u hu
  exact ⟨huD, hk.trans (hle ⟨u.1, huD⟩)⟩

theorem heightTranslate_mem_positiveSquareAnnulusCircuitEvent_iff {D : Set Lattice}
    (r R : ℝ) (k t : ℤ) (ht : Even t) (h : PlanarHeight D) :
    heightTranslate t ht h ∈ positiveSquareAnnulusCircuitEvent D r R (k + t) ↔
      h ∈ positiveSquareAnnulusCircuitEvent D r R k := by
  constructor <;> rintro ⟨v, p, hp, hmem⟩ <;>
    refine ⟨v, p, hp, fun u hu => ?_⟩ <;>
    obtain ⟨huD, hk⟩ := hmem u hu <;> refine ⟨huD, ?_⟩
  · change k + t ≤ h.1 ⟨u.1, huD⟩ + t at hk
    omega
  · change k + t ≤ h.1 ⟨u.1, huD⟩ + t
    omega

/-- Restriction to the inner square preserves the actual surrounding
ordinary circuit event. The added side faces cannot lie on its circuit. -/
theorem positiveSquareAnnulusCircuitEvent_restrict_iff (a m : ℤ) (r R : ℝ) (k : ℤ)
    (h : PlanarHeight (squareEvenDomainFaces a m)) :
    planarHeightRestrict (squareFaces_subset_squareEvenDomainFaces a m) h ∈
        positiveSquareAnnulusCircuitEvent (squareFaces a m) r R k ↔
      h ∈ positiveSquareAnnulusCircuitEvent (squareEvenDomainFaces a m) r R k := by
  constructor
  · rintro ⟨v, p, hp, hmem⟩
    refine ⟨v, p, hp, fun u hu => ?_⟩
    obtain ⟨huD, hk⟩ := hmem u hu
    exact ⟨squareFaces_subset_squareEvenDomainFaces a m huD, hk⟩
  · rintro ⟨v, p, hp, hmem⟩
    refine ⟨v, p, hp, fun u hu => ?_⟩
    have huD := square_cycle_support_subset_innerSquare a m hp.1 (fun w hw => (hmem w hw).choose) hu
    exact ⟨huD, (hmem u hu).choose_spec⟩

/-- The exact `0,1` boundary condition on the perimeter of the inner square. -/
def squareFlatBoundary (a m : ℤ) : NonnegativeExactBoundary (squareFaces a m) where
  B := {v | v.1 ∈ squarePerimeter a m}
  ξ := levelFloorValue 0
  nonneg := fun v _ => le_levelFloorValue 0 v

private theorem squarePerimeter_separator (a m : ℤ)
    (u : squareFaces a m) (v : squareEvenDomainFaces a m)
    (hv : v.1 ∉ squareFaces a m) (h : ColoringAdjacent u.1 v.1) :
    u ∈ (squareFlatBoundary a m).B :=
  mem_squarePerimeter_of_adjacent_outside a m u.2 hv h

private theorem squarePerimeter_contains_outer_boundary (a m : ℤ) (u : squareFaces a m)
    (h : Set.inclusion (squareFaces_subset_squareEvenDomainFaces a m) u ∈
      (squareEvenZeroBoundary a m).data.boundary) :
    u ∈ (squareFlatBoundary a m).B := by
  rw [NonnegativeExactBoundary.data_boundary] at h
  change u.1 ∈ squareEvenBoundary a m at h
  exact (h.resolve_left (fun h => by
    rcases h.2 with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;>
      rcases h₁ with h₁ | h₁ <;>
      have hu := u.2 <;> simp only [squareFaces, Set.mem_ofPred_eq] at hu <;> omega)).1

theorem squareFlatBoundary_admissible (a m : ℤ) (hm : 0 ≤ m) :
    Admissible (squareFlatBoundary a m).data := by
  let _ := squareEvenZeroBoundary_admissible a m hm
  let H := squareEvenZeroReference a m
  have hn : ∀ u ∈ (squareFlatBoundary a m).B,
      0 ≤ H.1.1 (Set.inclusion (squareFaces_subset_squareEvenDomainFaces a m) u) + 0 := by
    intro u _
    change 0 ≤ levelFloorValue 0 (Set.inclusion (squareFaces_subset_squareEvenDomainFaces a m) u) + 0
    simpa only [add_zero] using (le_levelFloorValue 0
      (Set.inclusion (squareFaces_subset_squareEvenDomainFaces a m) u))
  have he : shiftedBoundaryTrace (squareFaces_subset_squareEvenDomainFaces a m)
      (squareFlatBoundary a m).B H 0 hn = squareFlatBoundary a m := by
    unfold shiftedBoundaryTrace squareFlatBoundary
    congr 1
    funext u
    change levelFloorValue 0 u + 0 = levelFloorValue 0 u
    exact add_zero _
  rw [← he]
  exact shiftedBoundaryTrace_admissible (squareFaces_subset_squareEvenDomainFaces a m)
    (squareFlatBoundary a m).B H (squarePerimeter_separator a m)
    (squarePerimeter_contains_outer_boundary a m) 0 (by decide) hn

private theorem squareTrace_shift_ge_flat (a m : ℤ)
    (H : SignedHom (squareEvenZeroBoundary a m).data) (u : squareFaces a m)
    (hu : u ∈ (squareFlatBoundary a m).B) :
    (squareFlatBoundary a m).ξ u ≤
      H.1.1 (Set.inclusion (squareFaces_subset_squareEvenDomainFaces a m) u) + 2 := by
  have h := (abs_le.mp (squarePerimeter_abs_le_one a m H
    (Set.inclusion (squareFaces_subset_squareEvenDomainFaces a m) u) hu)).1
  have hflat := levelFloorValue_le_add_one 0 u
  change levelFloorValue 0 u ≤ _
  omega

/-- Signed boundary monotonicity for the probability of an increasing event. -/
theorem planarSignedUniformMeasure_real_mono_boundary {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : SignedBoundaryOrder C C') (A : Set (PlanarHeight D)) (hA : IncreasingEvent A) :
    (planarSignedUniformMeasure C).real ((fun g => g.1) ⁻¹' A) ≤
      (planarSignedUniformMeasure C').real ((fun g => g.1) ⁻¹' A) := by
  rw [planarSignedUniformMeasure_real, planarSignedUniformMeasure_real]
  simp only [eventIndicator_preimage]
  exact signedHom_cbc C C' hCC' (eventIndicator A) (monotone_eventIndicator hA)

/-- The actual uniform probability for the flat inner square. -/
def flatSquareCircuitProbability (a m : ℤ) (hm : 0 ≤ m) (r R : ℝ) (k : ℤ) : ℝ :=
  let : Fintype (squareFaces a m) := Fintype.ofFinite _
  let : Admissible (squareFlatBoundary a m).data := squareFlatBoundary_admissible a m hm
  (planarSignedUniformMeasure (squareFlatBoundary a m).data).real
    ((fun g => g.1) ⁻¹' positiveSquareAnnulusCircuitEvent (squareFaces a m) r R k)

/-- Raising the circuit height decreases the flat-square probability. -/
theorem flatSquareCircuitProbability_antitone (a m : ℤ) (hm : 0 ≤ m) (r R : ℝ) :
    Antitone (flatSquareCircuitProbability a m hm r R) := by
  intro s t hst
  unfold flatSquareCircuitProbability
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro g ⟨v, p, hp, h⟩
  refine ⟨v, p, hp, fun w hw => ?_⟩
  obtain ⟨hd, ht⟩ := h w hw
  exact ⟨hd, hst.trans ht⟩

/-- Under the outer zero even boundary, every realized perimeter trace
gives a conditional circuit probability at least the flat-square probability
with the threshold raised by two. -/
theorem flatSquareCircuitProbability_le_conditioned_perimeter (a m : ℤ) (hm : 0 ≤ m)
    (r R : ℝ) (k : ℤ) (H : SignedHom (squareEvenZeroBoundary a m).data) :
    let : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
    let : Admissible (squareEvenZeroBoundary a m).data := squareEvenZeroBoundary_admissible a m hm
    let μ := planarSignedUniformMeasure (squareEvenZeroBoundary a m).data
    let E := (fun g => g.1) ⁻¹' positiveSquareAnnulusCircuitEvent (squareEvenDomainFaces a m) r R k
    let T := boundaryTraceEvent (squareFaces_subset_squareEvenDomainFaces a m)
      (squareFlatBoundary a m).B H
    flatSquareCircuitProbability a m hm r R (k + 2) ≤ μ.real (E ∩ T) / μ.real T := by
  let : Fintype (squareFaces a m) := Fintype.ofFinite _
  let : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
  let : Admissible (squareEvenZeroBoundary a m).data := squareEvenZeroBoundary_admissible a m hm
  let : Admissible (squareFlatBoundary a m).data := squareFlatBoundary_admissible a m hm
  let i := squareFaces_subset_squareEvenDomainFaces a m
  let B := (squareFlatBoundary a m).B
  let E := (fun g : SignedHom (squareEvenZeroBoundary a m).data => g.1) ⁻¹'
    positiveSquareAnnulusCircuitEvent (squareEvenDomainFaces a m) r R k
  let T := boundaryTraceEvent i B H
  let μ := planarSignedUniformMeasure (squareEvenZeroBoundary a m).data
  have hn : ∀ u ∈ B, 0 ≤ H.1.1 (Set.inclusion i u) + 2 :=
    fun u hu => (squareFlatBoundary a m).nonneg u hu |>.trans (squareTrace_shift_ge_flat a m H u hu)
  let X := shiftedBoundaryTrace i B H 2 hn
  have htwo : Even (2 : ℤ) := by decide
  let : Admissible X.data := shiftedBoundaryTrace_admissible i B H (squarePerimeter_separator a m)
    (squarePerimeter_contains_outer_boundary a m) 2 htwo hn
  let e := shiftedBoundaryTraceEquiv i B H 2 htwo hn
  let A := positiveSquareAnnulusCircuitEvent (squareFaces a m) r R (k + 2)
  let A' : Set (SignedHom X.data) := (fun g => g.1) ⁻¹' A
  have hmem (g : T) :
      restrictBoundaryTrace i B H g ∈ e ⁻¹' A' ↔ g.1 ∈ E := by
    change heightTranslate 2 htwo (planarHeightRestrict i g.1.1) ∈ A ↔ g.1 ∈ E
    exact (heightTranslate_mem_positiveSquareAnnulusCircuitEvent_iff r R k 2 htwo _).trans
      (positiveSquareAnnulusCircuitEvent_restrict_iff a m r R k g.1.1)
  have he : Subtype.val '' (restrictBoundaryTrace i B H ⁻¹' (e ⁻¹' A')) = E ∩ T := by
    ext g
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(hmem b).mp hb, b.2⟩
    · intro hg
      exact ⟨⟨g, hg.2⟩, (hmem ⟨g, hg.2⟩).mpr hg.1, rfl⟩
  have horder : SignedBoundaryOrder (squareFlatBoundary a m).data X.data :=
    (squareFlatBoundary a m).data_mono rfl (squareTrace_shift_ge_flat a m H)
  change flatSquareCircuitProbability a m hm r R (k + 2) ≤ μ.real (E ∩ T) / μ.real T
  rw [← he, boundaryTrace_shifted_inner_real i B H (squarePerimeter_separator a m)
    (squarePerimeter_contains_outer_boundary a m) 2 htwo hn A']
  exact planarSignedUniformMeasure_real_mono_boundary _ _ horder A
    (increasing_positiveSquareAnnulusCircuitEvent _ r R (k + 2))

/-- Averaging the trace comparison with the actual perimeter-trace masses
gives the same flat-square lower comparison for the outer law. -/
theorem flatSquareCircuitProbability_le_outer (a m : ℤ) (hm : 0 ≤ m) (r R : ℝ) (k : ℤ) :
    let : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
    let : Admissible (squareEvenZeroBoundary a m).data := squareEvenZeroBoundary_admissible a m hm
    flatSquareCircuitProbability a m hm r R (k + 2) ≤
      (planarSignedUniformMeasure (squareEvenZeroBoundary a m).data).real
        ((fun g => g.1) ⁻¹' positiveSquareAnnulusCircuitEvent (squareEvenDomainFaces a m) r R k) := by
  let : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
  let : Admissible (squareEvenZeroBoundary a m).data := squareEvenZeroBoundary_admissible a m hm
  let i := squareFaces_subset_squareEvenDomainFaces a m
  let B := (squareFlatBoundary a m).B
  let f := boundaryTraceValues (C := (squareEvenZeroBoundary a m).data) i B
  let : Fintype (Set.range f) := Fintype.ofFinite _
  let μ := planarSignedUniformMeasure (squareEvenZeroBoundary a m).data
  let A := (fun g : SignedHom (squareEvenZeroBoundary a m).data => g.1) ⁻¹'
    positiveSquareAnnulusCircuitEvent (squareEvenDomainFaces a m) r R k
  let s := flatSquareCircuitProbability a m hm r R (k + 2)
  have hmass : ∑ ξ : Set.range f, μ.real (f ⁻¹' {ξ.1}) = 1 := by
    have h := planarSignedUniformMeasure_real_eq_sum_boundaryTrace i B
      (Set.univ : Set (SignedHom (squareEvenZeroBoundary a m).data))
    simpa [f, μ] using h.symm
  have hξ (ξ : Set.range f) :
      s ≤ μ.real (A ∩ f ⁻¹' {ξ.1}) / μ.real (f ⁻¹' {ξ.1}) := by
    obtain ⟨g, hg⟩ := ξ.2
    rw [← hg, ← boundaryTraceEvent_eq_preimage i B g]
    exact flatSquareCircuitProbability_le_conditioned_perimeter a m hm r R k g
  change s ≤ μ.real A
  calc
    s = ∑ ξ : Set.range f, s * μ.real (f ⁻¹' {ξ.1}) := by
      rw [← Finset.mul_sum, hmass, mul_one]
    _ ≤ ∑ ξ : Set.range f,
        (μ.real (A ∩ f ⁻¹' {ξ.1}) / μ.real (f ⁻¹' {ξ.1})) * μ.real (f ⁻¹' {ξ.1}) :=
      Finset.sum_le_sum (fun ξ _ => mul_le_mul_of_nonneg_right (hξ ξ) measureReal_nonneg)
    _ = μ.real A := (planarSignedUniformMeasure_real_eq_sum_boundaryTrace_conditional i B A).symm

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
