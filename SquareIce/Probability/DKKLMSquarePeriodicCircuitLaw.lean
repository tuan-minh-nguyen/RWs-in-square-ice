import SquareIce.Probability.DKKLMSquareIntermediateCircuits
import SquareIce.TorusLimit.E8PlanarCircuitTransport
import SquareIce.TorusLimit.DKKLMCircuitBoundReduction

set_option warningAsError true
set_option autoImplicit false

/-! # The zero-boundary square law in a periodic window

We compare the uniform law in the zero-even-boundary square of DKKLM,
arXiv:2603.06268v1, Lemma 16.5, with the normalized square-ice law on its
periodic exterior event, preserving the spin gauge. The flat-boundary
height-circuit probability used in the comparison is the one estimated in
Duminil-Copin, Karrila, Manolescu and Oulamara, DOI 10.4171/jems/1436,
Theorem 1.4.
-/

open scoped ENNReal
open SquareIce Environment.Torus MeasureTheory Set

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

open InfiniteVolume ComponentTranslation TorusLimit
open TorusLimit.DKKLMAuxiliary TorusLimit.DKKLMPolarExplored
open TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit
open TorusLimit.DKKLMAuxiliary.PlanarCircuitTransport
open SquareIce.RaySpinkaPlanarFKG SquareIce.RaySpinka.SignedCrossingSign

noncomputable section

private abbrev diagonalShift (t : ℤ) : Lattice := (t, t)

private lemma diagonalShift_even (t : ℤ) : EvenFace (diagonalShift t) :=
  ⟨t, rfl⟩

private lemma mem_squareEvenDomainFaces_add_diagonalShift (a m t : ℤ) (z : Lattice) :
    z + diagonalShift t ∈ squareEvenDomainFaces (a + t) m ↔ z ∈ squareEvenDomainFaces a m := by
  have hpar : EvenVertex (z + diagonalShift t) ↔ EvenVertex z :=
    evenFace_add_iff (x := z) (diagonalShift_even t)
  have hupper : a + t + m = a + m + t := by ring
  have hleft : a + t - 1 = a - 1 + t := by ring
  have hright : a + m + t + 1 = a + m + 1 + t := by ring
  simp only [squareEvenDomainFaces, squareFaces, squareOuterEvenFaces, Set.mem_union,
    Set.mem_ofPred_eq, hpar, Prod.fst_add, Prod.snd_add, diagonalShift, hupper, hleft,
    hright, add_le_add_iff_right, Int.add_left_inj]

private lemma mem_squareEvenBoundary_add_diagonalShift (a m t : ℤ) (z : Lattice) :
    z + diagonalShift t ∈ squareEvenBoundary (a + t) m ↔ z ∈ squareEvenBoundary a m := by
  have hpar : EvenVertex (z + diagonalShift t) ↔ EvenVertex z :=
    evenFace_add_iff (x := z) (diagonalShift_even t)
  have hupper : a + t + m = a + m + t := by ring
  have hleft : a + t - 1 = a - 1 + t := by ring
  have hright : a + m + t + 1 = a + m + 1 + t := by ring
  simp only [squareEvenBoundary, squarePerimeter, squareFaces, squareOuterEvenFaces, Set.mem_union,
    Set.mem_ofPred_eq, hpar, Prod.fst_add, Prod.snd_add, diagonalShift, hupper, hleft,
    hright, add_le_add_iff_right, Int.add_left_inj]

private abbrev flatExteriorHeight (a m : ℤ) :=
  {f : Lattice → ℤ // OneLipschitz f ∧
    ∀ z ∉ squareEvenDomainFaces a m \ squareEvenBoundary a m, f z = flatOddHeight z}

private lemma squareHeightOf_eq {a m : ℤ} (hm : 0 ≤ m)
    (g : SignedHom (squareEvenZeroBoundary a m).data) {z : Lattice}
    (hz : z ∈ squareEvenDomainFaces a m) :
    (squareEvenZeroBoundaryEquiv_flatExterior a hm g).1 z = g.1.1 ⟨z, hz⟩ := by
  classical
  change (if h : z ∈ squareEvenDomainFaces a m then g.1.1 ⟨z, h⟩
    else if EvenFace z then 0 else 1) = _
  rw [dif_pos hz]

private def translateFlatExterior (a m t : ℤ) : flatExteriorHeight a m ≃
    flatExteriorHeight (a + t) m := by
  have hdom (z : Lattice) :
      z + diagonalShift t ∈ squareEvenDomainFaces (a + t) m \ squareEvenBoundary (a + t) m ↔
        z ∈ squareEvenDomainFaces a m \ squareEvenBoundary a m := by
    change (_ ∧ ¬ _) ↔ (_ ∧ ¬ _)
    rw [mem_squareEvenDomainFaces_add_diagonalShift, mem_squareEvenBoundary_add_diagonalShift]
  have hheight (z : Lattice) : flatOddHeight (z + diagonalShift t) = flatOddHeight z := by
    classical
    rw [flatOddHeight_apply, flatOddHeight_apply]
    exact if_congr (evenFace_add_iff (x := z) (diagonalShift_even t)) rfl rfl
  refine {
    toFun := fun f => ⟨fun z => f.1 (z - diagonalShift t), ?_, ?_⟩
    invFun := fun f => ⟨fun z => f.1 (z + diagonalShift t), ?_, ?_⟩
    left_inv := fun f => Subtype.ext (funext fun z => by simp)
    right_inv := fun f => Subtype.ext (funext fun z => by simp) }
  · intro z w hzw
    exact f.2.1 _ _ (by simpa only [sub_eq_add_neg] using adjacent_add (-diagonalShift t) hzw)
  · intro z hz
    have hmem : z - diagonalShift t ∉ squareEvenDomainFaces a m \ squareEvenBoundary a m :=
      fun h => hz (by simpa only [sub_add_cancel] using (hdom _).mpr h)
    change f.1 (z - diagonalShift t) = flatOddHeight z
    rw [f.2.2 _ hmem]
    simpa only [sub_add_cancel] using (hheight (z - diagonalShift t)).symm
  · intro z w hzw
    exact f.2.1 _ _ (adjacent_add (diagonalShift t) hzw)
  · intro z hz
    exact (f.2.2 _ (fun h => hz ((hdom z).mp h))).trans (hheight z)

variable {L : ℕ} [NeZero L]

private def squareHeightFibreShiftEquiv {D : PolarDomain L} (a t : ℤ) {m : ℤ} (hm : 0 ≤ m)
    (s : ZeroWindingEnvironment L × Bool)
    (hI : planarInterior D = squareEvenDomainFaces (a + t) m \ squareEvenBoundary (a + t) m)
    (hs : twoGaugeHeight s = flatOddHeight) :
    SignedHom (squareEvenZeroBoundary a m).data ≃ PlanarHeightFibre D s :=
  (squareEvenZeroBoundaryEquiv_flatExterior a hm).trans
    ((translateFlatExterior a m t).trans (Equiv.subtypeEquivRight fun _ => by rw [hI, hs]))

private lemma squareHeightFibreShiftEquiv_apply {D : PolarDomain L} {a m t : ℤ} (hm : 0 ≤ m)
    (s : ZeroWindingEnvironment L × Bool)
    (hI : planarInterior D = squareEvenDomainFaces (a + t) m \ squareEvenBoundary (a + t) m)
    (hs : twoGaugeHeight s = flatOddHeight)
    (g : SignedHom (squareEvenZeroBoundary a m).data) (z : Lattice) :
    (squareHeightFibreShiftEquiv a t hm s hI hs g).1 (z + diagonalShift t) =
      (squareEvenZeroBoundaryEquiv_flatExterior a hm g).1 z := by
  change (squareEvenZeroBoundaryEquiv_flatExterior a hm g).1 (z + diagonalShift t - diagonalShift t) = _
  rw [add_sub_cancel_right]

private lemma period_rep_of_square_face {a m t : ℤ} {z : Lattice}
    (hbox : ∀ v ∈ squareEvenDomainFaces (a + t) m,
      1 ≤ v.1 ∧ v.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ v.2 ∧ v.2 ≤ (L : ℤ) - 2)
    (hz : z ∈ squareEvenDomainFaces a m) :
    vertexRep L (vertexMod L (z + diagonalShift t)) = z + diagonalShift t := by
  obtain ⟨ha, hb, hc, hd⟩ := hbox _ ((mem_squareEvenDomainFaces_add_diagonalShift a m t z).mpr hz)
  apply vertexRep_vertexMod_of_coords <;> omega

private lemma squareHeightFibreShiftEquiv_probability [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D) (a t : ℤ) {m : ℤ} (hm : 0 ≤ m)
    (s : ZeroWindingEnvironment L × Bool)
    (hI : planarInterior D = squareEvenDomainFaces (a + t) m \ squareEvenBoundary (a + t) m)
    (hs : twoGaugeHeight s = flatOddHeight)
    (A : Set (SignedHom (squareEvenZeroBoundary a m).data)) :
    letI : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
    letI : Admissible (squareEvenZeroBoundary a m).data := squareEvenZeroBoundary_admissible a m hm
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let F := polarExteriorFibre D (squareIceAuxiliaryState s)
    let e := squareHeightFibreShiftEquiv a t hm s hI hs
    (p ((completionState hD s ∘ e) '' A) / p F).toReal =
      (planarSignedUniformMeasure (squareEvenZeroBoundary a m).data).real A := by
  let _ : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
  let _ : Admissible (squareEvenZeroBoundary a m).data := squareEvenZeroBoundary_admissible a m hm
  let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
  let F := polarExteriorFibre D (squareIceAuxiliaryState s)
  let e := squareHeightFibreShiftEquiv a t hm s hI hs
  have hp := zeroWindingPMF_one_exteriorFibre_planar_probability hD s (e '' A)
  change p (completionState hD s '' (e '' A)) / p F = _ at hp
  change (p ((completionState hD s ∘ e) '' A) / p F).toReal = _
  have hImage : (completionState hD s ∘ e) '' A = completionState hD s '' (e '' A) :=
    (Set.image_image (completionState hD s) e A).symm
  rw [hImage, hp, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    planarSignedUniformMeasure_real_eq_natCard_div, ← Nat.card_congr e,
    ← Nat.card_congr (Equiv.Set.image e A e.injective)]

/-- The flat-exterior square law supplies the conditional probability of the
same square event in the periodized state. The observed height is read in
its original position relative to the translated square. -/
theorem squareLaw_eq_periodicExterior_probability [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D) (a t : ℤ) {m : ℤ} (hm : 0 ≤ m)
    (s : ZeroWindingEnvironment L × Bool)
    (hI : planarInterior D = squareEvenDomainFaces (a + t) m \ squareEvenBoundary (a + t) m)
    (hs : twoGaugeHeight s = flatOddHeight)
    (hbox : ∀ v ∈ squareEvenDomainFaces (a + t) m,
      1 ≤ v.1 ∧ v.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ v.2 ∧ v.2 ≤ (L : ℤ) - 2)
    (P : (Lattice → ℤ) → Prop)
    (hP : ∀ (f g : Lattice → ℤ), (∀ z ∈ squareEvenDomainFaces a m, f z = g z) → (P f ↔ P g)) :
    letI : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
    letI : Admissible (squareEvenZeroBoundary a m).data := squareEvenZeroBoundary_admissible a m hm
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let E := {b : ZeroWindingState L | P (fun z => twoGaugeHeight b.1 (z + (t, t)))}
    let F := polarExteriorFibre D (squareIceAuxiliaryState s)
    (p (E ∩ F) / p F).toReal =
      (planarSignedUniformMeasure (squareEvenZeroBoundary a m).data).real
        {g | P (squareEvenZeroBoundaryEquiv_flatExterior a hm g).1} := by
  let _ : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
  let _ : Admissible (squareEvenZeroBoundary a m).data := squareEvenZeroBoundary_admissible a m hm
  let μ := zeroWindingPMF L 1 le_rfl
  let E := {b : ZeroWindingState L | P (fun z => twoGaugeHeight b.1 (z + (t, t)))}
  let F := polarExteriorFibre D (squareIceAuxiliaryState s)
  let A := {g : SignedHom (squareEvenZeroBoundary a m).data | P (squareEvenZeroBoundaryEquiv_flatExterior a hm g).1}
  let e := squareHeightFibreShiftEquiv a t hm s hI hs
  let ψ := planarHeightFibreEquiv_squareIceAuxiliaryFibre hD s
  have hP' (g : SignedHom (squareEvenZeroBoundary a m).data) :
      (ψ (e g)).1 ∈ E ↔ g ∈ A := by
    change P (fun z => twoGaugeHeight (completionState hD s (e g)).1 (z + diagonalShift t)) ↔
      P (squareEvenZeroBoundaryEquiv_flatExterior a hm g).1
    apply hP
    intro z hz
    rw [twoGaugeHeight_completionState, period_rep_of_square_face hbox hz]
    exact squareHeightFibreShiftEquiv_apply hm s hI hs g z
  have himage : (completionState hD s ∘ e) '' A = (E ∩ F) ∩ μ.support := by
    ext b
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨(hP' g).mpr hg, (ψ (e g)).2.1⟩, (ψ (e g)).2.2⟩
    · intro hb
      let v : (F ∩ μ.support : Set (ZeroWindingState L)) := ⟨b, hb.1.2, hb.2⟩
      let g := (e.trans ψ).symm v
      have hg : ψ (e g) = v := (e.trans ψ).apply_symm_apply v
      exact ⟨g, (hP' g).mp (by rw [hg]; exact hb.1.1), congrArg Subtype.val hg⟩
  have hrestrict : μ.toOuterMeasure (E ∩ F) = μ.toOuterMeasure ((E ∩ F) ∩ μ.support) := by
    apply μ.toOuterMeasure_apply_eq_of_inter_support_eq
    rw [Set.inter_assoc (E ∩ F) μ.support μ.support, Set.inter_self]
  change (μ.toOuterMeasure (E ∩ F) / μ.toOuterMeasure F).toReal = _
  rw [hrestrict, ← himage]
  exact squareHeightFibreShiftEquiv_probability hD a t hm s hI hs A

/-- The flat-square height estimate bounds the probability of a positive
circuit surrounding a negative circuit in the real annulus, on the same
periodic square-ice exterior event. -/
theorem flatSquareCircuitProbability_le_periodicExterior_alternatingCircuits
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) (n : ℕ) (t : ℤ)
    (s : ZeroWindingEnvironment L × Bool)
    (hI : planarInterior D =
      squareEvenDomainFaces (-2 * (n : ℤ) - 1 + t) (4 * (n : ℤ) + 1) \
        squareEvenBoundary (-2 * (n : ℤ) - 1 + t) (4 * (n : ℤ) + 1))
    (hs : twoGaugeHeight s = flatOddHeight)
    (hbox : ∀ v ∈ squareEvenDomainFaces (-2 * (n : ℤ) - 1 + t) (4 * (n : ℤ) + 1),
      1 ≤ v.1 ∧ v.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ v.2 ∧ v.2 ≤ (L : ℤ) - 2)
    {r : ℝ} (hr₀ : 4 ≤ r) (hr : (n : ℝ) - 1 < r) (hr' : r ≤ n)
    {x : ℝ × ℝ} (hx : dist x 0 ≤ 2) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let F := polarExteriorFibre D (squareIceAuxiliaryState s)
    let E := {b : ZeroWindingState L | continuousNestedCircuit
      (fun z => twoGaugeHeight b.1 (z + (t, t))) x r (2 * r) 1 (-1)}
    flatSquareCircuitProbability (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1) (by omega)
      ((n : ℝ) - 1 / 2) (2 * (n : ℝ)) 102 ≤ (p (E ∩ F) / p F).toReal := by
  let a : ℤ := -2 * (n : ℤ) - 1
  let m : ℤ := 4 * (n : ℤ) + 1
  have hm : 0 ≤ m := by dsimp [m]; omega
  let _ : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
  let _ : Admissible (squareEvenZeroBoundary a m).data := squareEvenZeroBoundary_admissible a m hm
  let μ := zeroWindingPMF L 1 le_rfl
  let F := polarExteriorFibre D (squareIceAuxiliaryState s)
  let E := {b : ZeroWindingState L | continuousNestedCircuit
    (fun z => twoGaugeHeight b.1 (z + (t, t))) x r (2 * r) 1 (-1)}
  let C := positiveSquareAnnulusCircuitEvent (squareEvenDomainFaces a m)
    ((n : ℝ) - 1 / 2) (2 * (n : ℝ)) 100
  let A : Set (SignedHom (squareEvenZeroBoundary a m).data) := (fun g => g.1) ⁻¹' C
  let e := squareHeightFibreShiftEquiv a t hm s hI hs
  have hsub : (completionState hD s ∘ e) '' A ⊆ E ∩ F := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨?_, completionState_mem_exteriorFibre hD s (e g)⟩
    apply continuousNestedCircuit_of_square_height100 hr₀ hr hr' hx g hg
    intro u hu
    change twoGaugeHeight (completionState hD s (e g)).1 (u + diagonalShift t) = _
    rw [twoGaugeHeight_completionState, period_rep_of_square_face hbox hu,
      squareHeightFibreShiftEquiv_apply hm s hI hs g u]
    exact squareHeightOf_eq hm g hu
  have hF := zeroWindingPMF_one_exteriorFibre_pos D s
  have hfin : μ.toOuterMeasure (E ∩ F) / μ.toOuterMeasure F ≠ ∞ :=
    ENNReal.div_ne_top (CircuitBoundReduction.pmf_toOuterMeasure_ne_top μ _) hF.ne'
  change flatSquareCircuitProbability a m hm ((n : ℝ) - 1 / 2) (2 * (n : ℝ)) 102 ≤
    (μ.toOuterMeasure (E ∩ F) / μ.toOuterMeasure F).toReal
  calc
    _ ≤ (planarSignedUniformMeasure (squareEvenZeroBoundary a m).data).real A :=
      flatSquareCircuitProbability_le_outer a m hm ((n : ℝ) - 1 / 2) (2 * (n : ℝ)) 100
    _ = (μ.toOuterMeasure ((completionState hD s ∘ e) '' A) / μ.toOuterMeasure F).toReal :=
      (squareHeightFibreShiftEquiv_probability hD a t hm s hI hs A).symm
    _ ≤ (μ.toOuterMeasure (E ∩ F) / μ.toOuterMeasure F).toReal :=
      ENNReal.toReal_mono hfin (ENNReal.div_le_div_right (measure_mono hsub) _)

end
end SquareIce.RaySpinka.DCKMOBoundaryPushing
