import SquareIce.DKKLM.Annulus.ExteriorCircuitBound
import SquareIce.DKKLM.Circuit.Translation
import SquareIce.DKKLM.Plane.SpinTranslation
import SquareIce.DKKLM.Square.PeriodicCircuitLaw
import SquareIce.DKKLM.Square.PolarWindow
import SquareIce.DKKLM.Square.LowCircuit
import SquareIce.DCKMO.Circuit.GeneratedDomainApplication

set_option autoImplicit false
set_option warningAsError true

/-!
# The single-circuit lower bound from DCKMO

The height estimate of Duminil-Copin, Karrila, Manolescu and Oulamara,
DOI 10.4171/jems/1436, Theorem 1.4, is the finite-volume input.
Using the height margins, we fit the annulus of the alternating pair
strictly inside the flat square. This lets us apply the comparison of
DKKLM, arXiv:2603.06268v1, (298)–(304).
-/

open scoped Classical ENNReal Topology
open Filter MeasureTheory Set
open SquareIce Environment.Torus InfiniteVolume
open SquareIce.PartialCircuitBlocking

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

open Client Entropy M7 DKKLMPolarExplored GeometricPartialCircuit
open DKKLMExteriorCircuit
open RaySpinka.DCKMOBoundaryPushing RaySpinka.DCKMOBoundaryPushing.GeneratedApplication
open RaySpinkaPlanarFKG RaySpinka.SignedCrossingSign
open GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry
open ComponentTranslation SmallScaleWitnesses

private theorem exists_flat_window_negativeCircuit_lower (k n : ℕ) (hk : 2 * n + 4 ≤ k)
    (x : ℝ × ℝ) (hx : dist x 0 ≤ 2) {r : ℝ} (hr₀ : 4 ≤ r) (hr : r ≤ n) {δ : ℝ}
    (hδ : 0 < δ)
    (hflat : δ ≤ flatSquareCircuitProbability (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1) (by omega)
      ((n : ℝ) - 1 / 2) (2 * (n : ℝ)) 102) :
    let L := 2 * (k + 1)
    let t : ℤ := 2 * (n : ℤ) + 4
    let y := Pick.toReal (t, t) + x
    let R := 2 * (n : ℝ) - 7
    ∃ (β : List Lattice) (D : PolarDomain L),
      annulusExteriorCircuit? flatOddHeight y r R = some β ∧
      InteriorInFundamentalSquare D ∧ CircuitBoundaryGeometry D β ∧
      (∀ v ∈ D.interior, dist (Pick.toReal (vertexRep L v)) y ≤ R) ∧
      let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
      let Q := positiveBoundaryPreimage (L := L) β
      ENNReal.ofReal δ ≤ p (Q ∩ includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent D y r R) / p Q := by
  let L := 2 * (k + 1)
  let t : ℤ := 2 * (n : ℤ) + 4
  let a := -2 * (n : ℤ) - 1 + t
  let m := 4 * n + 1
  let y := Pick.toReal (t, t) + x
  let R := 2 * (n : ℝ) - 7
  let _ : NeZero L := inferInstanceAs (NeZero (2 * (k + 1)))
  let _ : Nonempty (ZeroWindingEnvironment L) := inferInstanceAs (Nonempty (ZeroWindingEnvironment (2 * (k + 1))))
  have hL : Even L := even_two_mul _
  have hm : Odd m := ⟨2 * n, by dsimp [m]; omega⟩
  have hbox (z : Lattice) (hz : z ∈ squareEvenDomainFaces a (m : ℤ)) :
      1 ≤ z.1 ∧ z.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ z.2 ∧ z.2 ≤ (L : ℤ) - 2 := by
    simp only [squareEvenDomainFaces, squareFaces, squareOuterEvenFaces, mem_union, mem_ofPred_eq] at hz
    rcases hz with hz | ⟨_, hz | hz⟩ <;>
      dsimp [a, m, t, L] at * <;> omega
  have hregion (z : Lattice) (hz : dist (Pick.toReal z) y ≤ R) :
      a < z.1 ∧ z.1 < a + (m : ℤ) ∧ a < z.2 ∧ z.2 < a + (m : ℤ) := by
    have hx' : |x.1| ≤ 2 ∧ |x.2| ≤ 2 := by
      simpa only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] using hx
    have hz' : |(z.1 : ℝ) - ((t : ℝ) + x.1)| ≤ R ∧ |(z.2 : ℝ) - ((t : ℝ) + x.2)| ≤ R := by
      simpa only [y, Pick.toReal, Prod.dist_eq, Real.dist_eq, Prod.fst_add, Prod.snd_add, max_le_iff] using hz
    obtain ⟨⟨hx₁, hx₂⟩, ⟨hx₃, hx₄⟩⟩ := (and_congr (abs_le : _ ↔ _) abs_le).mp hx'
    obtain ⟨⟨hz₁, hz₂⟩, ⟨hz₃, hz₄⟩⟩ := (and_congr (abs_le : _ ↔ _) abs_le).mp hz'
    dsimp [R] at hz₁ hz₂ hz₃ hz₄
    have hleft : (a : ℝ) = -2 * (n : ℝ) - 1 + (t : ℝ) := by push_cast [a]; ring
    have hright : ((a + (m : ℤ) : ℤ) : ℝ) = 2 * (n : ℝ) + t := by push_cast [m, hleft]; ring
    exact ⟨by exact_mod_cast (show (a : ℝ) < z.1 by linarith),
      by exact_mod_cast (show (z.1 : ℝ) < ((a + (m : ℤ) : ℤ) : ℝ) by linarith),
      by exact_mod_cast (show (a : ℝ) < z.2 by linarith),
      by exact_mod_cast (show (z.2 : ℝ) < ((a + (m : ℤ) : ℤ) : ℝ) by linarith)⟩
  have hregion' (z : Lattice) (hz : dist (Pick.toReal z) y ≤ R) :
      z ∈ squareEvenDomainFaces a (m : ℤ) \ squareEvenBoundary a (m : ℤ) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hregion z hz
    refine ⟨Or.inl ⟨h₁.le, h₂.le, h₃.le, h₄.le⟩, ?_⟩
    rintro (⟨_, h | h⟩ | ⟨⟨_, h⟩, _⟩)
    · rcases h.1 with h | h <;> omega
    · rcases h.1 with h | h <;> omega
    · omega
  have hbox' (z : Lattice) (hz : dist (Pick.toReal z) y ≤ R) := hbox z (hregion' z hz).1
  let g := (squareEvenZeroBoundaryEquiv_flatExterior a (show 0 ≤ (m : ℤ) by positivity)).symm
    ⟨flatOddHeight, flatOddHeight_oneLipschitz, fun _ _ => rfl⟩
  have C : SignedAgreementCircuit flatOddHeight 1 (squareEvenBoundaryWalk a m) :=
    LowCircuit.signedAgreementCircuit_squareEvenBoundaryWalk_one hm flatOddHeight g (fun _ _ => rfl)
  obtain ⟨M, hM, _, hI⟩ := exists_squareEvenBoundary_polarWindow hL hm C hbox
  have hMinside (v : Vertex L) (hv : dist (Pick.toReal (vertexRep L v)) y ≤ R) : v ∈ M.interior := by
    have hh : vertexRep L v ∈ planarInterior M := hI.symm ▸ hregion' (vertexRep L v) hv
    simpa only [PolarDomain.Inside, vertexMod_vertexRep] using hh.1
  let s : ZeroWindingEnvironment L × Bool := (FiniteComponentFlipDLR.flatOddSample (k + 1), false)
  have hs : twoGaugeHeight s = flatOddHeight := by
    rw [show twoGaugeHeight s = twoGaugeHeight (FiniteComponentFlipDLR.flatOddSample (k + 1), false) from rfl,
      twoGaugeHeight_false]
    exact (FlatStar.normalizedHeight_periodicLift_eq_zeroWindingHeight _ _).symm.trans
      (FiniteComponentFlipDLR.normalizedHeight_flatOddSample (k + 1))
  have hI' : planarInterior M = squareEvenDomainFaces a (4 * (n : ℤ) + 1) \
      squareEvenBoundary a (4 * (n : ℤ) + 1) := by
    simpa only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hI
  have hbox'' (z : Lattice) (hz : z ∈ squareEvenDomainFaces a (4 * (n : ℤ) + 1)) :=
    hbox z (by simpa only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hz)
  have hprob := flatSquareCircuitProbability_le_periodicExterior_alternatingCircuits hM n t s hI' hs
    hbox'' hr₀ hr (le_refl R) hx
  let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
  let E := e8WindowExteriorFibre M (includeZeroWinding (squareIceAuxiliaryState s))
  let V := includeZeroWinding ⁻¹' E
  let A : Set (ZeroWindingState L) := {b |
    continuousNestedCircuit (gaugeHeight (includeZeroWinding b).1) y r R 1 (-1)}
  let T : Set (ZeroWindingState L) := {b |
    continuousNestedCircuit (fun z => twoGaugeHeight b.1 ((t, t) + z)) x r R 1 (-1)}
  have hV : 0 < p V := zeroWindingPMF_one_exteriorFibre_pos M s
  have hTA : T ⊆ A := by
    intro b hb
    change continuousNestedCircuit (gaugeHeight (includeZeroWinding b).1) y r R 1 (-1)
    rw [gaugeHeight_includeZeroWinding_eq_twoGaugeHeight]
    exact continuousNestedCircuit_translate (show EvenFace (t, t) from ⟨t, rfl⟩) hb
  have hfin : p (A ∩ V) / p V ≠ ∞ := ENNReal.div_ne_top
    (CircuitBoundReduction.pmf_toOuterMeasure_ne_top (zeroWindingPMF L 1 le_rfl) _) hV.ne'
  have hbound : ENNReal.ofReal δ ≤ p (A ∩ V) / p V := by
    rw [← ENNReal.ofReal_toReal hfin]
    apply ENNReal.ofReal_le_ofReal
    exact (hflat.trans hprob).trans (ENNReal.toReal_mono hfin
      (ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left V hTA)) _))
  have hnonempty : (A ∩ V).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro h
    rw [h, measure_empty, ENNReal.zero_div] at hbound
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hδ)) hbound
  obtain ⟨b, hb, _⟩ := hnonempty
  have hr₁ : 1 ≤ r := by linarith
  obtain ⟨γ, _, _, _, hsel, _⟩ := annulusExteriorCircuit_some_of_continuousNestedCircuit hr₁ hb
  have hExt (D : PolarDomain L) (hD : ∀ v ∈ D.interior, dist (Pick.toReal (vertexRep L v)) y ≤ R) :
      IsE8WindowExteriorEvent D E := by
    have hsub : D.interior ⊆ M.interior := fun v hv => hMinside v (hD v hv)
    intro u v hh he
    exact isE8WindowExteriorEvent_fibre M _ (fun z hz => hh z (fun hi => hz (hsub hi)))
      (fun q hq => he q (fun hi => hq ⟨hsub hi.1, hsub hi.2⟩))
  obtain ⟨β, D, hβ, hD, G, hi, hc⟩ :=
    exists_flat_covering_window_negativeCircuit_ge hL hr₁ hbox' E hExt hsel
  exact ⟨β, D, hβ, hD, G, hi, hbound.trans (hc hV)⟩

private theorem mem_annulusEvenFaces_translate {a z : Lattice} (ha : EvenFace a)
    (x : ℝ × ℝ) (r R : ℝ) :
    a + z ∈ annulusEvenFaces (Pick.toReal a + x) r R ↔ z ∈ annulusEvenFaces x r R := by
  have he : EvenFace (a + z) ↔ EvenFace z := by simpa only [add_comm a z] using evenFace_add_iff (x := z) ha
  rw [mem_annulusEvenFaces, mem_annulusEvenFaces, he]
  simp only [Pick.toReal, Prod.dist_eq, Real.dist_eq, Prod.fst_add, Prod.snd_add, Int.cast_add,
    add_sub_add_left_eq_sub]

private theorem planeAnnularCircuitEvent_translate_of_evenSpin_eq {a : Lattice} (ha : EvenFace a)
    {s t : PlaneSpinState} (he : ∀ z, EvenFace z → evenSpin (planeHeight t) (a + z) = evenSpin (planeHeight s) z)
    {x : ℝ × ℝ} {r R : ℝ} {κ : ℤ} (hs : s ∈ planeAnnularCircuitEvent x r R κ) :
    t ∈ planeAnnularCircuitEvent (Pick.toReal a + x) r R κ := by
  obtain ⟨γ, C, hAnn, hx⟩ := hs
  let D := C.translate ha (fun z _ hz => he z hz)
  refine ⟨_, D, ?_, (mem_boundedComplementInterior_agreementCircuitPolygon_translate C a D).mpr hx⟩
  rw [agreementCircuitPolygon_boundary_translate C a D]
  rintro _ ⟨z, hz, rfl⟩
  exact (mem_realSquareAnnulus_add_iff _ _ _ _ _).mpr (hAnn hz)

private theorem planeSpinTranslate_preimage_planeAnnularCircuitEvent {a : Lattice} (ha : EvenFace a)
    (x : ℝ × ℝ) (r R : ℝ) (κ : ℤ) :
    planeSpinTranslate a ⁻¹' planeAnnularCircuitEvent x r R κ =
      planeAnnularCircuitEvent (Pick.toReal a + x) r R κ := by
  ext ω
  constructor
  · exact planeAnnularCircuitEvent_translate_of_evenSpin_eq ha
      (fun _ hz => (evenSpin_planeSpinTranslate ha ω hz).symm)
  · have hn : EvenFace (-a) := SquareIce.ComponentBandBridge.evenFace_neg ha
    intro hω
    have h := planeAnnularCircuitEvent_translate_of_evenSpin_eq (t := planeSpinTranslate a ω) hn
      (fun z hz => by rw [evenSpin_planeSpinTranslate ha ω (evenFace_add hn hz), add_neg_cancel_left]) hω
    change planeSpinTranslate a ω ∈ planeAnnularCircuitEvent x r R κ
    simpa only [Pick.toReal, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, ← Prod.neg_mk, neg_add_cancel_left] using h

private theorem measurableSet_preimage_planeSpinTranslate_exterior {a : Lattice} (ha : EvenFace a)
    {x : ℝ × ℝ} {R : ℝ} {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E) :
    MeasurableSet[annulusExteriorSigma (annulusEvenFaces (Pick.toReal a + x) 0 R)] (planeSpinTranslate a ⁻¹' E) := by
  let S := annulusEvenFaces x 0 R
  let T := annulusEvenFaces (Pick.toReal a + x) 0 R
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  let j (z : {z : Lattice // EvenFace z ∧ z ∉ S}) : {z : Lattice // EvenFace z ∧ z ∉ T} :=
    ⟨a + z.1, evenFace_add ha z.2.1, fun h => z.2.2 ((mem_annulusEvenFaces_translate ha x 0 R).mp h)⟩
  let f (p : {z : Lattice // EvenFace z ∧ z ∉ T} → Bool)
      (z : {z : Lattice // EvenFace z ∧ z ∉ S}) := p (j z)
  have hf : Measurable f := measurable_pi_lambda _ (fun z => measurable_pi_apply (j z))
  refine MeasurableSpace.measurableSet_comap.mpr ⟨f ⁻¹' B, hf hB, ?_⟩
  ext ω
  have he : f (exteriorEvenSpinField T ω) = exteriorEvenSpinField S (planeSpinTranslate a ω) := by
    funext z
    exact (planeSpin_planeSpinTranslate ha ω z.2.1).symm
  exact Iff.of_eq (congrArg (· ∈ B) he)

private theorem measure_planeAnnularCircuitEvent_lower_translate
    (H : RectangularTorusLimitInput) {a : Lattice} (ha : EvenFace a) (x : ℝ × ℝ) (r R : ℝ)
    (κ : ℤ) (δ : ℝ)
    (hlower : ∀ E : Set PlaneSpinState, MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E →
      let μ : Measure PlaneSpinState := planeSpinLaw H.law
      ENNReal.ofReal δ * μ E ≤ μ (E ∩ planeAnnularCircuitEvent x r R κ))
    {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces (Pick.toReal a + x) 0 R)] E) :
    let μ : Measure PlaneSpinState := planeSpinLaw H.law
    ENNReal.ofReal δ * μ E ≤ μ (E ∩ planeAnnularCircuitEvent (Pick.toReal a + x) r R κ) := by
  let V := planeSpinTranslate (-a) ⁻¹' E
  have hn : EvenFace (-a) := SquareIce.ComponentBandBridge.evenFace_neg ha
  have hy : Pick.toReal (-a) + (Pick.toReal a + x) = x := by
    simp [Pick.toReal, Prod.ext_iff]
  have hV : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] V := by
    have h := measurableSet_preimage_planeSpinTranslate_exterior hn hE
    rw [hy] at h
    exact h
  have hVm : MeasurableSet V := by
    obtain ⟨B, hB, hEq⟩ := MeasurableSpace.measurableSet_comap.mp hV
    rw [← hEq]
    exact measurable_exteriorEvenSpinField _ hB
  have hpre : planeSpinTranslate a ⁻¹' V = E := by
    obtain ⟨B, hB, hEq⟩ := MeasurableSpace.measurableSet_comap.mp hE
    dsimp only [V]
    rw [← hEq]
    ext ω
    have he : exteriorEvenSpinField (annulusEvenFaces (Pick.toReal a + x) 0 R)
          (planeSpinTranslate (-a) (planeSpinTranslate a ω)) =
        exteriorEvenSpinField (annulusEvenFaces (Pick.toReal a + x) 0 R) ω := by
      funext z
      change planeSpin (planeSpinTranslate (-a) (planeSpinTranslate a ω)) z.1 = planeSpin ω z.1
      rw [planeSpin_planeSpinTranslate hn _ z.2.1,
        planeSpin_planeSpinTranslate ha ω (evenFace_add hn z.2.1), add_neg_cancel_left]
    exact Iff.of_eq (congrArg (· ∈ B) he)
  have ht : Tendsto (torusProbability ∘ id) atTop (𝓝 H.law) := by
    simpa only [Function.comp_id] using H.torus_tendsto
  have hp := measurePreserving_planeSpinTranslate a (measurePreserving_translate_of_torus_cluster ht a)
  have h := hlower V hV
  dsimp only at h
  rwa [← hp.measure_preimage hVm.nullMeasurableSet,
    ← hp.measure_preimage (hVm.inter (measurableSet_planeAnnularCircuitEvent x r R κ)).nullMeasurableSet,
    Set.preimage_inter, hpre, planeSpinTranslate_preimage_planeAnnularCircuitEvent ha] at h

/-- DKKLM Corollary 16.6 at square ice, for all sufficiently large radii,
from the height-102 circuit bound on the flat square. The lower bound is
uniform in the centre, the sign and the exterior spin observation. -/
theorem exists_measure_planeAnnularCircuitEvent_lower_of_flatSquare
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hflat : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c ≤ flatSquareCircuitProbability (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1) (by omega)
        ((n : ℝ) - 1 / 2) (2 * (n : ℝ)) 102) :
    ∃ (N : ℕ) (δ : ℝ), δ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → (N : ℝ) < r → ∀ (κ : ℤ), (κ = 1 ∨ κ = -1) →
        ∀ E : Set PlaneSpinState, MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
          let μ : Measure PlaneSpinState := planeSpinLaw H.law
          ENNReal.ofReal δ * μ E ≤ μ (E ∩ planeAnnularCircuitEvent x r (2 * r) κ) := by
  obtain ⟨c, hc, N, hcflat⟩ := hflat
  let δ := min c (1 / 2)
  have hδ : 0 < δ := lt_min hc (by norm_num)
  have hδ' : δ < 1 := (min_le_right c (1 / 2)).trans_lt (by norm_num)
  refine ⟨N, δ, ⟨hδ, hδ'⟩, ?_⟩
  intro x r hr₀ hrN κ hκ E hE
  let n := ⌈r⌉₊
  let R := 2 * (n : ℝ) - 7
  let t : ℤ := 2 * (n : ℤ) + 4
  let w : Lattice := (2 * ⌊x.1 / 2⌋, 2 * ⌊x.2 / 2⌋)
  let x₀ := x - Pick.toReal w
  let y := Pick.toReal (t, t) + x₀
  have hx₀ : dist x₀ 0 ≤ 2 := by
    simp only [x₀, w, Pick.toReal, Prod.dist_eq, Real.dist_eq, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_zero, Prod.snd_zero, Int.cast_mul, Int.cast_ofNat, sub_zero, max_le_iff, abs_le]
    exact ⟨⟨by linarith [Int.floor_le (x.1 / 2)], by linarith [Int.lt_floor_add_one (x.1 / 2)]⟩,
      ⟨by linarith [Int.floor_le (x.2 / 2)], by linarith [Int.lt_floor_add_one (x.2 / 2)]⟩⟩
  have hr : r ≤ n := Nat.le_ceil r
  have hN : N ≤ n := by exact_mod_cast hrN.le.trans hr
  have hR : R ≤ 2 * r := by
    dsimp only [R, n]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ r by linarith)]
  have hflat := (min_le_left c (1 / 2)).trans (hcflat n hN)
  obtain ⟨β, _, hβ, _, _, _, _⟩ := exists_flat_window_negativeCircuit_lower (2 * n + 4) n le_rfl
    x₀ hx₀ hr₀ hr hδ hflat
  have hβS : β.toFinset ⊆ annulusEvenFaces y 0 R := by
    obtain ⟨C, hAnn⟩ := annulusExteriorCircuit_spec hβ
    intro z hz
    have hz' := List.mem_toFinset.mp hz
    refine (mem_annulusEvenFaces y 0 R z).mpr ⟨evenFace_mem_signedAgreementPath C.path hz', dist_nonneg, ?_⟩
    change dist (Pick.toReal z) y ≤ R
    exact (show dist (Pick.toReal z) y ≤ R from by
      simpa only [Prod.dist_eq, Real.dist_eq] using
        (hAnn (toReal_mem_agreementCircuitPolygon_boundary_of_mem C hz')).2)
  have hlim : ∀ᶠ k : ℕ in atTop, let L := 2 * (k + 1)
      ∃ (D : PolarDomain L), InteriorInFundamentalSquare D ∧ CircuitBoundaryGeometry D β ∧
        (∀ v ∈ D.interior, dist (Pick.toReal (vertexRep L v)) y ≤ R) ∧
        let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
        let Q := positiveBoundaryPreimage (L := L) β
        ENNReal.ofReal δ ≤ p (Q ∩ includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent D y r R) / p Q := by
    filter_upwards [eventually_ge_atTop (2 * n + 4)] with k hk
    obtain ⟨γ, D, hγ, hD, G, hi, hb⟩ := exists_flat_window_negativeCircuit_lower k n hk x₀ hx₀ hr₀ hr hδ hflat
    have he : γ = β := Option.some.inj (hγ.symm.trans hβ)
    subst γ
    exact ⟨D, hD, G, hi, hb⟩
  let a := w - (t, t)
  have ha : EvenFace a := ⟨⌊x.1 / 2⌋ + ⌊x.2 / 2⌋ - t, by dsimp [a, w]; ring⟩
  have hy : Pick.toReal a + y = x := by
    apply Prod.ext <;> simp [a, y, x₀, Pick.toReal] <;> ring
  have hs : annulusEvenFaces x 0 R ⊆ annulusEvenFaces x 0 (2 * r) := by
    intro z hz
    obtain ⟨he, hlo, hhi⟩ := (mem_annulusEvenFaces x 0 R z).mp hz
    exact (mem_annulusEvenFaces x 0 (2 * r) z).mpr ⟨he, hlo, hhi.trans hR⟩
  have hEx := annulusExteriorSigma_antitone hs E hE
  rw [← hy] at hEx
  have hlo := measure_planeAnnularCircuitEvent_lower_translate H ha y r R κ δ
    (fun F hF => measure_planeAnnularCircuitEvent_lower_of_positive_boundary H U y r R β hβS
      hδ hδ'.le hlim κ hκ hF) hEx
  dsimp only at hlo
  rw [hy] at hlo
  refine hlo.trans (measure_mono (inter_subset_inter_right E ?_))
  rintro ω ⟨γ, C, hAnn, hx⟩
  exact ⟨γ, C, (fun z hz => ⟨(hAnn hz).1, (hAnn hz).2.trans hR⟩), hx⟩

/-- The cited case of DCKMO Theorem 1.4 supplies the flat-square bound. -/
theorem exists_measure_planeAnnularCircuitEvent_lower_of_dckmo
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hDCKMO : DCKMOGeneratedDomainCircuitInput) :
    ∃ (N : ℕ) (δ : ℝ), δ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → (N : ℝ) < r → ∀ (κ : ℤ), (κ = 1 ∨ κ = -1) →
        ∀ E : Set PlaneSpinState, MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
          let μ : Measure PlaneSpinState := planeSpinLaw H.law
          ENNReal.ofReal δ * μ E ≤ μ (E ∩ planeAnnularCircuitEvent x r (2 * r) κ) :=
  exists_measure_planeAnnularCircuitEvent_lower_of_flatSquare H U
    (exists_pos_flatSquareCircuitProbability_height102_of_dckmo hDCKMO)

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
