import SquareIce.Analysis.O2NativeCelwideTwoCircuitLocalizationClosed
import SquareIce.Components.ActualNormalizedSourceEnergy
import SquareIce.Components.CoherentComponentSigns

/-! # Second moments supplied by opposite signed circuits -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory Filter Set Classical

namespace SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment

open SquareIce Components InfiniteVolume TorusLimit
open ComponentBandBridge ComponentBandBridge.ComponentNormalized
open ComponentBandBridge.ComponentConditionalOrthogonality
open ComponentBandBridge.PhysicalComponentConditionalMoments
open ComponentBandBridge.ActualNormalizedSourceEnergy
open ComponentBandBridge.CompatibleO1
open ComponentBandBridge.CompatibleO1.CoherentE3
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.Analysis.O2NativeCelwideTwoCircuit

noncomputable section

/-- The seven native bands covering `(2^(k-1), 2^(k+6)]`. -/
def ratio128Levels (k : ℕ) : Finset ℕ := Finset.Ico k (k + 7)

/-- The natural inner scale used for the seven bands beginning at `k`. -/
def ratio128Scale (k : ℕ) : ℕ := 2 ^ (k - 1)

/-- Exact cast of the natural manuscript scale to the first native band. -/
lemma cast_ratio128Scale (k : ℕ) (hk : 1 ≤ k) :
    (ratio128Scale k : ℝ) = dyadicScale k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [ratio128Scale, dyadicScale, Nat.cast_pow, pow_succ]

/-- The outer radius after seven bands is exactly `128` times the inner one. -/
lemma ratio128Scale_outer (k : ℕ) (hk : 1 ≤ k) :
    128 * (ratio128Scale k : ℝ) = dyadicScale (k + 7) := by
  rw [cast_ratio128Scale k hk]
  unfold dyadicScale
  rw [pow_add]
  norm_num
  ring

lemma sixteen_le_ratio128Scale (k : ℕ) (hk : 5 ≤ k) :
    16 ≤ ratio128Scale k := by
  have hpow : 2 ^ 4 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  simpa [ratio128Scale] using hpow

/-- One active rooted component contributes its own raw potential square to
 the duplicate-free rooted shell energy. -/
theorem sq_componentPotentialOrZero_le_rootedShellEnergy_of_active
    {h : Lattice → ℤ} {s : Finset Lattice} (a : s) {x : Lattice} {R L : ℝ}
    (ha : RootedActive h a.1 x R L) :
    (componentPotentialOrZero h a.1 x : ℝ) ^ 2 ≤
      rootedShellEnergy h s x R L := by
  classical
  let c : RootedComponentClass h s := Quotient.mk (rootedSeedSetoid h s) a
  have hc : RootedClassActive h s c x R L :=
    (rootedClassActive_mk a x R L).mpr ha
  have hp : componentPotentialOrZero h (rootedClassRepresentative c) x =
      componentPotentialOrZero h a.1 x := by
    exact componentPotentialOrZero_eq_of_complementComponent_eq
      (rootedClassRepresentative_mk_component a).symm x
  have hone : (componentPotentialOrZero h a.1 x : ℝ) ^ 2 ≤
      if RootedClassActive h s c x R L then
        (componentPotentialOrZero h (rootedClassRepresentative c) x : ℝ) ^ 2
      else 0 := by
    rw [if_pos hc, hp]
  unfold rootedShellEnergy
  apply hone.trans
  exact Finset.single_le_sum
    (f := fun d : RootedComponentClass h s =>
      if RootedClassActive h s d x R L then
        (componentPotentialOrZero h (rootedClassRepresentative d) x : ℝ) ^ 2
      else 0)
    (fun d _hd => by split_ifs <;> positivity)
    (Finset.mem_univ c)

/-- A native active component with centre square at least four forces the
physical same-scale moment to be at least four. -/
theorem four_le_physicalSameScaleMoment_of_good_of_isActiveAt
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (i : OddFaceIndex) (x : Lattice) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicCylinder D hfinite n n x x) ω)
    (hactive : (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω)
    (hfour : 4 ≤ (componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ) ^ 2) :
    4 ≤ physicalSameScaleMoment D hfinite n x x ω := by
  classical
  let s := commonDyadicCylinder D hfinite n n x x
  let r := rootedSeedCandidates x ((2 : ℝ) ^ n)
  have hi : i ∈ s := by
    apply Finset.mem_union_left _
    exact (AEActualBandData.dyadicBand D hfinite n).mem_seedBoxCandidates_of_active
      hactive
  have hs : s.image (fun j : OddFaceIndex => j.1) = r := by
    dsimp only [s, r]
    rw [show commonDyadicCylinder D hfinite n n x x =
        (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates x by
      simp [commonDyadicCylinder]]
    exact image_dyadicCandidates_eq_rooted D hfinite n x
  have hr : r = rootedSeedCandidates x (2 * dyadicScale n) := by
    dsimp only [r]
    rw [two_mul_dyadicScale]
  have hir : i.1 ∈ r := by
    rw [← hs]
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  let a : r := ⟨i.1, hir⟩
  have ha : RootedActive (normalizedHeight ω) a.1 x
      (dyadicScale n) (2 * dyadicScale n) := by
    apply (rootedActive_iff_radiusActiveAt i x (dyadicScale n)).mpr
    exact hactive
  rw [physicalSameScaleMoment_of_good D hfinite n x x hgood,
    componentMoment_eq_rootedShellEnergy hs hr hgood]
  exact hfour.trans (sq_componentPotentialOrZero_le_rootedShellEnergy_of_active a ha)

/-- Exact corrected coherent-sign identity for the literal original second
moment at an arbitrary centre. -/
theorem coherent_integral_originalSecondMoment_eq_physical
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice) :
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) =
      ∫ ω, physicalSameScaleMoment D hfinite n x x ω ∂D.π := by
  classical
  let B := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite n n x x
  let F := conditionalBandObservable (dyadicScale n) s x
  let G : SelectedSignObservable s (((s.card : ℝ) * (2 * |dyadicScale n|)) ^ 2) := {
    apply := fun h ε => F.apply h ε * F.apply h ε
    bounded := by
      intro ω h ε
      simpa only [abs_mul, pow_two] using
        mul_le_mul (F.bounded h ε) (F.bounded h ε) (abs_nonneg _) (by positivity)
    coherent := by
      intro ω η hω hη hgeom ε
      exact congrArg₂ (· * ·) (F.coherent hω hη hgeom ε) (F.coherent hω hη hgeom ε)
  }
  have he : (fun ω => if h : GoodSeeds s ω then G.apply h (actualComponentSigns h) else 0)
      =ᵐ[D.π] fun ω => (AEActualBandData.normalizedValue B x ω) ^ 2 := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω h
    rw [dif_pos h]
    dsimp only [G, F, conditionalBandObservable, s, B]
    rw [conditionalNormalizedBand_actual_eq_normalizedValue_left D hfinite n n x x h, pow_two]
  have hi : Integrable (fun ω => (AEActualBandData.normalizedValue B x ω) ^ 2) D.π := by
    apply Integrable.of_bound
      ((AEActualBandData.measurable_normalizedValue B x).pow_const 2).aestronglyMeasurable
      (B.sameScaleValueBound ^ 2)
    filter_upwards [] with ω
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B x ω) 2
  have hh := S.fair_sign_observable s _ G univ MeasurableSet.univ
    (by simpa only [Measure.restrict_univ] using hi.congr he.symm)
  rw [Measure.restrict_univ] at hh
  change (∫ ω, AEActualBandData.normalizedValue B x ω ^ 2 ∂D.π) = _
  rw [← integral_congr_ae he, hh]
  apply integral_congr_ae
  filter_upwards [ae_goodSeeds D hfinite s] with ω h
  rw [dif_pos h, physicalSameScaleMoment_of_good D hfinite n x x h]
  change (𝔼 ε : physicalComponents s h → Bool,
      conditionalNormalizedBand (dyadicScale n) s h x ε *
        conditionalNormalizedBand (dyadicScale n) s h x ε) = _
  exact expect_conditionalNormalizedBand_mul (dyadicScale n) s h x x

/-- Both orientations of the fixed-ratio event retain the exact manuscript
annuli, rather than only their common-annulus weakening. -/
theorem exists_manuscriptNestedSignedCircuits_of_twoOrientation
    {ω : Environment} {seed : Lattice} {A : ℕ} (hA : 0 < A)
    (hω : ω ∈ actualFixedRatioTwoOrientationCircuitEvent seed A) :
    Nonempty (ManuscriptNestedSignedCircuits (normalizedHeight ω) seed A (-1) 1) ∨
      Nonempty (ManuscriptNestedSignedCircuits (normalizedHeight ω) seed A 1 (-1)) := by
  rcases hω with hω | hω
  · rcases hω with ⟨⟨I⟩, ⟨O⟩⟩
    let J := I.nestedOfSeparated O le_rfl (show A ≤ 8 * A by omega)
      (show 4 * A < 8 * A by omega) (show 4 * A ≤ 32 * A by omega)
    exact Or.inl ⟨{
      outer := O.circuit
      inner := I.circuit
      outer_ann := O.ann
      inner_ann := I.ann
      outer_signed := O.signed
      inner_signed := I.signed
      inner_inside := I.seed_inside
      nested := J.nested }⟩
  · rcases hω with ⟨⟨I⟩, ⟨O⟩⟩
    let J := I.nestedOfSeparatedNegPos O le_rfl (show A ≤ 8 * A by omega)
      (show 4 * A < 8 * A by omega) (show 4 * A ≤ 32 * A by omega)
    exact Or.inr ⟨{
      outer := O.circuit
      inner := I.circuit
      outer_ann := O.ann
      inner_ann := I.ann
      outer_signed := O.signed
      inner_signed := I.signed
      inner_inside := I.seed_inside
      nested := J.nested }⟩

/-- The localized component has raw centre square four and belongs to one of
the seven bands in the matching ratio-128 block. -/
theorem exists_ratio128_active_component_of_manuscript
    {D : StationaryModel} {ω : Environment}
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hfin : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    (k : ℕ) (hk : 5 ≤ k) (x : Lattice) {outerSign innerSign : ℤ}
    (G : ManuscriptNestedSignedCircuits (normalizedHeight ω) x
      (ratio128Scale k) outerSign innerSign)
    (hsign : outerSign ≠ innerSign) :
    ∃ (i : OddFaceIndex) (q : ℕ), q ∈ ratio128Levels k ∧
      (AEActualBandData.dyadicBand D hfinite q).IsActiveAt i x ω ∧
      4 ≤ (componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ) ^ 2 := by
  have hk1 : 1 ≤ k := by omega
  have hA16 : 16 ≤ ratio128Scale k := sixteen_le_ratio128Scale k hk
  have huLen : 0 < G.outer.length := by
    have hlen := G.outer_signed.2.2.2
    omega
  have hvLen : 0 < G.inner.length := by
    have hlen := G.inner_signed.2.2.2
    omega
  let u := G.outer[0]'huLen
  let v := G.inner[0]'hvLen
  have hu : u ∈ G.outer := List.getElem_mem _
  have hv : v ∈ G.inner := List.getElem_mem _
  obtain ⟨i, _hv, _hu, hcentre, _hmem, _hfill, hlow, hupp⟩ :=
    exists_native_manuscript_shell_lower_certificate hfin G hsign hu hv hA16
  have hc := componentPotential_seed_eq_one_or_neg_one
    (normalizedHeight ω) i.2 (hfin i)
  have hcentre_val : componentPotential (normalizedHeight ω) i.1 (hfin i) x = 2 ∨
      componentPotential (normalizedHeight ω) i.1 (hfin i) x = -2 := by
    rw [hcentre]
    rcases hc with hc | hc
    · exact Or.inl (by rw [hc]; norm_num)
    · exact Or.inr (by rw [hc]; norm_num)
  have hne : componentPotential (normalizedHeight ω) i.1 (hfin i) x ≠ 0 := by
    rcases hcentre_val with hval | hval <;> rw [hval] <;> norm_num
  have hfour : 4 ≤ (componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ) ^ 2 := by
    rw [componentPotentialOrZero_of_finite (hfin i)]
    rcases hcentre_val with hval | hval <;> rw [hval] <;> norm_num
  obtain ⟨q, hql, hqu⟩ := exists_mem_dyadicScale
    (one_le_dualRadius (normalizedHeight ω) i.1 (hfin i))
  have hactive : (AEActualBandData.dyadicBand D hfinite q).IsActiveAt i x ω :=
    ⟨hfin i, hne, hql, hqu⟩
  have hkq : k ≤ q := by
    by_contra hnot
    have hqk : q + 1 ≤ k := by omega
    have hmono : 2 * dyadicScale q ≤ dyadicScale k := by
      rw [two_mul_dyadicScale_eq_succ]
      exact strictMono_dyadicScale.monotone hqk
    rw [← cast_ratio128Scale k hk1] at hmono
    linarith
  have hqtop : q < k + 7 := by
    by_contra hnot
    have htop : k + 7 ≤ q := by omega
    have hmono : dyadicScale (k + 7) ≤ dyadicScale q :=
      strictMono_dyadicScale.monotone htop
    have hout : dualRadius (normalizedHeight ω) i.1 (hfin i) ≤ dyadicScale (k + 7) := by
      rw [← ratio128Scale_outer k hk1]
      exact hupp
    linarith
  exact ⟨i, q, by simp [ratio128Levels, hkq, hqtop], hactive, hfour⟩

/-- Pointwise ratio-128 energy on the reversal-safe two-circuit event. -/
theorem four_le_sum_ratio128_physical_of_twoOrientation
    {D : StationaryModel}
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (k : ℕ) (hk : 5 ≤ k) (x : Lattice) {ω : Environment}
    (hfin : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    (hω : ω ∈ actualFixedRatioTwoOrientationCircuitEvent x (ratio128Scale k)) :
    4 ≤ ∑ q ∈ ratio128Levels k, physicalSameScaleMoment D hfinite q x x ω := by
  have hA0 : 0 < ratio128Scale k := by
    have := sixteen_le_ratio128Scale k hk
    omega
  rcases exists_manuscriptNestedSignedCircuits_of_twoOrientation hA0 hω with
    hG | hG
  · obtain ⟨G⟩ := hG
    obtain ⟨i, q, hq, hactive, hfour⟩ :=
      exists_ratio128_active_component_of_manuscript (D := D)
        hfinite hfin k hk x G (by norm_num)
    have hgood : GoodSeeds (commonDyadicCylinder D hfinite q q x x) ω := by
      intro j _hj
      exact hfin j
    have hmoment := four_le_physicalSameScaleMoment_of_good_of_isActiveAt
      D hfinite q i x hgood hactive hfour
    exact hmoment.trans (Finset.single_le_sum
      (fun b _hb => physicalSameScaleMoment_self_nonneg D hfinite b x ω) hq)
  · obtain ⟨G⟩ := hG
    obtain ⟨i, q, hq, hactive, hfour⟩ :=
      exists_ratio128_active_component_of_manuscript (D := D)
        hfinite hfin k hk x G (by norm_num)
    have hgood : GoodSeeds (commonDyadicCylinder D hfinite q q x x) ω := by
      intro j _hj
      exact hfin j
    have hmoment := four_le_physicalSameScaleMoment_of_good_of_isActiveAt
      D hfinite q i x hgood hactive hfour
    exact hmoment.trans (Finset.single_le_sum
      (fun b _hb => physicalSameScaleMoment_self_nonneg D hfinite b x ω) hq)

/-- Integrating the raw four-square lower bound gives four times the actual
circuit-event mass, with no initial-window or probability-only substitute. -/
theorem four_mul_measureReal_le_sum_integral_ratio128_physical
    {D : StationaryModel}
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (k : ℕ) (hk : 5 ≤ k) (x : Lattice) :
    4 * D.π.real (actualFixedRatioTwoOrientationCircuitEvent x (ratio128Scale k)) ≤
      ∑ q ∈ ratio128Levels k, ∫ ω, physicalSameScaleMoment D hfinite q x x ω ∂D.π := by
  let G := actualFixedRatioTwoOrientationCircuitEvent x (ratio128Scale k)
  have hA0 : 0 < ratio128Scale k := by
    have := sixteen_le_ratio128Scale k hk
    omega
  have hG : MeasurableSet G :=
    measurableSet_actualFixedRatioTwoOrientationCircuitEvent hA0
  have hfin : ∀ᵐ ω ∂D.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω :=
    ae_all_iff.mpr hfinite
  have hpoint : G.indicator (fun _ => (4 : ℝ)) ≤ᵐ[D.π]
      fun ω => ∑ q ∈ ratio128Levels k, physicalSameScaleMoment D hfinite q x x ω := by
    filter_upwards [hfin] with ω hfinω
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω]
      exact four_le_sum_ratio128_physical_of_twoOrientation hfinite k hk x hfinω hω
    · rw [Set.indicator_of_notMem hω]
      exact Finset.sum_nonneg
        (fun q _hq => physicalSameScaleMoment_self_nonneg D hfinite q x ω)
  have hsumint : Integrable (fun ω => ∑ q ∈ ratio128Levels k,
      physicalSameScaleMoment D hfinite q x x ω) D.π :=
    integrable_finsetSum _
      (fun q _hq => integrable_physicalSameScaleMoment D hfinite q x x)
  calc
    4 * D.π.real G = ∫ ω, G.indicator (fun _ => (4 : ℝ)) ω ∂D.π := by
      rw [integral_indicator_const 4 hG, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, ∑ q ∈ ratio128Levels k,
        physicalSameScaleMoment D hfinite q x x ω ∂D.π :=
      integral_mono_ae ((integrable_const 4).indicator hG) hsumint hpoint
    _ = ∑ q ∈ ratio128Levels k,
        ∫ ω, physicalSameScaleMoment D hfinite q x x ω ∂D.π :=
      integral_finsetSum _
        (fun q _hq => integrable_physicalSameScaleMoment D hfinite q x x)

/-- One literal ratio-two application in a represented full-plane law, used
here to show that its uniform mass is finite. -/
theorem mass_le_representedOuter {H : EvenHeightRepresentation} {D : StationaryModel}
    (P : RepresentedUniformDKKLMCircuitInput H D) (seed : Lattice) (A : ℕ)
    (hA : 4 ≤ 16 * A) :
    P.mass ≤ D.π (representedAnnularSignedCircuitEvent H seed (16 * A) (32 * A) (-1)) := by
  have h := P.circuit_intersection_mass_le seed (16 * A) hA (-1) (Or.inr rfl)
    Set.univ MeasurableSet.univ
  simpa only [measure_univ, mul_one, Set.univ_inter,
    show 2 * (16 * A) = 32 * A by omega] using h

/-- The represented uniform mass has a strictly positive real value. -/
theorem represented_mass_toReal_pos {H : EvenHeightRepresentation} {D : StationaryModel}
    (P : RepresentedUniformDKKLMCircuitInput H D) (seed : Lattice) :
    0 < P.mass.toReal := by
  have hm : P.mass ≤ D.π (representedAnnularSignedCircuitEvent H seed 16 32 (-1)) := by
    simpa using mass_le_representedOuter P seed 1 (by norm_num)
  have hm1 : P.mass ≤ 1 := hm.trans prob_le_one
  exact ENNReal.toReal_pos P.mass_pos.ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top hm1)

/-- Real-valued `c²` lower bound on the normalized two-orientation event. -/
theorem represented_mass_toReal_sq_le_measureReal_twoOrientation
    {H : EvenHeightRepresentation} {D : StationaryModel}
    (P : RepresentedUniformDKKLMCircuitInput H D) (seed : Lattice) (A : ℕ)
    (hA : 4 ≤ 2 * A) :
    P.mass.toReal ^ 2 ≤
      D.π.real (actualFixedRatioTwoOrientationCircuitEvent seed A) := by
  have hm : P.mass ≤ D.π (representedAnnularSignedCircuitEvent H seed 16 32 (-1)) := by
    simpa using mass_le_representedOuter P seed 1 (by norm_num)
  have hm1 : P.mass ≤ 1 := hm.trans prob_le_one
  have htop : P.mass ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hm1
  have hbound := P.mass_sq_le_normalizedTwoOrientation seed A hA
  have hof : ENNReal.ofReal (P.mass.toReal ^ 2) ≤
      D.π (actualFixedRatioTwoOrientationCircuitEvent seed A) := by
    rw [pow_two, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal htop]
    exact hbound
  have hreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
    (measure_ne_top D.π (actualFixedRatioTwoOrientationCircuitEvent seed A))).2 hof
  rw [ENNReal.toReal_ofReal (sq_nonneg P.mass.toReal)] at hreal
  exact hreal

/-- One original-phase second-moment bound on the exact seven-band shell. -/
theorem four_mul_represented_mass_toReal_sq_le_sum_integral_original
    {H : EvenHeightRepresentation} {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (P : RepresentedUniformDKKLMCircuitInput H D) (k : ℕ) (hk : 5 ≤ k)
    (x : Lattice) :
    4 * P.mass.toReal ^ 2 ≤ ∑ q ∈ ratio128Levels k,
      ∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite q) x ω) ^ 2 ∂D.π := by
  have hA : 4 ≤ 2 * ratio128Scale k := by
    have := sixteen_le_ratio128Scale k hk
    omega
  calc
    4 * P.mass.toReal ^ 2 ≤
        4 * D.π.real (actualFixedRatioTwoOrientationCircuitEvent x (ratio128Scale k)) :=
      mul_le_mul_of_nonneg_left
        (represented_mass_toReal_sq_le_measureReal_twoOrientation P x _ hA) (by norm_num)
    _ ≤ ∑ q ∈ ratio128Levels k,
        ∫ ω, physicalSameScaleMoment D hfinite q x x ω ∂D.π :=
      four_mul_measureReal_le_sum_integral_ratio128_physical hfinite k hk x
    _ = ∑ q ∈ ratio128Levels k,
        ∫ ω, (AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite q) x ω) ^ 2 ∂D.π := by
      apply Finset.sum_congr rfl
      intro q _hq
      exact (coherent_integral_originalSecondMoment_eq_physical S hfinite q x).symm

end

end SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment
