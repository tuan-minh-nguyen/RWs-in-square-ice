import SquareIce.Components.CompatibleSquareIceGeometry
import SquareIce.Components.CoherentComponentSigns
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import SquareIce.Components.ComponentNormalizedProtectiveTail
import SquareIce.Analysis.HeightSpectrum.CumulativeNormalizedGeneration
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.L2Space


/-!
# Quantitative cumulative generation of normalized square-ice height

A one-copy normalized band gradient is first identified with the difference of
its two band values, on every environment and for every actual seed family.
Finite paths therefore telescope exactly.  Applied to the actual dyadic bands,
this turns the cumulative finite-path reconstruction into a finite sum of the
shell increments used by `qhtail`.

Physical-component E3 orthogonality and summable shell second moments then give
an orthogonal `L²` series.  Its limit agrees almost everywhere with the literal
original height increment along the chosen finite path.  The E3 law and the
second-moment hypothesis remain explicit; no radius estimate or spectral
statement is manufactured here.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.Analysis.CumulativeNormalizedQhtail

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.ComponentBandBridge.CompatibleO1

noncomputable section

/-- The all-component edge sum for an arbitrary actual seed family.  On the
canonical odd-face family this is definitionally the existing global band
gradient. -/
noncomputable def normalizedBandGradient {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (u v : Lattice) (ω : Environment) : ℝ :=
  ∑' i, if B.IsActiveAt i v ω then
    normalizedSummand ⟨B.seed i, B.oddSeed i⟩ v ω -
      normalizedSummand ⟨B.seed i, B.oddSeed i⟩ u ω else 0

lemma normalizedBandGradient_eq_globalNormalizedBandGradient
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (u v : Lattice) (ω : Environment) :
    normalizedBandGradient B u v ω = globalNormalizedBandGradient B u v ω := by
  unfold normalizedBandGradient globalNormalizedBandGradient
  apply tsum_congr
  intro i
  have hi : (⟨B.seed i, B.oddSeed i⟩ : OddFaceIndex) = i := Subtype.ext (hs i)
  rw [hi]

private lemma normalizedSummand_sub_eq_zero_of_not_mem_qh
    {ω : Environment} {i : OddFaceIndex} {u v : Lattice}
    (huv : Adjacent u v) (hu : EvenFace u)
    (hv : v ∉ complementComponent (normalizedHeight ω) i.1) :
    normalizedSummand i v ω - normalizedSummand i u ω = 0 := by
  by_cases hC : (complementComponent (normalizedHeight ω) i.1).Finite
  · have hg := componentPotential_gradient (normalizedHeight ω) i.1 hC huv
    rw [componentForm_even_not_mem 1 _ hu hv] at hg
    have hgR : (componentPotential (normalizedHeight ω) i.1 hC v : ℝ) =
        componentPotential (normalizedHeight ω) i.1 hC u := by
      exact_mod_cast sub_eq_zero.mp hg
    simp only [normalizedSummand, AEActualBandData.saturatedSummand,
      componentPotentialOrZero_of_finite hC]
    rw [hgR]
    ring
  · simp [normalizedSummand, AEActualBandData.saturatedSummand,
      componentPotentialOrZero_of_infinite hC]

private lemma normalizedSummand_ne_zero_of_active_qh
    {D : StationaryModel} {ι : Type*} {B : AEActualBandData D ι}
    {i : ι} {x : Lattice} {ω : Environment}
    (ha : B.IsActiveAt i x ω) :
    normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω ≠ 0 := by
  obtain ⟨hC, hp, _hl, _hr⟩ := ha
  have hm : (componentMultiplicity (normalizedHeight ω) (B.seed i) : ℝ) ≠ 0 := by
    have hp0 := componentMultiplicity_pos hC
    exact_mod_cast (Nat.ne_of_gt hp0)
  unfold normalizedSummand AEActualBandData.saturatedSummand
  rw [componentPotentialOrZero_of_finite hC]
  apply mul_ne_zero (inv_ne_zero hm)
  change (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
    (componentPotential (normalizedHeight ω) (B.seed i) hC x : ℝ) ≠ 0
  have hpR : (componentPotential (normalizedHeight ω) (B.seed i) hC x : ℝ) ≠ 0 := by
    exact_mod_cast hp
  apply mul_ne_zero _ hpR
  rcases oddSpin_eq_or (normalizedHeight ω) (B.seed i) with hs | hs <;> simp [hs]

private lemma bandGradient_summand_eq_value_sub_qh
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {i : ι} {u v : Lattice} {ω : Environment}
    (huv : Adjacent u v) (hu : EvenFace u) :
    (if B.IsActiveAt i v ω then
        normalizedSummand ⟨B.seed i, B.oddSeed i⟩ v ω -
          normalizedSummand ⟨B.seed i, B.oddSeed i⟩ u ω else 0) =
      (if B.IsActiveAt i v ω then
        normalizedSummand ⟨B.seed i, B.oddSeed i⟩ v ω else 0) -
      (if B.IsActiveAt i u ω then
        normalizedSummand ⟨B.seed i, B.oddSeed i⟩ u ω else 0) := by
  by_cases hv : B.IsActiveAt i v ω
  · by_cases huA : B.IsActiveAt i u ω
    · simp [hv, huA]
    · obtain ⟨hC, hpv, hl, hr⟩ := hv
      have hpu : componentPotential (normalizedHeight ω) (B.seed i) hC u = 0 := by
        by_contra hp
        exact huA ⟨hC, hp, hl, hr⟩
      have hzero : normalizedSummand ⟨B.seed i, B.oddSeed i⟩ u ω = 0 := by
        simp [normalizedSummand, AEActualBandData.saturatedSummand,
          componentPotentialOrZero_of_finite hC, hpu]
      simp [huA, hzero]
  · by_cases huA : B.IsActiveAt i u ω
    · obtain ⟨hC, hpu, hl, hr⟩ := huA
      have hpv : componentPotential (normalizedHeight ω) (B.seed i) hC v ≠ 0 := by
        by_cases hmem : v ∈ complementComponent (normalizedHeight ω) (B.seed i)
        · have ho := odd_componentPotential_of_mem (normalizedHeight ω) (B.oddSeed i) hC hmem
          intro hzero
          rw [hzero] at ho
          norm_num at ho
        · have hz := normalizedSummand_sub_eq_zero_of_not_mem_qh
            (i := ⟨B.seed i, B.oddSeed i⟩) huv hu hmem
          have hnu : normalizedSummand ⟨B.seed i, B.oddSeed i⟩ u ω ≠ 0 :=
            normalizedSummand_ne_zero_of_active_qh ⟨hC, hpu, hl, hr⟩
          have hnv : normalizedSummand ⟨B.seed i, B.oddSeed i⟩ v ω ≠ 0 := by
            rw [sub_eq_zero] at hz
            rw [hz]
            exact hnu
          intro hp
          apply hnv
          simp [normalizedSummand, AEActualBandData.saturatedSummand,
            componentPotentialOrZero_of_finite hC, hp]
      exact (hv ⟨hC, hpv, hl, hr⟩).elim
    · simp [hv, huA]

private lemma summable_bandValueSummand_qh
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x : Lattice) (ω : Environment) :
    Summable (fun i => if B.IsActiveAt i x ω then
      normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω else 0) := by
  classical
  apply summable_of_hasFiniteSupport
  apply (B.seedBoxCandidates x).finite_toSet.subset
  intro i hi
  simp only [Function.mem_support] at hi
  by_contra hmem
  apply hi
  by_cases ha : B.IsActiveAt i x ω
  · exact (hmem (B.mem_seedBoxCandidates_of_active ha)).elim
  · simp [ha]

private lemma tsum_bandValueSummand_qh
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x : Lattice) (ω : Environment) :
    (∑' i, if B.IsActiveAt i x ω then
      normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω else 0) =
      AEActualBandData.normalizedValue B x ω := by
  classical
  rw [AEActualBandData.normalizedValue_eq_sum_seedBoxCandidates]
  apply tsum_eq_sum
  intro i hi
  have hna : ¬ B.IsActiveAt i x ω := fun ha => hi (B.mem_seedBoxCandidates_of_active ha)
  simp [hna]

/-- One band edge gradient is exactly the difference of its normalized values.
No component-finiteness or global value-level summability premise is needed. -/
theorem normalizedBandGradient_eq_normalizedIncrementBetween
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u) (ω : Environment) :
    normalizedBandGradient B u v ω = normalizedIncrementBetween B v u ω := by
  unfold normalizedBandGradient normalizedIncrementBetween
  rw [← tsum_bandValueSummand_qh B v ω, ← tsum_bandValueSummand_qh B u ω,
    ← (summable_bandValueSummand_qh B v ω).tsum_sub
      (summable_bandValueSummand_qh B u ω)]
  apply tsum_congr
  intro i
  exact bandGradient_summand_eq_value_sub_qh B huv hu

/-- Orientation-free band gradient on a lattice edge. -/
noncomputable def normalizedBandFaceGradient {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (u v : Lattice) (ω : Environment) : ℝ :=
  if EvenFace u then normalizedBandGradient B u v ω
    else -normalizedBandGradient B v u ω

lemma normalizedBandFaceGradient_eq_normalizedIncrementBetween
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {u v : Lattice} (huv : Adjacent u v) (ω : Environment) :
    normalizedBandFaceGradient B u v ω = normalizedIncrementBetween B v u ω := by
  rcases evenFace_or_oddFace u with hu | hu
  · simp only [normalizedBandFaceGradient, if_pos hu]
    exact normalizedBandGradient_eq_normalizedIncrementBetween B huv hu ω
  · have hv : EvenFace v := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    simp only [normalizedBandFaceGradient, if_neg (not_evenFace_of_oddFace hu)]
    rw [normalizedBandGradient_eq_normalizedIncrementBetween B (adjacent_symm huv) hv ω]
    unfold normalizedIncrementBetween
    ring

/-- One-copy normalized band evaluated along a finite path. -/
noncomputable def normalizedBandPathSum {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (ω : Environment) :
    {u v : Lattice} → ComponentFacePath u v → ℝ
  | _, _, .refl _ => 0
  | _, _, .tail (v := v) (w := w) p _h =>
      normalizedBandPathSum B ω p + normalizedBandFaceGradient B v w ω

/-- Every one-band finite path sum telescopes to its endpoint values. -/
theorem normalizedBandPathSum_eq_normalizedIncrementBetween
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {u v : Lattice} (ω : Environment) (p : ComponentFacePath u v) :
    normalizedBandPathSum B ω p = normalizedIncrementBetween B v u ω := by
  induction p with
  | refl => simp [normalizedBandPathSum, normalizedIncrementBetween]
  | tail p hbc ih =>
      simp only [normalizedBandPathSum]
      rw [ih, normalizedBandFaceGradient_eq_normalizedIncrementBetween B hbc]
      unfold normalizedIncrementBetween
      ring

private lemma cumulativeFaceGradient_eq_sum_normalizedBandFaceGradient
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) {ω : Environment} {u v : Lattice} (huv : Adjacent u v)
    (hfiniteω : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) :
    cumulativeFaceGradient N u v ω = ∑ n ∈ Finset.range (N + 1),
      normalizedBandFaceGradient (AEActualBandData.dyadicBand D hfinite n) u v ω := by
  rcases evenFace_or_oddFace u with hu | hu
  · simp only [cumulativeFaceGradient, normalizedBandFaceGradient, if_pos hu]
    rw [cumulativeNormalizedGradient_eq_sum_dyadic D hfinite N huv hu
      (hfiniteω ⟨v, oddFace_of_even_adjacent huv hu⟩)]
    apply Finset.sum_congr rfl
    intro n _hn
    exact normalizedBandGradient_eq_globalNormalizedBandGradient _
      (AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite) u v ω
  · have hv : EvenFace v := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    simp only [cumulativeFaceGradient, normalizedBandFaceGradient,
      if_neg (not_evenFace_of_oddFace hu)]
    rw [cumulativeNormalizedGradient_eq_sum_dyadic D hfinite N (adjacent_symm huv) hv
      (hfiniteω ⟨u, hu⟩), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _hn
    exact congrArg Neg.neg (normalizedBandGradient_eq_globalNormalizedBandGradient
      (AEActualBandData.dyadicBand D hfinite n)
      (AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite) v u ω).symm

/-- The cumulative one-copy path field is exactly the finite cascade of shell
increments between the same two endpoints. -/
theorem cumulativeNormalizedPathSum_eq_sum_dyadicIncrementBetween
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) {u v : Lattice} {ω : Environment} (p : ComponentFacePath u v)
    (hfiniteω : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) :
    cumulativeNormalizedPathSum N ω p = ∑ n ∈ Finset.range (N + 1),
      normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite n) v u ω := by
  have hpath : cumulativeNormalizedPathSum N ω p = ∑ n ∈ Finset.range (N + 1),
      normalizedBandPathSum (AEActualBandData.dyadicBand D hfinite n) ω p := by
    induction p with
    | refl => simp [normalizedBandPathSum]
    | tail p hbc ih =>
        simp only [cumulativeNormalizedPathSum, normalizedBandPathSum]
        rw [ih, cumulativeFaceGradient_eq_sum_normalizedBandFaceGradient
          D hfinite N hbc hfiniteω, Finset.sum_add_distrib]
  rw [hpath]
  apply Finset.sum_congr rfl
  intro n _hn
  exact normalizedBandPathSum_eq_normalizedIncrementBetween
    (AEActualBandData.dyadicBand D hfinite n) ω p



private lemma memLp_normalizedIncrementBetween_qh
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x y : Lattice) : MemLp (normalizedIncrementBetween B x y) 2 D.π :=
  (memLp_normalizedValue B x 2).sub (memLp_normalizedValue B y 2)

private lemma integrable_normalizedValue_mul_qh
    {D : StationaryModel} (Bm Bn : AEActualBandData D OddFaceIndex)
    (x y : Lattice) : Integrable (fun ω =>
      AEActualBandData.normalizedValue Bm x ω *
        AEActualBandData.normalizedValue Bn y ω) D.π := by
  exact ((memLp_normalizedValue Bm x 2).integrable_mul
    (memLp_normalizedValue Bn y 2))

/-- The exact four-term expansion of E3 cross-band orthogonality for two
endpoint shell increments. -/
theorem integral_dyadicIncrementBetween_mul_of_ne
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) :
    (∫ ω, normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite m) x y ω *
      normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite n) x y ω ∂D.π) = 0 := by
  let Bm := AEActualBandData.dyadicBand D hfinite m
  let Bn := AEActualBandData.dyadicBand D hfinite n
  let V (B : AEActualBandData D OddFaceIndex) (z : Lattice) (ω : Environment) :=
    AEActualBandData.normalizedValue B z ω
  have hxx : (∫ ω, V Bm x ω * V Bn x ω ∂D.π) = 0 :=
    E3PhysicalComponentSignInput.integral_originalCrossMoment_of_ne S hfinite hmn x x
  have hxy : (∫ ω, V Bm x ω * V Bn y ω ∂D.π) = 0 :=
    E3PhysicalComponentSignInput.integral_originalCrossMoment_of_ne S hfinite hmn x y
  have hyx : (∫ ω, V Bm y ω * V Bn x ω ∂D.π) = 0 :=
    E3PhysicalComponentSignInput.integral_originalCrossMoment_of_ne S hfinite hmn y x
  have hyy : (∫ ω, V Bm y ω * V Bn y ω ∂D.π) = 0 :=
    E3PhysicalComponentSignInput.integral_originalCrossMoment_of_ne S hfinite hmn y y
  have Ixx : Integrable (fun ω => V Bm x ω * V Bn x ω) D.π :=
    integrable_normalizedValue_mul_qh Bm Bn x x
  have Ixy : Integrable (fun ω => V Bm x ω * V Bn y ω) D.π :=
    integrable_normalizedValue_mul_qh Bm Bn x y
  have Iyx : Integrable (fun ω => V Bm y ω * V Bn x ω) D.π :=
    integrable_normalizedValue_mul_qh Bm Bn y x
  have Iyy : Integrable (fun ω => V Bm y ω * V Bn y ω) D.π :=
    integrable_normalizedValue_mul_qh Bm Bn y y
  calc
    (∫ ω, normalizedIncrementBetween Bm x y ω * normalizedIncrementBetween Bn x y ω ∂D.π) =
        ∫ ω, ((V Bm x ω * V Bn x ω - V Bm x ω * V Bn y ω) -
          V Bm y ω * V Bn x ω) + V Bm y ω * V Bn y ω ∂D.π := by
      apply integral_congr_ae
      filter_upwards [] with ω
      unfold normalizedIncrementBetween V
      ring
    _ = ((∫ ω, V Bm x ω * V Bn x ω ∂D.π) - (∫ ω, V Bm x ω * V Bn y ω ∂D.π) -
          (∫ ω, V Bm y ω * V Bn x ω ∂D.π)) + ∫ ω, V Bm y ω * V Bn y ω ∂D.π := by
      have hadd := integral_add (μ := D.π)
        (f := fun ω => (V Bm x ω * V Bn x ω - V Bm x ω * V Bn y ω) -
          V Bm y ω * V Bn x ω)
        (g := fun ω => V Bm y ω * V Bn y ω) ((Ixx.sub Ixy).sub Iyx) Iyy
      have hsub₁ := integral_sub (μ := D.π)
        (f := fun ω => V Bm x ω * V Bn x ω - V Bm x ω * V Bn y ω)
        (g := fun ω => V Bm y ω * V Bn x ω) (Ixx.sub Ixy) Iyx
      have hsub₂ := integral_sub (μ := D.π)
        (f := fun ω => V Bm x ω * V Bn x ω)
        (g := fun ω => V Bm x ω * V Bn y ω) Ixx Ixy
      rw [hadd, hsub₁, hsub₂]
    _ = 0 := by rw [hxx, hxy, hyx, hyy]; ring

/-- The literal shell increment as an element of the real Hilbert space `L²`. -/
noncomputable def dyadicIncrementBetweenLp (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x y : Lattice) : Lp ℝ 2 D.π :=
  (memLp_normalizedIncrementBetween_qh
    (AEActualBandData.dyadicBand D hfinite j) x y).toLp
    (normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x y)

private lemma norm_dyadicIncrementBetweenLp_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x y : Lattice) :
    ‖dyadicIncrementBetweenLp D hfinite j x y‖ ^ 2 = ∫ ω,
      normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x y ω ^ 2 ∂D.π := by
  let f := normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x y
  let hf := memLp_normalizedIncrementBetween_qh
    (AEActualBandData.dyadicBand D hfinite j) x y
  change ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂D.π
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  let I : ℝ := ∫ ω, ‖f ω‖ ^ 2 ∂D.π
  have hI : 0 ≤ I := integral_nonneg fun ω => sq_nonneg _
  have hr : 0 ≤ I ^ (2 : ℝ)⁻¹ := Real.rpow_nonneg hI _
  change (ENNReal.ofReal (I ^ (2 : ℝ)⁻¹)).toReal ^ 2 = ∫ ω, f ω ^ 2 ∂D.π
  rw [ENNReal.toReal_ofReal hr, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt hI]
  apply integral_congr_ae
  filter_upwards [] with ω
  exact sq_abs (f ω)

private lemma inner_dyadicIncrementBetweenLp_eq_zero_of_ne
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) :
    inner ℝ (dyadicIncrementBetweenLp D hfinite m x y)
      (dyadicIncrementBetweenLp D hfinite n x y) = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hm := (memLp_normalizedIncrementBetween_qh
    (AEActualBandData.dyadicBand D hfinite m) x y).coeFn_toLp
  have hn := (memLp_normalizedIncrementBetween_qh
    (AEActualBandData.dyadicBand D hfinite n) x y).coeFn_toLp
  calc
    (∫ ω, inner ℝ (dyadicIncrementBetweenLp D hfinite m x y ω)
      (dyadicIncrementBetweenLp D hfinite n x y ω) ∂D.π) =
      ∫ ω, normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite m) x y ω *
        normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite n) x y ω ∂D.π := by
      apply integral_congr_ae
      filter_upwards [hm, hn] with ω hωm hωn
      change (dyadicIncrementBetweenLp D hfinite n x y ω) *
        (dyadicIncrementBetweenLp D hfinite m x y ω) = _
      unfold dyadicIncrementBetweenLp
      rw [hωm, hωn]
      ring
    _ = 0 := integral_dyadicIncrementBetween_mul_of_ne S hfinite hmn x y

/-- Conditional physical-component orthogonality upgrades summable shell second
moments to a convergent orthogonal series in the genuine real `L²` space. -/
theorem summable_dyadicIncrementBetweenLp
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x y : Lattice)
    (hsecond : Summable (fun j => ∫ ω,
      normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x y ω ^ 2 ∂D.π)) :
    Summable (fun j => dyadicIncrementBetweenLp D hfinite j x y) := by
  let f := fun j => dyadicIncrementBetweenLp D hfinite j x y
  let G : ℕ → Type _ := fun j => ℝ ∙ f j
  let V : ∀ j, G j →ₗᵢ[ℝ] Lp ℝ 2 D.π := fun j => (ℝ ∙ f j).subtypeₗᵢ
  have hcross : ∀ {m n : ℕ}, m ≠ n → inner ℝ (f m) (f n) = 0 := by
    intro m n hmn
    exact inner_dyadicIncrementBetweenLp_eq_zero_of_ne S hfinite hmn x y
  have hV : OrthogonalFamily ℝ G V := by
    intro m n hmn v w
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp v.property
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp w.property
    change inner ℝ (v : Lp ℝ 2 D.π) (w : Lp ℝ 2 D.π) = 0
    rw [← ha, ← hb, real_inner_smul_left, real_inner_smul_right, hcross hmn]
    ring
  let fv : ∀ j, G j := fun j => ⟨f j, Submodule.mem_span_singleton_self (f j)⟩
  have hnorm : Summable (fun j => ‖fv j‖ ^ 2) := by
    change Summable (fun j => ‖f j‖ ^ 2)
    simpa only [f, norm_dyadicIncrementBetweenLp_sq] using hsecond
  have hs := (hV.summable_iff_norm_sq_summable fv).mpr hnorm
  change Summable (fun j => f j) at hs
  exact hs



/-- **Native qhtail generation.**  For a finite path from the origin, the
literal normalized-height increment is square integrable, is the orthogonal
`L²` sum of its actual dyadic shell increments, and has vanishing cumulative
`L²` remainder.  The two inputs are precisely physical-component E3 and the
summable origin-shell second-moment series obtained from protective tails. -/
theorem qhtail_l2_generation
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {x : Lattice} (p : ComponentFacePath 0 x)
    (hsecond : Summable (fun j => ∫ ω, dyadicIncrement D hfinite j x ω ^ 2 ∂D.π)) :
    MemLp (fun ω => ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ)) 2 D.π ∧
      (fun ω => ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ)) =ᵐ[D.π]
        (fun ω => (∑' j, dyadicIncrementBetweenLp D hfinite j x 0) ω) ∧
      Tendsto (fun N => eLpNorm (fun ω =>
        (cumulativeNormalizedPathSum N ω p -
          ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ))) 2 D.π) atTop (𝓝 0) := by
  have hsecondBetween : Summable (fun j => ∫ ω,
      normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x 0 ω ^ 2 ∂D.π) := by
    simpa only [normalizedIncrementBetween, dyadicIncrement, normalizedIncrement] using hsecond
  have hsum := summable_dyadicIncrementBetweenLp S hfinite x 0 hsecondBetween
  let f := fun j => dyadicIncrementBetweenLp D hfinite j x 0
  let g : Lp ℝ 2 D.π := ∑' j, f j
  let S₁ : ℕ → Lp ℝ 2 D.π := fun N => ∑ j ∈ Finset.range (N + 1), f j
  have hlim : Tendsto S₁ atTop (𝓝 g) := by
    have hnat := hsum.tendsto_sum_tsum_nat
    have hshift := hnat.comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun N => ∑ j ∈ Finset.range (N + 1), f j) atTop
      (𝓝 (∑' j, f j)) at hshift
    exact hshift
  have hmeasure := tendstoInMeasure_of_tendsto_Lp hlim
  obtain ⟨ns, hns, hnsae⟩ := hmeasure.exists_seq_tendsto_ae
  have hraw : ∀ N, (fun ω => S₁ N ω) =ᵐ[D.π]
      (fun ω => cumulativeNormalizedPathSum N ω p) := by
    intro N
    have hcoe := Lp.coeFn_fun_finsetSum (Finset.range (N + 1)) f
    have hto : ∀ j, (fun ω => f j ω) =ᵐ[D.π]
        (fun ω => normalizedIncrementBetween
          (AEActualBandData.dyadicBand D hfinite j) x 0 ω) := by
      intro j
      exact (memLp_normalizedIncrementBetween_qh
        (AEActualBandData.dyadicBand D hfinite j) x 0).coeFn_toLp
    filter_upwards [hcoe, ae_all_iff.mpr hto, ae_all_iff.mpr hfinite] with ω hcoeω htoω hω
    calc
      S₁ N ω = ∑ j ∈ Finset.range (N + 1), f j ω := hcoeω
      _ = ∑ j ∈ Finset.range (N + 1), normalizedIncrementBetween
          (AEActualBandData.dyadicBand D hfinite j) x 0 ω := by
        apply Finset.sum_congr rfl
        intro j _hj
        exact htoω j
      _ = cumulativeNormalizedPathSum N ω p :=
        (cumulativeNormalizedPathSum_eq_sum_dyadicIncrementBetween
          D hfinite N p hω).symm
  have hheight : ∀ᵐ ω ∂D.π, Tendsto (fun N => cumulativeNormalizedPathSum N ω p) atTop
      (𝓝 (((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ))) := by
    filter_upwards [ae_tendsto_cumulativeNormalizedPathSum_height D hfinite] with ω hω
    exact hω p
  have hga : (fun ω => g ω) =ᵐ[D.π]
      (fun ω => ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ)) := by
    filter_upwards [hnsae, ae_all_iff.mpr hraw, hheight] with ω hlimω hrawω hheightω
    have hlim' : Tendsto (fun i => cumulativeNormalizedPathSum (ns i) ω p) atTop
        (𝓝 (g ω)) := by
      apply hlimω.congr'
      filter_upwards [] with i
      exact hrawω (ns i)
    exact tendsto_nhds_unique hlim' (hheightω.comp hns.tendsto_atTop)
  have hmem : MemLp (fun ω => ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ))
      2 D.π := (Lp.memLp g).ae_eq hga
  have hnorm : Tendsto (fun N => eLpNorm ((fun ω => S₁ N ω) - (fun ω => g ω)) 2 D.π)
      atTop (𝓝 0) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' S₁ g).mp hlim
  have hnorm' : Tendsto (fun N => eLpNorm (fun ω =>
      (cumulativeNormalizedPathSum N ω p -
        ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ))) 2 D.π) atTop (𝓝 0) := by
    have heq : (fun N => eLpNorm (fun ω =>
        (cumulativeNormalizedPathSum N ω p -
          ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ))) 2 D.π) =
        (fun N => eLpNorm ((fun ω => S₁ N ω) - (fun ω => g ω)) 2 D.π) := by
      funext N
      apply eLpNorm_congr_ae
      filter_upwards [hraw N, hga] with ω hrawω hgaω
      change cumulativeNormalizedPathSum N ω p -
        ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) = S₁ N ω - g ω
      rw [← hgaω, hrawω]
    rw [heq]
    exact hnorm
  refine ⟨hmem, ?_, hnorm'⟩
  simpa only [g, f] using hga.symm



/-- The protective-event power-tail form of `qhtail_l2_generation`.  This is
the direct consumer of the existing fourth-moment/failure-mass shell bound. -/
theorem qhtail_l2_generation_of_power_failure
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {x : Lattice} (p : ComponentFacePath 0 x) (G : ℕ → Set Environment)
    (hG : ∀ j, MeasurableSet (G j))
    (hprotect : ∀ j, G j ⊆
      {ω | ShellConstantAt (AEActualBandData.dyadicBand D hfinite j) x ω})
    {M C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hfour : ∀ j, (∫ ω, dyadicIncrement D hfinite j x ω ^ 4 ∂D.π) ≤ M)
    (hfail : ∀ j, D.π.real (G j)ᶜ ≤ C * ((2⁻¹ : ℝ) ^ β) ^ j) :
    MemLp (fun ω => ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ)) 2 D.π ∧
      (fun ω => ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ)) =ᵐ[D.π]
        (fun ω => (∑' j, dyadicIncrementBetweenLp D hfinite j x 0) ω) ∧
      Tendsto (fun N => eLpNorm (fun ω =>
        (cumulativeNormalizedPathSum N ω p -
          ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ))) 2 D.π) atTop (𝓝 0) := by
  exact qhtail_l2_generation S hfinite p
    (summable_integral_dyadicIncrement_sq_of_power_failure D hfinite x G hG hprotect
      hC hβ hfour hfail)

end
end SquareIce.Analysis.CumulativeNormalizedQhtail
