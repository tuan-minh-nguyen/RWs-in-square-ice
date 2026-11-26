import SquareIce.Analysis.CumulativeNonperiodicSpectral
import SquareIce.Components.CompatibleSquareIceSignCovariance

/-!
# Physical-component orthogonality for cumulative square-ice cutoffs

The cited physical-component E3 law gives zero cross moments between distinct
native dyadic bands at every checkerboard phase and every pair of faces. This
file integrates those identities over the canonical independent phase and
transports them to augmented `L²` orthogonality at every pair of translates.
Consequently the literal cumulative one-copy fields have additive second
moments and additive weights in every supplied finite periodic resolution.
The same additivity follows for the native transverse spectral energy and for
increments between nested dyadic cutoffs.

This is the orthogonality part of `qadd`, with the physical E3 law retained as
an explicit hypothesis. It does not construct the DKKLM full-plane law or its
sign law, a nonperiodic spectral measure, the quantitative transverse-energy
bound, `qhtail`, `qhcomp`, or O1.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Classical

namespace SquareIce.Analysis.CumulativePhysicalOrthogonality

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- One literal native normalized dyadic band in the augmented Hilbert space. -/
noncomputable def dyadicObservable (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) : H D :=
  fieldObservable D (dyadicNormalizedPhaseField D hfinite n)

private lemma coeFn_translate_dyadicObservable (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (z : Lattice) :
    PhaseAugmented.translateLp D 2 z (dyadicObservable D hfinite n) =ᵐ[law D]
      fun a => (normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n)
        a.2 z a.1 : ℂ) := by
  exact translateLp_fieldObservable D (dyadicNormalizedPhaseField D hfinite n) z

/-- **Augmented cross covariance at arbitrary translates.** Integrability is
provided by the actual `L²` inner product, and Fubini then uses the fixed-phase
E3 cross-moment identity. No independent seed-wise sign model is introduced. -/
theorem inner_translate_dyadic_eq_zero_of_ne
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (z w : Lattice) :
    ⟪PhaseAugmented.translateLp D 2 z (dyadicObservable D hfinite m),
      PhaseAugmented.translateLp D 2 w (dyadicObservable D hfinite n)⟫_ℂ = 0 := by
  let r : PhaseAugmented.Ω → ℝ := fun a =>
    normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) a.2 z a.1 *
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) a.2 w a.1
  have hrep :
      (fun a => ⟪(PhaseAugmented.translateLp D 2 z
          (dyadicObservable D hfinite m)) a,
        (PhaseAugmented.translateLp D 2 w
          (dyadicObservable D hfinite n)) a⟫_ℂ) =ᵐ[law D]
        fun a => (r a : ℂ) := by
    filter_upwards [coeFn_translate_dyadicObservable D hfinite m z,
      coeFn_translate_dyadicObservable D hfinite n w] with a hm hn
    rw [hm, hn]
    simp only [RCLike.inner_apply, Complex.conj_ofReal, r]
    norm_cast
    ring
  have hcomp : Integrable (fun a => (r a : ℂ)) (law D) :=
    (L2.integrable_inner (𝕜 := ℂ)
      (PhaseAugmented.translateLp D 2 z (dyadicObservable D hfinite m))
      (PhaseAugmented.translateLp D 2 w (dyadicObservable D hfinite n))).congr hrep
  rw [L2.inner_def, integral_congr_ae hrep, integral_prod_symm _ hcomp]
  have hphase (σ : Phase) : (∫ ω, (r (ω, σ) : ℂ) ∂D.π) = 0 := by
    rw [show (fun ω => (r (ω, σ) : ℂ)) = fun ω =>
      ((normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) σ z ω *
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ w ω : ℝ) : ℂ)
      from rfl]
    calc
      (∫ ω, ((normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) σ z ω *
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ w ω : ℝ) : ℂ) ∂D.π) =
          ((∫ ω, normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) σ z ω *
            normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ w ω ∂D.π : ℝ) : ℂ) :=
        integral_ofReal
      _ = 0 := by rw [S.integral_originalPhaseCrossMoment_of_ne hfinite hmn σ z w]; rfl
  simp_rw [hphase, integral_zero]

/-- Distinct native dyadic bands are orthogonal at the origin. -/
theorem inner_dyadic_eq_zero_of_ne
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) :
    ⟪dyadicObservable D hfinite m, dyadicObservable D hfinite n⟫_ℂ = 0 := by
  have h := inner_translate_dyadic_eq_zero_of_ne S hfinite hmn (0 : Lattice) (0 : Lattice)
  simpa only [PhaseAugmented.translateLp_zero] using h

/-- Every Fourier modal cross term between distinct native bands vanishes. -/
theorem inner_mode_dyadic_eq_zero_of_ne
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period] (P : AugmentedCutoffSpectral.TranslationPeriod D period) (q : Freq period)
    {m n : ℕ} (hmn : m ≠ n) :
    ⟪modeOperator D q (dyadicObservable D hfinite m),
      modeOperator D q (dyadicObservable D hfinite n)⟫_ℂ = 0 := by
  have hadj := ContinuousLinearMap.adjoint_inner_right (modeOperator D q)
    (dyadicObservable D hfinite m) (modeOperator D q (dyadicObservable D hfinite n))
  rw [(P.isSelfAdjoint_modeOperator q).adjoint_eq,
    P.modeOperator_modeOperator] at hadj
  rw [← hadj, modeOperator_apply]
  simp only [inner_smul_right, inner_sum]
  have hterm (a : Freq period) :
      ⟪dyadicObservable D hfinite m,
        PhaseAugmented.translateLp D 2 (PeriodicPhysicalSpectral.TranslationPeriod.point a)
          (dyadicObservable D hfinite n)⟫_ℂ = 0 := by
    have h := inner_translate_dyadic_eq_zero_of_ne S hfinite hmn
      (0 : Lattice) (PeriodicPhysicalSpectral.TranslationPeriod.point a)
    simpa only [PhaseAugmented.translateLp_zero] using h
  simp [hterm]

private lemma norm_add_sq_re' (D : StationaryModel) (x y : H D) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * re ⟪x, y⟫_ℂ := by
  calc
    ‖x + y‖ ^ 2 = re ⟪x + y, x + y⟫_ℂ := (inner_self_eq_norm_sq _).symm
    _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * re ⟪x, y⟫_ℂ := by
      simp only [inner_add_left, inner_add_right, map_add]
      rw [inner_re_symm y x, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
      ring

private lemma norm_sum_sq_eq_sum_of_pairwise (D : StationaryModel)
    (s : Finset ℕ) (f : ℕ → H D)
    (horth : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ⟪f m, f n⟫_ℂ = 0) :
    ‖∑ n ∈ s, f n‖ ^ 2 = ∑ n ∈ s, ‖f n‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_re']
      have hcross : ⟪f a, ∑ n ∈ s, f n⟫_ℂ = 0 := by
        rw [inner_sum]
        apply Finset.sum_eq_zero
        intro n hn
        exact horth a (Finset.mem_insert_self a s) n (Finset.mem_insert_of_mem hn)
          (by intro h; subst n; exact ha hn)
      rw [hcross]
      have htail : ‖∑ n ∈ s, f n‖ ^ 2 = ∑ n ∈ s, ‖f n‖ ^ 2 := by
        apply ih
        intro m hm n hn hmn
        exact horth m (Finset.mem_insert_of_mem hm) n (Finset.mem_insert_of_mem hn) hmn
      rw [htail]
      simp

/-- All finite cumulative augmented second moments are exactly additive over
the literal native dyadic bands. -/
theorem cumulative_secondMoment_eq_sum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) :
    ‖cumulativeObservable D hfinite N‖ ^ 2 =
      ∑ n ∈ Finset.range (N + 1), ‖dyadicObservable D hfinite n‖ ^ 2 := by
  rw [cumulativeObservable_eq_sum]
  apply norm_sum_sq_eq_sum_of_pairwise
  intro m _hm n _hn hmn
  exact inner_dyadic_eq_zero_of_ne S hfinite hmn

/-- The existing level-one additivity gate is discharged by the actual E3
physical-component law, rather than by a new additivity premise. -/
theorem levelOne_cumulative_secondMoment
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    ‖cumulativeObservable D hfinite 1‖ ^ 2 =
      ‖dyadicObservable D hfinite 0‖ ^ 2 + ‖dyadicObservable D hfinite 1‖ ^ 2 := by
  apply (levelOne_cumulative_secondMoment_additivity_iff D hfinite).2
  change re ⟪dyadicObservable D hfinite 0, dyadicObservable D hfinite 1⟫_ℂ = 0
  rw [inner_dyadic_eq_zero_of_ne S hfinite (by decide : (0 : ℕ) ≠ 1)]
  rfl

/-- In every supplied finite periodic resolution, all cumulative spectral
weights are additive over the native dyadic bands, including the zero mode. -/
theorem cumulativeSpectralWeight_eq_sum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period] (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    (q : Freq period) (N : ℕ) :
    cumulativeSpectralWeight D hfinite q N =
      ∑ n ∈ Finset.range (N + 1), spectralWeight D q (dyadicObservable D hfinite n) := by
  unfold cumulativeSpectralWeight spectralWeight
  rw [cumulativeObservable_eq_sum]
  simp_rw [map_sum]
  apply norm_sum_sq_eq_sum_of_pairwise
  intro m _hm n _hn hmn
  exact inner_mode_dyadic_eq_zero_of_ne S hfinite P q hmn

/-- The native transverse spectral energy of a cumulative cutoff is the sum of
its dyadic-band energies in any supplied finite periodic resolution. -/
theorem cumulative_spectralEnergy_eq_sum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period] (P : AugmentedCutoffSpectral.TranslationPeriod D period) (N : ℕ) :
    spectralEnergy (n := period) D (cumulativeObservable D hfinite N) =
      ∑ n ∈ Finset.range (N + 1),
        spectralEnergy (n := period) D (dyadicObservable D hfinite n) := by
  unfold spectralEnergy SquareIce.Transverse.energySum
  calc
    (∑ q : Freq period, SquareIce.Transverse.harmonicMultiplier
        (spectralSinSq q 0) (spectralSinSq q 1) *
          spectralWeight D q (cumulativeObservable D hfinite N)) =
        ∑ q : Freq period, ∑ n ∈ Finset.range (N + 1),
          SquareIce.Transverse.harmonicMultiplier (spectralSinSq q 0)
            (spectralSinSq q 1) * spectralWeight D q (dyadicObservable D hfinite n) := by
      apply Finset.sum_congr rfl
      intro q _hq
      rw [show spectralWeight D q (cumulativeObservable D hfinite N) =
        ∑ n ∈ Finset.range (N + 1), spectralWeight D q (dyadicObservable D hfinite n) from
        cumulativeSpectralWeight_eq_sum S hfinite P q N, Finset.mul_sum]
    _ = ∑ n ∈ Finset.range (N + 1), ∑ q : Freq period,
          SquareIce.Transverse.harmonicMultiplier (spectralSinSq q 0)
            (spectralSinSq q 1) * spectralWeight D q (dyadicObservable D hfinite n) :=
      Finset.sum_comm

/-- Nested dyadic cutoffs have exactly the expected tail increment in total
second moment. The tail runs through levels `M+1, ..., N`. -/
theorem cumulative_secondMoment_sub_eq_sum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) :
    ‖cumulativeObservable D hfinite N‖ ^ 2 - ‖cumulativeObservable D hfinite M‖ ^ 2 =
      ∑ n ∈ Finset.Ico (M + 1) (N + 1), ‖dyadicObservable D hfinite n‖ ^ 2 := by
  rw [cumulative_secondMoment_eq_sum S hfinite, cumulative_secondMoment_eq_sum S hfinite]
  have h := Finset.sum_range_add_sum_Ico
    (fun n => ‖dyadicObservable D hfinite n‖ ^ 2) (Nat.succ_le_succ hMN)
  linarith

/-- Spectral-weight form of the cumulative cutoff increment. No quantitative
upper or lower energy bound is hidden in this identity. -/
theorem cumulativeSpectralWeight_sub_eq_sum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period] (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    (q : Freq period) {M N : ℕ} (hMN : M ≤ N) :
    cumulativeSpectralWeight D hfinite q N - cumulativeSpectralWeight D hfinite q M =
      ∑ n ∈ Finset.Ico (M + 1) (N + 1),
        spectralWeight D q (dyadicObservable D hfinite n) := by
  rw [cumulativeSpectralWeight_eq_sum S hfinite P,
    cumulativeSpectralWeight_eq_sum S hfinite P]
  have h := Finset.sum_range_add_sum_Ico
    (fun n => spectralWeight D q (dyadicObservable D hfinite n)) (Nat.succ_le_succ hMN)
  linarith

/-- `qadd`-style exact transverse-energy increment between two literal dyadic
cutoffs, stated separately for every supplied finite periodic resolution. -/
theorem cumulative_spectralEnergy_sub_eq_sum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period] (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    {M N : ℕ} (hMN : M ≤ N) :
    spectralEnergy (n := period) D (cumulativeObservable D hfinite N) -
        spectralEnergy (n := period) D (cumulativeObservable D hfinite M) =
      ∑ n ∈ Finset.Ico (M + 1) (N + 1),
        spectralEnergy (n := period) D (dyadicObservable D hfinite n) := by
  rw [cumulative_spectralEnergy_eq_sum S hfinite P,
    cumulative_spectralEnergy_eq_sum S hfinite P]
  have h := Finset.sum_range_add_sum_Ico
    (fun n => spectralEnergy (n := period) D (dyadicObservable D hfinite n))
    (Nat.succ_le_succ hMN)
  linarith

end

end SquareIce.Analysis.CumulativePhysicalOrthogonality
