/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.PhaseZeroScalarCoefficientBridge

/-!
# Phase-retaining scalar reductions of a two-phase cutoff

The old scalar-promotion interface forces `F₁ = F₀`.  This file does not make
that assumption.  A covariant two-phase field has an exact Fourier
decomposition into a fully covariant scalar mean and a checkerboard-twisted
odd part.  The phase mean has no four-face agreement with phase zero unless
the odd part vanishes.  We also calculate the omitted increment of the native
parity-selected scalar representative, retaining its origin defect.

All results apply at every cutoff.  Bounded covariance does not assert the
stronger whole-function finite range required by `FiniteRangeFaceField`.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set

local instance phaseFourierFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- Bounded real face data with even scalar covariance and odd sign-reversing
covariance.  This is the complementary channel to `BoundedCovariantFaceField`. -/
structure BoundedOddTwistedFaceField where
  toFun : Environment → Lattice → ℝ
  measurable_toFun : ∀ x, Measurable (fun ω => toFun ω x)
  bound : ℝ
  norm_le : ∀ ω x, ‖toFun ω x‖ ≤ bound
  covariant_even : ∀ z, EvenFace z → ∀ ω x,
    toFun (translate z ω) x = toFun ω (x + z)
  covariant_odd : ∀ z, OddFace z → ∀ ω x,
    toFun (translate z ω) x = -toFun ω (x + z)

/-- The phase average is genuinely scalar-covariant, including under odd
translations.  No equality of the two input phase fields is used. -/
noncomputable def phaseMeanField (F : BoundedCovariantPhaseFaceField) :
    BoundedCovariantFaceField where
  toFun ω x := (F.toFun 0 ω x + F.toFun 1 ω x) / 2
  measurable_toFun x := ((F.measurable_toFun 0 x).add (F.measurable_toFun 1 x)).div_const 2
  bound := F.bound
  norm_le ω x := by
    calc
      ‖(F.toFun 0 ω x + F.toFun 1 ω x) / 2‖
          ≤ (‖F.toFun 0 ω x‖ + ‖F.toFun 1 ω x‖) / 2 := by
        rw [div_eq_mul_inv]
        exact (norm_mul_le _ _).trans <| by
          have hn := norm_add_le (F.toFun 0 ω x) (F.toFun 1 ω x)
          have hi : ‖(2 : ℝ)⁻¹‖ = 1 / 2 := by norm_num
          rw [hi]
          nlinarith [norm_nonneg (F.toFun 0 ω x + F.toFun 1 ω x)]
      _ ≤ F.bound := by
        have h₀ := F.norm_le 0 ω x
        have h₁ := F.norm_le 1 ω x
        linarith
  covariant z ω x := by
    rcases evenFace_or_oddFace z with hz | hz
    · have h₀ := F.covariant 0 z ω x
      have h₁ := F.covariant 1 z ω x
      simp only [phaseIncrement_eq_zero_of_even hz, add_zero] at h₀ h₁
      rw [h₀, h₁]
    · have h₀ := F.covariant 0 z ω x
      have h₁ := F.covariant 1 z ω x
      simp only [phaseIncrement_eq_one_of_odd hz, zero_add,
        show (1 : Phase) + 1 = 0 by decide] at h₀ h₁
      rw [h₀, h₁]
      ring

/-- The half phase difference has exact checkerboard-twisted covariance. -/
noncomputable def phaseOddField (F : BoundedCovariantPhaseFaceField) :
    BoundedOddTwistedFaceField where
  toFun ω x := (F.toFun 0 ω x - F.toFun 1 ω x) / 2
  measurable_toFun x := ((F.measurable_toFun 0 x).sub (F.measurable_toFun 1 x)).div_const 2
  bound := F.bound
  norm_le ω x := by
    calc
      ‖(F.toFun 0 ω x - F.toFun 1 ω x) / 2‖
          ≤ (‖F.toFun 0 ω x‖ + ‖F.toFun 1 ω x‖) / 2 := by
        rw [div_eq_mul_inv]
        exact (norm_mul_le _ _).trans <| by
          have hn := norm_sub_le (F.toFun 0 ω x) (F.toFun 1 ω x)
          have hi : ‖(2 : ℝ)⁻¹‖ = 1 / 2 := by norm_num
          rw [hi]
          nlinarith [norm_nonneg (F.toFun 0 ω x - F.toFun 1 ω x)]
      _ ≤ F.bound := by
        have h₀ := F.norm_le 0 ω x
        have h₁ := F.norm_le 1 ω x
        linarith
  covariant_even z hz ω x := by
    have h₀ := F.covariant 0 z ω x
    have h₁ := F.covariant 1 z ω x
    simp only [phaseIncrement_eq_zero_of_even hz, add_zero] at h₀ h₁
    rw [h₀, h₁]
  covariant_odd z hz ω x := by
    have h₀ := F.covariant 0 z ω x
    have h₁ := F.covariant 1 z ω x
    simp only [phaseIncrement_eq_one_of_odd hz, zero_add,
      show (1 : Phase) + 1 = 0 by decide] at h₀ h₁
    rw [h₀, h₁]
    ring

@[simp] theorem phaseMeanField_apply (F : BoundedCovariantPhaseFaceField)
    (ω : Environment) (x : Lattice) :
    (phaseMeanField F).toFun ω x = (F.toFun 0 ω x + F.toFun 1 ω x) / 2 := rfl

@[simp] theorem phaseOddField_apply (F : BoundedCovariantPhaseFaceField)
    (ω : Environment) (x : Lattice) :
    (phaseOddField F).toFun ω x = (F.toFun 0 ω x - F.toFun 1 ω x) / 2 := rfl

/-- Exact phase-zero reconstruction; the odd channel is not discarded. -/
theorem phaseZero_eq_mean_add_odd (F : BoundedCovariantPhaseFaceField)
    (ω : Environment) (x : Lattice) :
    F.toFun 0 ω x = (phaseMeanField F).toFun ω x + (phaseOddField F).toFun ω x := by
  simp only [phaseMeanField_apply, phaseOddField_apply]
  ring

/-- Exact phase-one reconstruction with the opposite odd-channel sign. -/
theorem phaseOne_eq_mean_sub_odd (F : BoundedCovariantPhaseFaceField)
    (ω : Environment) (x : Lattice) :
    F.toFun 1 ω x = (phaseMeanField F).toFun ω x - (phaseOddField F).toFun ω x := by
  simp only [phaseMeanField_apply, phaseOddField_apply]
  ring

/-- The precise obstruction to treating the scalar mean as a phase-zero promoter. -/
theorem mean_eq_phaseZero_iff_odd_eq_zero (F : BoundedCovariantPhaseFaceField)
    (ω : Environment) (x : Lattice) :
    (phaseMeanField F).toFun ω x = F.toFun 0 ω x ↔
      (phaseOddField F).toFun ω x = 0 := by
  rw [phaseZero_eq_mean_add_odd F ω x]
  constructor <;> intro h <;> simp only [phaseMeanField_apply, phaseOddField_apply] at h ⊢ <;> linarith

/-- The original unphased field is the scalar mean plus the odd residual, at
all cutoffs and all faces. -/
theorem cumulativeUnphased_eq_mean_add_odd (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (ω : Environment) (x : Lattice) :
    (cumulativeUnphasedFaceField D hfinite N).toFun ω x =
      (phaseMeanField (cumulativeNormalizedPhaseField D hfinite N)).toFun ω x +
        (phaseOddField (cumulativeNormalizedPhaseField D hfinite N)).toFun ω x := by
  rw [← cumulativeNormalizedPhaseField_zero_eq_unphased D hfinite N]
  exact phaseZero_eq_mean_add_odd _ _ _

/-- The anchored cumulative representative differs from the scalar mean by
exactly the same odd residual, at arbitrary cutoff. -/
theorem cumulativePhaseOne_eq_mean_sub_odd (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (ω : Environment) (x : Lattice) :
    (cumulativeNormalizedPhaseField D hfinite N).toFun 1 ω x =
      (phaseMeanField (cumulativeNormalizedPhaseField D hfinite N)).toFun ω x -
        (phaseOddField (cumulativeNormalizedPhaseField D hfinite N)).toFun ω x :=
  phaseOne_eq_mean_sub_odd _ _ _

/-- The omitted increment associated with an arbitrary bounded scalar cutoff. -/
noncomputable def scalarOmittedIncrement (G : BoundedCovariantFaceField)
    (x : Lattice) (ω : Environment) : ℂ :=
  (((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) : ℂ) -
    ((G.toFun ω x - G.toFun ω 0 : ℝ) : ℂ)

/-- The mean scalar omitted increment is the exact two-phase average.  This is
the replacement for the phase-zero-only identity: both paths remain present. -/
theorem scalarOmittedIncrement_phaseMean (F : BoundedCovariantPhaseFaceField)
    (x : Lattice) (ω : Environment) :
    scalarOmittedIncrement (phaseMeanField F) x ω =
      (phaseOmittedIncrement F x (ω, 0) + phaseOmittedIncrement F x (ω, 1)) / 2 := by
  simp only [scalarOmittedIncrement, phaseOmittedIncrement, phaseMeanField_apply]
  push_cast
  ring

/-- The odd-channel gradient has no physical-height term.  Its sign convention
makes phase zero the sum of the mean and odd omitted increments. -/
noncomputable def oddChannelIncrement (F : BoundedCovariantPhaseFaceField)
    (x : Lattice) (ω : Environment) : ℂ :=
  -(((phaseOddField F).toFun ω x - (phaseOddField F).toFun ω 0 : ℝ) : ℂ)

/-- Exact half-difference formula for the odd omitted channel. -/
theorem oddChannelIncrement_eq_half_sub (F : BoundedCovariantPhaseFaceField)
    (x : Lattice) (ω : Environment) :
    oddChannelIncrement F x ω =
      (phaseOmittedIncrement F x (ω, 0) - phaseOmittedIncrement F x (ω, 1)) / 2 := by
  simp only [oddChannelIncrement, phaseOmittedIncrement, phaseOddField_apply]
  push_cast
  ring

/-- The two-channel omitted-increment decomposition, with no dropped residual. -/
theorem phaseZero_omitted_eq_mean_add_odd (F : BoundedCovariantPhaseFaceField)
    (x : Lattice) (ω : Environment) :
    phaseOmittedIncrement F x (ω, 0) =
      scalarOmittedIncrement (phaseMeanField F) x ω + oddChannelIncrement F x ω := by
  rw [scalarOmittedIncrement_phaseMean, oddChannelIncrement_eq_half_sub]
  ring

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge


namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativeSpectralGradient

noncomputable section

/-- The two path sums retained by the scalar phase mean. -/
noncomputable def meanCumulativePathSum (D : StationaryModel) (N : ℕ)
    (ω : Environment) {u v : Lattice} (p : ComponentFacePath u v) : ℝ :=
  (cumulativePhasePathSum D N 0 ω p + cumulativePhasePathSum D N 1 ω p) / 2

/-- Gradients of the scalar mean are averages of the two honest phase-path
sums.  The anchored odd path is not replaced by the unphased one. -/
theorem phaseMean_sub_eq_meanCumulativePathSum (D : StationaryModel) (N : ℕ)
    (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p) :
    ∀ᵐ ω ∂D.π,
      (phaseMeanField F).toFun ω x - (phaseMeanField F).toFun ω 0 =
        meanCumulativePathSum D N ω p := by
  filter_upwards [hgradient 0, hgradient 1] with ω h₀ h₁
  simp only [phaseMeanField_apply, meanCumulativePathSum]
  rw [show (F.toFun 0 ω x + F.toFun 1 ω x) / 2 -
      (F.toFun 0 ω 0 + F.toFun 1 ω 0) / 2 =
      ((F.toFun 0 ω x - F.toFun 0 ω 0) +
        (F.toFun 1 ω x - F.toFun 1 ω 0)) / 2 by ring,
    h₀, h₁]

/-- The canonical native phase dictionary therefore gives a scalar-mean path
identity at every cumulative cutoff and along every finite component path. -/
theorem cumulative_mean_sub_eq_meanCumulativePathSum (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) {x : Lattice} (p : ComponentFacePath 0 x) :
    ∀ᵐ ω ∂D.π,
      (phaseMeanField (cumulativeNormalizedPhaseField D hfinite N)).toFun ω x -
        (phaseMeanField (cumulativeNormalizedPhaseField D hfinite N)).toFun ω 0 =
          meanCumulativePathSum D N ω p := by
  apply phaseMean_sub_eq_meanCumulativePathSum D N _ p
  intro σ
  simpa only [cumulativePhaseValue] using
    cumulativePhaseValue_sub_eq_cumulativePhasePathSum D hfinite N σ p

/-- Origin disagreement between the two phases.  This is the error that the
old face-agreement hypothesis forced to be zero. -/
noncomputable def phaseOriginDefect (F : BoundedCovariantPhaseFaceField)
    (σ : Phase) (ω : Environment) : ℝ :=
  F.toFun σ ω 0 - F.toFun 0 ω 0

@[simp] theorem phaseOriginDefect_zero (F : BoundedCovariantPhaseFaceField)
    (ω : Environment) : phaseOriginDefect F 0 ω = 0 := by
  simp [phaseOriginDefect]

/-- The parity-selected scalar representative already used by the changing
cell construction. -/
noncomputable abbrev paritySelectedField (F : BoundedCovariantPhaseFaceField) :
    BoundedCovariantFaceField := ComponentNormalized.toBoundedCovariantFaceField F

/-- Its omitted increment equals the same-parity phase increment minus the
origin defect.  At even faces the defect vanishes; at odd faces it remains. -/
theorem scalarOmittedIncrement_paritySelected (F : BoundedCovariantPhaseFaceField)
    (x : Lattice) (ω : Environment) :
    scalarOmittedIncrement (paritySelectedField F) x ω =
      phaseOmittedIncrement F x (ω, phaseIncrement x) -
        ((phaseOriginDefect F (phaseIncrement x) ω : ℝ) : ℂ) := by
  simp only [scalarOmittedIncrement, phaseOmittedIncrement, phaseOriginDefect,
    paritySelectedField, ComponentNormalized.toBoundedCovariantFaceField_apply,
    phaseIncrement_zero]
  push_cast
  ring

/-- In particular the diagonal scalar omitted increment has no phase-defect
term, while the two negative coordinate faces retain it. -/
theorem scalarOmittedIncrement_paritySelected_even (F : BoundedCovariantPhaseFaceField)
    {x : Lattice} (hx : EvenFace x) (ω : Environment) :
    scalarOmittedIncrement (paritySelectedField F) x ω =
      phaseOmittedIncrement F x (ω, 0) := by
  rw [scalarOmittedIncrement_paritySelected, phaseIncrement_eq_zero_of_even hx,
    phaseOriginDefect_zero]
  simp

/-- A direct arbitrary-cutoff formula for the origin defect of the true
cumulative field: it is an anchored translate of the original unphased field. -/
theorem cumulative_phaseOriginDefect_one (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (ω : Environment) :
    phaseOriginDefect (cumulativeNormalizedPhaseField D hfinite N) 1 ω =
      (cumulativeUnphasedFaceField D hfinite N).toFun
        (translate phaseOneAnchor ω) (-phaseOneAnchor) -
      (cumulativeUnphasedFaceField D hfinite N).toFun ω 0 := by
  simp only [phaseOriginDefect]
  rw [show (cumulativeNormalizedPhaseField D hfinite N).toFun 1 ω 0 =
      (cumulativeUnphasedFaceField D hfinite N).toFun
        (translate phaseOneAnchor ω) (-phaseOneAnchor) by
    change (∑ n ∈ Finset.range (N + 1), normalizedPhaseValue
      (AEActualBandData.dyadicBand D hfinite n) 1 0 ω) = _
    simp only [normalizedPhaseValue_one, zero_sub, cumulativeUnphasedFaceField_apply],
    cumulativeNormalizedPhaseField_zero_eq_unphased]

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge


namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge

open SquareIce SquareIce.Environment CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- Squared-norm convexity for the uniform two-phase average. -/
theorem norm_phaseAverage_sq_le (z w : ℂ) :
    ‖(z + w) / 2‖ ^ 2 ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  have ht := norm_add_le z w
  have hd : ‖(z + w) / 2‖ = ‖z + w‖ / 2 := by
    rw [norm_div]
    norm_num
  rw [hd]
  nlinarith [norm_nonneg z, norm_nonneg w, norm_nonneg (z + w),
    sq_nonneg (‖z‖ - ‖w‖)]

/-- Fourth-power convexity for the same average, obtained by applying the
square estimate twice rather than dropping either phase sector. -/
theorem norm_phaseAverage_pow_four_le (z w : ℂ) :
    ‖(z + w) / 2‖ ^ 4 ≤ (‖z‖ ^ 4 + ‖w‖ ^ 4) / 2 := by
  have hs := norm_phaseAverage_sq_le z w
  have hsquare : (‖(z + w) / 2‖ ^ 2) ^ 2 ≤
      (((‖z‖ ^ 2 + ‖w‖ ^ 2) / 2) ^ 2) := by
    apply (sq_le_sq₀ (sq_nonneg _) (by positivity)).mpr
    exact hs
  calc
    ‖(z + w) / 2‖ ^ 4 = (‖(z + w) / 2‖ ^ 2) ^ 2 := by ring
    _ ≤ ((‖z‖ ^ 2 + ‖w‖ ^ 2) / 2) ^ 2 := hsquare
    _ ≤ (‖z‖ ^ 4 + ‖w‖ ^ 4) / 2 := by
      nlinarith [sq_nonneg (‖z‖ ^ 2 - ‖w‖ ^ 2), norm_nonneg z, norm_nonneg w]

/-- Conditional phase averaging is an exact second-moment contraction.  The
hypothesis is the literal scalar-mean representative, not phase blindness. -/
theorem phaseMean_moment_two_le (D : StationaryModel)
    (v₀ : Lp ℂ 2 D.π) (v : Lp ℂ 2 (law D))
    (hmean : ∀ᵐ ω ∂D.π, v₀ ω = (v (ω, 0) + v (ω, 1)) / 2) :
    ‖v₀‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let f : Ω → ℝ := fun a => ‖v a‖ ^ 2
  have hf : Integrable f (law D) :=
    (Lp.memLp v).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hf₀ : Integrable (fun ω => ‖v₀ ω‖ ^ 2) D.π :=
    (Lp.memLp v₀).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hpoint : (fun ω => ‖v₀ ω‖ ^ 2) ≤ᵐ[D.π]
      fun ω => ∫ σ, f (ω, σ) ∂phaseLaw := by
    filter_upwards [hmean] with ω hω
    rw [integral_phaseLaw_eq_sector_average]
    change ‖v₀ ω‖ ^ 2 ≤ (‖v (ω, 0)‖ ^ 2 + ‖v (ω, 1)‖ ^ 2) / 2
    rw [hω]
    exact norm_phaseAverage_sq_le _ _
  calc
    ‖v₀‖ ^ 2 = ∫ ω, ‖v₀ ω‖ ^ 2 ∂D.π := norm_Lp_two v₀
    _ ≤ ∫ ω, ∫ σ, f (ω, σ) ∂phaseLaw ∂D.π :=
      integral_mono_ae hf₀ hf.integral_prod_left hpoint
    _ = ∫ a, f a ∂law D := (integral_prod f hf).symm
    _ = ‖v‖ ^ 2 := (norm_Lp_two v).symm

/-- Fourth-moment form of the exact phase-mean contraction. -/
theorem phaseMean_moment_four_le (D : StationaryModel)
    (v₀ : Lp ℂ 4 D.π) (v : Lp ℂ 4 (law D))
    (hmean : ∀ᵐ ω ∂D.π, v₀ ω = (v (ω, 0) + v (ω, 1)) / 2) :
    ‖v₀‖ ^ 4 ≤ ‖v‖ ^ 4 := by
  let f : Ω → ℝ := fun a => ‖v a‖ ^ 4
  have hf : Integrable f (law D) :=
    (Lp.memLp v).integrable_norm_pow (by norm_num : 4 ≠ 0)
  have hf₀ : Integrable (fun ω => ‖v₀ ω‖ ^ 4) D.π :=
    (Lp.memLp v₀).integrable_norm_pow (by norm_num : 4 ≠ 0)
  have hpoint : (fun ω => ‖v₀ ω‖ ^ 4) ≤ᵐ[D.π]
      fun ω => ∫ σ, f (ω, σ) ∂phaseLaw := by
    filter_upwards [hmean] with ω hω
    rw [integral_phaseLaw_eq_sector_average]
    change ‖v₀ ω‖ ^ 4 ≤ (‖v (ω, 0)‖ ^ 4 + ‖v (ω, 1)‖ ^ 4) / 2
    rw [hω]
    exact norm_phaseAverage_pow_four_le _ _
  calc
    ‖v₀‖ ^ 4 = ∫ ω, ‖v₀ ω‖ ^ 4 ∂D.π := norm_Lp_four v₀
    _ ≤ ∫ ω, ∫ σ, f (ω, σ) ∂phaseLaw ∂D.π :=
      integral_mono_ae hf₀ hf.integral_prod_left hpoint
    _ = ∫ a, f a ∂law D := (integral_prod f hf).symm
    _ = ‖v‖ ^ 4 := (norm_Lp_four v).symm

/-- A scalar face equal to the mean of the two omitted increments has second
moment bounded by the full augmented omitted increment, with constant one. -/
theorem scalarMean_toLp_two_moment_le_phaseOmittedIncrementLp
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p)
    (χ : StreamBoundedFace D)
    (hχ : ∀ᵐ ω ∂D.π,
      (phaseOmittedIncrement F x (ω, 0) + phaseOmittedIncrement F x (ω, 1)) / 2 =
        χ.complex ω) :
    ‖χ.toLp 2‖ ^ 2 ≤
      ‖phaseOmittedIncrementLp D E hradius hβ N F p hgradient‖ ^ 2 := by
  apply phaseMean_moment_two_le D (χ.toLp 2)
  filter_upwards [ae_phaseZero_of_ae D
      (coeFn_phaseOmittedIncrementLp D E hradius hβ N F p hgradient),
    ae_phaseOne_of_ae D
      (coeFn_phaseOmittedIncrementLp D E hradius hβ N F p hgradient),
    χ.coeFn_toLp 2, hχ] with ω hzero hone hscalar hraw
  rw [hscalar, hzero, hone, hraw]

/-- Constant-one fourth-moment counterpart for the scalar mean. -/
theorem scalarMean_toLp_four_moment_le_phaseOmittedIncrementLp4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p)
    (χ : StreamBoundedFace D)
    (hχ : ∀ᵐ ω ∂D.π,
      (phaseOmittedIncrement F x (ω, 0) + phaseOmittedIncrement F x (ω, 1)) / 2 =
        χ.complex ω) :
    ‖χ.toLp 4‖ ^ 4 ≤
      ‖phaseOmittedIncrementLp4 D E hradius hβ N F p hgradient‖ ^ 4 := by
  apply phaseMean_moment_four_le D (χ.toLp 4)
  filter_upwards [ae_phaseZero_of_ae D
      (coeFn_phaseOmittedIncrementLp4 D E hradius hβ N F p hgradient),
    ae_phaseOne_of_ae D
      (coeFn_phaseOmittedIncrementLp4 D E hradius hβ N F p hgradient),
    χ.coeFn_toLp 4, hχ] with ω hzero hone hscalar hraw
  rw [hscalar, hzero, hone, hraw]

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge


namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge

open SquareIce SquareIce.Environment CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- South scalar-mean omitted increment as the literal two-phase average. -/
theorem omittedNegY_phaseMean_average (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (ω : Environment) :
    (omittedNegYFace D (StationaryModel.boundedCutoffFace (phaseMeanField F))).complex ω =
      (phaseOmittedIncrement F (-step 1) (ω, 0) +
        phaseOmittedIncrement F (-step 1) (ω, 1)) / 2 := by
  rw [StationaryModel.omittedNegYFace_boundedCutoffFace_complex]
  have h := scalarOmittedIncrement_phaseMean F (-step 1) ω
  simp only [scalarOmittedIncrement, normalizedHeight_zero] at h
  push_cast at h ⊢
  convert h using 1
  all_goals ring

/-- West scalar-mean omitted increment, retaining both anchored paths. -/
theorem omittedNegX_phaseMean_average (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (ω : Environment) :
    (omittedNegXFace D (StationaryModel.boundedCutoffFace (phaseMeanField F))).complex ω =
      (phaseOmittedIncrement F (-step 0) (ω, 0) +
        phaseOmittedIncrement F (-step 0) (ω, 1)) / 2 := by
  rw [StationaryModel.omittedNegXFace_boundedCutoffFace_complex]
  have h := scalarOmittedIncrement_phaseMean F (-step 0) ω
  simp only [scalarOmittedIncrement, normalizedHeight_zero] at h
  push_cast at h ⊢
  convert h using 1
  all_goals ring

/-- Diagonal scalar-mean omitted increment, again with no symmetry assumption. -/
theorem omittedNegDiagonal_phaseMean_average (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (ω : Environment) :
    (omittedNegDiagonalFace D
      (StationaryModel.boundedCutoffFace (phaseMeanField F))).complex ω =
      (phaseOmittedIncrement F (-(step 0 + step 1)) (ω, 0) +
        phaseOmittedIncrement F (-(step 0 + step 1)) (ω, 1)) / 2 := by
  rw [StationaryModel.omittedNegDiagonalFace_boundedCutoffFace_complex]
  have h := scalarOmittedIncrement_phaseMean F (-(step 0 + step 1)) ω
  simp only [scalarOmittedIncrement, normalizedHeight_zero] at h
  push_cast at h ⊢
  convert h using 1
  all_goals ring

/-- All three physical-face `L²` norms for the scalar mean are bounded by the
corresponding augmented phase norms, with no factor-two promotion loss. -/
theorem phaseMean_threeFace_two_le_phase
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    ‖(omittedNegYFace D
        (StationaryModel.boundedCutoffFace (phaseMeanField F))).toLp 2‖ ≤
        ‖phaseOmittedNegYLp D E hradius hβ N F C‖ ∧
    ‖(omittedNegXFace D
        (StationaryModel.boundedCutoffFace (phaseMeanField F))).toLp 2‖ ≤
        ‖phaseOmittedNegXLp D E hradius hβ N F C‖ ∧
    ‖(omittedNegDiagonalFace D
        (StationaryModel.boundedCutoffFace (phaseMeanField F))).toLp 2‖ ≤
        ‖phaseOmittedNegDiagonalLp D E hradius hβ N F C‖ := by
  have hy := scalarMean_toLp_two_moment_le_phaseOmittedIncrementLp
    D E hradius hβ N F C.negYPath C.negY_gradient
    (omittedNegYFace D (StationaryModel.boundedCutoffFace (phaseMeanField F)))
    (ae_of_all _ fun ω => (omittedNegY_phaseMean_average D F ω).symm)
  have hx := scalarMean_toLp_two_moment_le_phaseOmittedIncrementLp
    D E hradius hβ N F C.negXPath C.negX_gradient
    (omittedNegXFace D (StationaryModel.boundedCutoffFace (phaseMeanField F)))
    (ae_of_all _ fun ω => (omittedNegX_phaseMean_average D F ω).symm)
  have hd := scalarMean_toLp_two_moment_le_phaseOmittedIncrementLp
    D E hradius hβ N F C.negDiagonalPath C.negDiagonal_gradient
    (omittedNegDiagonalFace D (StationaryModel.boundedCutoffFace (phaseMeanField F)))
    (ae_of_all _ fun ω => (omittedNegDiagonal_phaseMean_average D F ω).symm)
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hy,
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hx,
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hd⟩

/-- The same constant-one comparison in `L⁴`. -/
theorem phaseMean_threeFace_four_le_phase
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    ‖(omittedNegYFace D
        (StationaryModel.boundedCutoffFace (phaseMeanField F))).toLp 4‖ ≤
        ‖phaseOmittedNegYLp4 D E hradius hβ N F C‖ ∧
    ‖(omittedNegXFace D
        (StationaryModel.boundedCutoffFace (phaseMeanField F))).toLp 4‖ ≤
        ‖phaseOmittedNegXLp4 D E hradius hβ N F C‖ ∧
    ‖(omittedNegDiagonalFace D
        (StationaryModel.boundedCutoffFace (phaseMeanField F))).toLp 4‖ ≤
        ‖phaseOmittedNegDiagonalLp4 D E hradius hβ N F C‖ := by
  have hy := scalarMean_toLp_four_moment_le_phaseOmittedIncrementLp4
    D E hradius hβ N F C.negYPath C.negY_gradient
    (omittedNegYFace D (StationaryModel.boundedCutoffFace (phaseMeanField F)))
    (ae_of_all _ fun ω => (omittedNegY_phaseMean_average D F ω).symm)
  have hx := scalarMean_toLp_four_moment_le_phaseOmittedIncrementLp4
    D E hradius hβ N F C.negXPath C.negX_gradient
    (omittedNegXFace D (StationaryModel.boundedCutoffFace (phaseMeanField F)))
    (ae_of_all _ fun ω => (omittedNegX_phaseMean_average D F ω).symm)
  have hd := scalarMean_toLp_four_moment_le_phaseOmittedIncrementLp4
    D E hradius hβ N F C.negDiagonalPath C.negDiagonal_gradient
    (omittedNegDiagonalFace D (StationaryModel.boundedCutoffFace (phaseMeanField F)))
    (ae_of_all _ fun ω => (omittedNegDiagonal_phaseMean_average D F ω).symm)
  exact ⟨le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (norm_nonneg _) hy,
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (norm_nonneg _) hx,
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
      (norm_nonneg (phaseOmittedNegDiagonalLp4 D E hradius hβ N F C)) hd⟩

/-- The weighted scalar-mean `N2xi` coefficient is bounded directly by the
actual phase coefficient. -/
theorem boundedPhaseMeanCelmass2N2xi_le_phase
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) (P : Datum2) :
    boundedCelmass2N2xi D (phaseMeanField F) P ≤
      phaseCelmass2N2xi D E hradius hβ N F C P := by
  obtain ⟨hy, hx, hd⟩ := phaseMean_threeFace_two_le_phase D E hradius hβ N F C
  unfold boundedCelmass2N2xi phaseCelmass2N2xi
  dsimp only
  gcongr

/-- Non-finite-range counterpart of the legacy three-face fourth coefficient. -/
noncomputable def boundedCelmass2N4 (D : StationaryModel)
    (G : BoundedCovariantFaceField) : ℝ :=
  ‖(omittedNegYFace D (StationaryModel.boundedCutoffFace G)).toLp 4‖ +
    ‖(omittedNegXFace D (StationaryModel.boundedCutoffFace G)).toLp 4‖ +
    ‖(omittedNegDiagonalFace D (StationaryModel.boundedCutoffFace G)).toLp 4‖

lemma boundedCelmass2N4_nonneg (D : StationaryModel)
    (G : BoundedCovariantFaceField) : 0 ≤ boundedCelmass2N4 D G := by
  unfold boundedCelmass2N4
  apply add_nonneg
  · apply add_nonneg
    · exact norm_nonneg ((omittedNegYFace D
        (StationaryModel.boundedCutoffFace G)).toLp 4)
    · exact norm_nonneg ((omittedNegXFace D
        (StationaryModel.boundedCutoffFace G)).toLp 4)
  · exact norm_nonneg ((omittedNegDiagonalFace D
      (StationaryModel.boundedCutoffFace G)).toLp 4)

/-- On a genuine finite-range field this is exactly the old scalar `N4`. -/
theorem boundedCelmass2N4_toBoundedCovariantFaceField
    (D : StationaryModel) (G : FiniteRangeFaceField) :
    boundedCelmass2N4 D (StationaryModel.toBoundedCovariantFaceField G) =
      celmass2N4 D G := by
  unfold boundedCelmass2N4 celmass2N4 omittedStreamFaceNorm
  rw [StationaryModel.boundedCutoffFace_toBoundedCovariantFaceField]

/-- Direct scalar-mean fourth-coefficient comparison, without renaming it as
the original unphased coefficient. -/
theorem boundedPhaseMeanCelmass2N4_le_phase
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    boundedCelmass2N4 D (phaseMeanField F) ≤
      phaseCelmass2N4 D E hradius hβ N F C := by
  obtain ⟨hy, hx, hd⟩ := phaseMean_threeFace_four_le_phase D E hradius hβ N F C
  unfold boundedCelmass2N4 phaseCelmass2N4
  linarith

/-- Transport a phase `N2` budget to the scalar-mean coefficient with unchanged
constant. -/
theorem phaseMean_hN2_of_phase_hN2
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) (P : Datum2)
    {r s C2 T : ℝ}
    (hphase : 4 * (r * s * phaseCelmass2N2xi D E hradius hβ N F C P) ^ 2 ≤ C2 * T) :
    4 * (r * s * boundedCelmass2N2xi D (phaseMeanField F) P) ^ 2 ≤ C2 * T := by
  have hN := boundedPhaseMeanCelmass2N2xi_le_phase D E hradius hβ N F C P
  have hsquare : (boundedCelmass2N2xi D (phaseMeanField F) P) ^ 2 ≤
      (phaseCelmass2N2xi D E hradius hβ N F C P) ^ 2 :=
    (sq_le_sq₀ (boundedCelmass2N2xi_nonneg _ _ _)
      (phaseCelmass2N2xi_nonneg D E hradius hβ N F C P)).mpr hN
  calc
    4 * (r * s * boundedCelmass2N2xi D (phaseMeanField F) P) ^ 2 =
        4 * ((r * s) ^ 2 * (boundedCelmass2N2xi D (phaseMeanField F) P) ^ 2) := by ring
    _ ≤ 4 * ((r * s) ^ 2 * (phaseCelmass2N2xi D E hradius hβ N F C P) ^ 2) := by
      gcongr
    _ = 4 * (r * s * phaseCelmass2N2xi D E hradius hβ N F C P) ^ 2 := by ring
    _ ≤ C2 * T := hphase

/-- Transport a phase `N4` budget to the scalar mean, again with no extra
fourfold loss. -/
theorem phaseMean_hN4_of_phase_hN4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    {ν r s B4 T : ℝ} (hν : 0 < ν)
    (hphase : (256 / ν) *
      (r * s * phaseCelmass2N4 D E hradius hβ N F C) ^ 2 ≤ B4 * T) :
    (256 / ν) * (r * s * boundedCelmass2N4 D (phaseMeanField F)) ^ 2 ≤ B4 * T := by
  have hN := boundedPhaseMeanCelmass2N4_le_phase D E hradius hβ N F C
  have hsquare : (boundedCelmass2N4 D (phaseMeanField F)) ^ 2 ≤
      (phaseCelmass2N4 D E hradius hβ N F C) ^ 2 :=
    (sq_le_sq₀ (boundedCelmass2N4_nonneg _ _)
      (phaseCelmass2N4_nonneg D E hradius hβ N F C)).mpr hN
  calc
    (256 / ν) * (r * s * boundedCelmass2N4 D (phaseMeanField F)) ^ 2 =
        (256 / ν) * ((r * s) ^ 2 * (boundedCelmass2N4 D (phaseMeanField F)) ^ 2) := by ring
    _ ≤ (256 / ν) * ((r * s) ^ 2 *
        (phaseCelmass2N4 D E hradius hβ N F C) ^ 2) := by
      have hc : 0 ≤ 256 / ν := div_nonneg (by norm_num) hν.le
      gcongr
    _ = (256 / ν) * (r * s * phaseCelmass2N4 D E hradius hβ N F C) ^ 2 := by ring
    _ ≤ B4 * T := hphase

/-- Common-cutoff scalar-mean `N2/N4` budgets.  These are alternatives to the
uninstantiated legacy `640F/(36864/ν)K²` promotion bounds, not proofs about the
original unphased coefficient. -/
theorem phaseMean_hN2_hN4_of_leastNativeCommonDyadicCutoff
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    {ν r s d : ℝ} (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F (leastNativeCommonDyadicCutoff hβ r s))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    (4 * (r * s * boundedCelmass2N2xi D (phaseMeanField F)
      (FiniteCell.pair p (s • p))) ^ 2 ≤
      (160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹)) ∧
    ((256 / ν) * (r * s * boundedCelmass2N4 D (phaseMeanField F)) ^ 2 ≤
      phaseNativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹)) := by
  obtain ⟨h2, h4⟩ := phaseCelmass2_hN2_hN4_of_leastNativeCommonDyadicCutoff
    D E hradius hβ F C p hp hν hr hs hd
  exact ⟨phaseMean_hN2_of_phase_hN2 D E hradius (by linarith : 10 < E.beta)
      _ F C (FiniteCell.pair p (s • p)) h2,
    phaseMean_hN4_of_phase_hN4 D E hradius hβ _ F C hν h4⟩

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge
