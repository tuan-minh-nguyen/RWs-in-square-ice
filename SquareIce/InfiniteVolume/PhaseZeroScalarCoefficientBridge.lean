/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativePhaseN4DyadicBudget

/-!
# Phase-zero to legacy scalar omitted-coefficient bridge

The physical scalar response consumer requires a fully covariant finite-range
cutoff. The native cumulative phase field is not asserted to provide one.
This file retains the exact remaining interface: such a scalar field `G`,
together with its four face agreements with phase zero of an augmented field
`F`.

On the fair two-phase law, a scalar phase-zero representative has second or
fourth moment at most twice the corresponding augmented moment. We apply this
to the three literal omitted faces. The resulting coefficient and budget
comparisons are deliberately conservative (`a <= 2*b` follows from
`a^p <= 2*b^p` for `p = 2,4`). No scalar covariance promotion, response
convergence, or identification of either whole coefficient with the other is
claimed.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge

open SquareIce SquareIce.Environment CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

local instance phaseZeroBridgeFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

/-- Every phase has positive mass under the fair checkerboard law. Hence an
almost-everywhere statement on `Phase` is literally a pointwise statement. -/
theorem ae_phaseLaw_iff (p : Phase → Prop) :
    (∀ᵐ σ ∂phaseLaw, p σ) ↔ ∀ σ, p σ := by
  rw [ae_iff_of_countable]
  constructor
  · intro h σ
    apply h σ
    have hs : phaseLaw {σ} = (2 : ℝ≥0∞)⁻¹ := by
      rw [phaseLaw, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton σ)]
      simp
    rw [hs]
    simp
  · intro h σ _
    exact h σ

/-- Product-almost-everywhere properties restrict to phase zero. Positive
phase mass is essential; this is not a Fubini section at a null coordinate. -/
theorem ae_phaseZero_of_ae (D : StationaryModel) {p : Ω → Prop}
    (h : ∀ᵐ a ∂law D, p a) : ∀ᵐ ω ∂D.π, p (ω, 0) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
  exact (ae_phaseLaw_iff _).mp hω 0

/-- The same positive-mass section argument on phase one. -/
theorem ae_phaseOne_of_ae (D : StationaryModel) {p : Ω → Prop}
    (h : ∀ᵐ a ∂law D, p a) : ∀ᵐ ω ∂D.π, p (ω, 1) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
  exact (ae_phaseLaw_iff _).mp hω 1

/-- An exact `L²` norm formula on an arbitrary measure space. -/
theorem norm_Lp_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v : Lp ℂ 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards with x
  simp [pow_two]

/-- The uniform phase integral is exactly the average of its two sectors. -/
theorem integral_phaseLaw_eq_sector_average (f : Ω → ℝ) (ω : Environment) :
    (∫ σ, f (ω, σ) ∂phaseLaw) = (f (ω, 0) + f (ω, 1)) / 2 := by
  rw [phaseLaw, PMF.integral_eq_sum]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp [PMF.uniformOfFintype_apply, Finset.sum_insert, Finset.mem_singleton]
  ring

/-- The scalar phase-zero second moment is at most twice the augmented second
moment. The other sector is retained as a nonnegative summand. -/
theorem phaseZero_moment_two_le (D : StationaryModel)
    (v₀ : Lp ℂ 2 D.π) (v : Lp ℂ 2 (law D))
    (h₀ : ∀ᵐ ω ∂D.π, v (ω, 0) = v₀ ω) :
    ‖v₀‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
  let f : Ω → ℝ := fun a => ‖v a‖ ^ 2
  have hf : Integrable f (law D) :=
    (Lp.memLp v).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hf₀ : Integrable (fun ω => ‖v₀ ω‖ ^ 2) D.π :=
    (Lp.memLp v₀).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hpoint : (fun ω => ‖v₀ ω‖ ^ 2) ≤ᵐ[D.π]
      fun ω => 2 * ∫ σ, f (ω, σ) ∂phaseLaw := by
    filter_upwards [h₀] with ω hω
    rw [integral_phaseLaw_eq_sector_average]
    change ‖v₀ ω‖ ^ 2 ≤ 2 * ((‖v (ω, 0)‖ ^ 2 + ‖v (ω, 1)‖ ^ 2) / 2)
    rw [hω]
    have hnonneg : 0 ≤ ‖v (ω, 1)‖ ^ 2 := sq_nonneg _
    nlinarith
  calc
    ‖v₀‖ ^ 2 = ∫ ω, ‖v₀ ω‖ ^ 2 ∂D.π := norm_Lp_two v₀
    _ ≤ ∫ ω, 2 * ∫ σ, f (ω, σ) ∂phaseLaw ∂D.π :=
      integral_mono_ae hf₀ (hf.integral_prod_left.const_mul 2) hpoint
    _ = 2 * ∫ a, f a ∂law D := by
      rw [integral_const_mul, integral_prod f hf]
    _ = 2 * ‖v‖ ^ 2 := by rw [norm_Lp_two]

/-- The fourth-moment counterpart, again retaining both phase sectors. -/
theorem phaseZero_moment_four_le (D : StationaryModel)
    (v₀ : Lp ℂ 4 D.π) (v : Lp ℂ 4 (law D))
    (h₀ : ∀ᵐ ω ∂D.π, v (ω, 0) = v₀ ω) :
    ‖v₀‖ ^ 4 ≤ 2 * ‖v‖ ^ 4 := by
  let f : Ω → ℝ := fun a => ‖v a‖ ^ 4
  have hf : Integrable f (law D) :=
    (Lp.memLp v).integrable_norm_pow (by norm_num : 4 ≠ 0)
  have hf₀ : Integrable (fun ω => ‖v₀ ω‖ ^ 4) D.π :=
    (Lp.memLp v₀).integrable_norm_pow (by norm_num : 4 ≠ 0)
  have hpoint : (fun ω => ‖v₀ ω‖ ^ 4) ≤ᵐ[D.π]
      fun ω => 2 * ∫ σ, f (ω, σ) ∂phaseLaw := by
    filter_upwards [h₀] with ω hω
    rw [integral_phaseLaw_eq_sector_average]
    change ‖v₀ ω‖ ^ 4 ≤ 2 * ((‖v (ω, 0)‖ ^ 4 + ‖v (ω, 1)‖ ^ 4) / 2)
    rw [hω]
    have hnonneg : 0 ≤ ‖v (ω, 1)‖ ^ 4 := by positivity
    nlinarith
  calc
    ‖v₀‖ ^ 4 = ∫ ω, ‖v₀ ω‖ ^ 4 ∂D.π := norm_Lp_four v₀
    _ ≤ ∫ ω, 2 * ∫ σ, f (ω, σ) ∂phaseLaw ∂D.π :=
      integral_mono_ae hf₀ (hf.integral_prod_left.const_mul 2) hpoint
    _ = 2 * ∫ a, f a ∂law D := by
      rw [integral_const_mul, integral_prod f hf]
    _ = 2 * ‖v‖ ^ 4 := by rw [norm_Lp_four]

/-- A uniform, deliberately conservative consequence of the second- and
fourth-moment comparisons. -/
theorem le_two_mul_of_sq_le_two_mul_sq {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ 2 * b ^ 2) : a ≤ 2 * b := by
  apply (sq_le_sq₀ ha (by positivity : 0 ≤ 2 * b)).mp
  nlinarith [sq_nonneg b]

/-- The same conservative norm comparison from fourth moments. -/
theorem le_two_mul_of_pow_four_le_two_mul_pow_four {a b : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 4 ≤ 2 * b ^ 4) : a ≤ 2 * b := by
  apply le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity : 0 ≤ 2 * b)
  calc
    a ^ 4 ≤ 2 * b ^ 4 := h
    _ ≤ (2 * b) ^ 4 := by nlinarith [pow_nonneg hb 4]

/-- The precise scalar interface demanded by the legacy physical consumer.
The scalar field is finite-range and fully covariant; only its four values
needed by the omitted stream have to agree with the phase-zero augmented
field. No global identification of `F` and `G` is asserted. -/
structure PhaseZeroScalarFaceAgreement (D : StationaryModel)
    (G : FiniteRangeFaceField) (F : BoundedCovariantPhaseFaceField) where
  origin : ∀ᵐ ω ∂D.π, F.toFun 0 ω 0 = G.data.toFun ω 0
  negY : ∀ᵐ ω ∂D.π, F.toFun 0 ω (-step 1) = G.data.toFun ω (-step 1)
  negX : ∀ᵐ ω ∂D.π, F.toFun 0 ω (-step 0) = G.data.toFun ω (-step 0)
  negDiagonal : ∀ᵐ ω ∂D.π,
    F.toFun 0 ω (-(step 0 + step 1)) = G.data.toFun ω (-(step 0 + step 1))

/-- Raw phase-zero omitted increment under a two-face scalar agreement. -/
theorem phaseOmittedIncrement_zero_eq_height_sub_of_agreement
    (D : StationaryModel) (G : FiniteRangeFaceField)
    (F : BoundedCovariantPhaseFaceField) (x : Lattice)
    (h₀ : ∀ᵐ ω ∂D.π, F.toFun 0 ω 0 = G.data.toFun ω 0)
    (hx : ∀ᵐ ω ∂D.π, F.toFun 0 ω x = G.data.toFun ω x) :
    ∀ᵐ ω ∂D.π, phaseOmittedIncrement F x (ω, 0) =
      (normalizedHeight ω x : ℂ) -
        ((G.data.toFun ω x : ℂ) - G.data.toFun ω 0) := by
  filter_upwards [h₀, hx] with ω hω₀ hωx
  simp only [phaseOmittedIncrement, hω₀, hωx, normalizedHeight_zero]
  push_cast
  ring

/-- Phase-zero omitted south increment equals the literal legacy scalar face. -/
theorem phaseOmittedIncrement_zero_eq_omittedNegY
    (D : StationaryModel) (G : FiniteRangeFaceField)
    (F : BoundedCovariantPhaseFaceField)
    (A : PhaseZeroScalarFaceAgreement D G F) :
    ∀ᵐ ω ∂D.π, phaseOmittedIncrement F (-step 1) (ω, 0) =
      (omittedNegYFace D (StationaryModel.cutoffFace D G)).complex ω := by
  filter_upwards [phaseOmittedIncrement_zero_eq_height_sub_of_agreement
    D G F (-step 1) A.origin A.negY] with ω hω
  rw [hω, omittedNegYFace_cutoffFace_complex]

/-- Phase-zero omitted west increment equals the literal legacy scalar face. -/
theorem phaseOmittedIncrement_zero_eq_omittedNegX
    (D : StationaryModel) (G : FiniteRangeFaceField)
    (F : BoundedCovariantPhaseFaceField)
    (A : PhaseZeroScalarFaceAgreement D G F) :
    ∀ᵐ ω ∂D.π, phaseOmittedIncrement F (-step 0) (ω, 0) =
      (omittedNegXFace D (StationaryModel.cutoffFace D G)).complex ω := by
  filter_upwards [phaseOmittedIncrement_zero_eq_height_sub_of_agreement
    D G F (-step 0) A.origin A.negX] with ω hω
  rw [hω, omittedNegXFace_cutoffFace_complex]

/-- The third, two-edge diagonal face is retained by the same literal
phase-zero identity. -/
theorem phaseOmittedIncrement_zero_eq_omittedNegDiagonal
    (D : StationaryModel) (G : FiniteRangeFaceField)
    (F : BoundedCovariantPhaseFaceField)
    (A : PhaseZeroScalarFaceAgreement D G F) :
    ∀ᵐ ω ∂D.π, phaseOmittedIncrement F (-(step 0 + step 1)) (ω, 0) =
      (omittedNegDiagonalFace D (StationaryModel.cutoffFace D G)).complex ω := by
  filter_upwards [phaseOmittedIncrement_zero_eq_height_sub_of_agreement
    D G F (-(step 0 + step 1)) A.origin A.negDiagonal] with ω hω
  rw [hω, omittedNegDiagonalFace_cutoffFace_complex]

/-- Generic scalar-versus-phase `L²` comparison for one omitted increment. -/
theorem scalar_toLp_two_moment_le_phaseOmittedIncrementLp
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p)
    (χ : StreamBoundedFace D)
    (hχ : ∀ᵐ ω ∂D.π, phaseOmittedIncrement F x (ω, 0) = χ.complex ω) :
    ‖χ.toLp 2‖ ^ 2 ≤
      2 * ‖phaseOmittedIncrementLp D E hradius hβ N F p hgradient‖ ^ 2 := by
  apply phaseZero_moment_two_le D (χ.toLp 2)
  filter_upwards [ae_phaseZero_of_ae D
      (coeFn_phaseOmittedIncrementLp D E hradius hβ N F p hgradient),
    χ.coeFn_toLp 2, hχ] with ω hphase hscalar hraw
  rw [hphase, hscalar, hraw]

/-- Generic scalar-versus-phase `L⁴` comparison for one omitted increment. -/
theorem scalar_toLp_four_moment_le_phaseOmittedIncrementLp4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p)
    (χ : StreamBoundedFace D)
    (hχ : ∀ᵐ ω ∂D.π, phaseOmittedIncrement F x (ω, 0) = χ.complex ω) :
    ‖χ.toLp 4‖ ^ 4 ≤
      2 * ‖phaseOmittedIncrementLp4 D E hradius hβ N F p hgradient‖ ^ 4 := by
  apply phaseZero_moment_four_le D (χ.toLp 4)
  filter_upwards [ae_phaseZero_of_ae D
      (coeFn_phaseOmittedIncrementLp4 D E hradius hβ N F p hgradient),
    χ.coeFn_toLp 4, hχ] with ω hphase hscalar hraw
  rw [hphase, hscalar, hraw]

/-- The three scalar `L²` face norms are at most twice their phase-zero
augmented counterparts. -/
theorem legacy_scalar_threeFace_two_le_phase
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    (A : PhaseZeroScalarFaceAgreement D G F) :
    ‖(omittedNegYFace D (StationaryModel.cutoffFace D G)).toLp 2‖ ≤
        2 * ‖phaseOmittedNegYLp D E hradius hβ N F C‖ ∧
    ‖(omittedNegXFace D (StationaryModel.cutoffFace D G)).toLp 2‖ ≤
        2 * ‖phaseOmittedNegXLp D E hradius hβ N F C‖ ∧
    ‖(omittedNegDiagonalFace D (StationaryModel.cutoffFace D G)).toLp 2‖ ≤
        2 * ‖phaseOmittedNegDiagonalLp D E hradius hβ N F C‖ := by
  have hy := scalar_toLp_two_moment_le_phaseOmittedIncrementLp
    D E hradius hβ N F C.negYPath C.negY_gradient
    (omittedNegYFace D (StationaryModel.cutoffFace D G))
    (phaseOmittedIncrement_zero_eq_omittedNegY D G F A)
  have hx := scalar_toLp_two_moment_le_phaseOmittedIncrementLp
    D E hradius hβ N F C.negXPath C.negX_gradient
    (omittedNegXFace D (StationaryModel.cutoffFace D G))
    (phaseOmittedIncrement_zero_eq_omittedNegX D G F A)
  have hd := scalar_toLp_two_moment_le_phaseOmittedIncrementLp
    D E hradius hβ N F C.negDiagonalPath C.negDiagonal_gradient
    (omittedNegDiagonalFace D (StationaryModel.cutoffFace D G))
    (phaseOmittedIncrement_zero_eq_omittedNegDiagonal D G F A)
  exact ⟨le_two_mul_of_sq_le_two_mul_sq (norm_nonneg _) (norm_nonneg _) hy,
    le_two_mul_of_sq_le_two_mul_sq (norm_nonneg _) (norm_nonneg _) hx,
    le_two_mul_of_sq_le_two_mul_sq (norm_nonneg _) (norm_nonneg _) hd⟩

/-- The three scalar `L⁴` face norms satisfy the same conservative comparison. -/
theorem legacy_scalar_threeFace_four_le_phase
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    (A : PhaseZeroScalarFaceAgreement D G F) :
    ‖(omittedNegYFace D (StationaryModel.cutoffFace D G)).toLp 4‖ ≤
        2 * ‖phaseOmittedNegYLp4 D E hradius hβ N F C‖ ∧
    ‖(omittedNegXFace D (StationaryModel.cutoffFace D G)).toLp 4‖ ≤
        2 * ‖phaseOmittedNegXLp4 D E hradius hβ N F C‖ ∧
    ‖(omittedNegDiagonalFace D (StationaryModel.cutoffFace D G)).toLp 4‖ ≤
        2 * ‖phaseOmittedNegDiagonalLp4 D E hradius hβ N F C‖ := by
  have hy := scalar_toLp_four_moment_le_phaseOmittedIncrementLp4
    D E hradius hβ N F C.negYPath C.negY_gradient
    (omittedNegYFace D (StationaryModel.cutoffFace D G))
    (phaseOmittedIncrement_zero_eq_omittedNegY D G F A)
  have hx := scalar_toLp_four_moment_le_phaseOmittedIncrementLp4
    D E hradius hβ N F C.negXPath C.negX_gradient
    (omittedNegXFace D (StationaryModel.cutoffFace D G))
    (phaseOmittedIncrement_zero_eq_omittedNegX D G F A)
  have hd := scalar_toLp_four_moment_le_phaseOmittedIncrementLp4
    D E hradius hβ N F C.negDiagonalPath C.negDiagonal_gradient
    (omittedNegDiagonalFace D (StationaryModel.cutoffFace D G))
    (phaseOmittedIncrement_zero_eq_omittedNegDiagonal D G F A)
  exact ⟨le_two_mul_of_pow_four_le_two_mul_pow_four (norm_nonneg _) (norm_nonneg _) hy,
    le_two_mul_of_pow_four_le_two_mul_pow_four (norm_nonneg _) (norm_nonneg _) hx,
    le_two_mul_of_pow_four_le_two_mul_pow_four (norm_nonneg _) (norm_nonneg _) hd⟩

/-- Literal weighted legacy `N2` coefficient comparison. The two axis weights
and the separate diagonal weight are unchanged. -/
theorem celmass2N2xi_le_two_mul_phaseCelmass2N2xi
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    (A : PhaseZeroScalarFaceAgreement D G F) (P : Datum2) :
    celmass2N2xi D G P ≤
      2 * phaseCelmass2N2xi D E hradius hβ N F C P := by
  obtain ⟨hy, hx, hd⟩ := legacy_scalar_threeFace_two_le_phase
    D E hradius hβ N G F C A
  unfold celmass2N2xi phaseCelmass2N2xi
  dsimp only
  calc
    _ ≤ |(WithLp.fst P).ofLp 0 + (WithLp.fst P).ofLp 1| *
          (2 * ‖phaseOmittedNegYLp D E hradius hβ N F C‖ +
            2 * ‖phaseOmittedNegXLp D E hradius hβ N F C‖) +
        |(WithLp.fst P).ofLp 0 - (WithLp.fst P).ofLp 1| *
          (2 * ‖phaseOmittedNegDiagonalLp D E hradius hβ N F C‖) := by gcongr
    _ = _ := by ring

/-- Literal legacy three-face `N4` coefficient comparison. -/
theorem celmass2N4_le_two_mul_phaseCelmass2N4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    (A : PhaseZeroScalarFaceAgreement D G F) :
    celmass2N4 D G ≤ 2 * phaseCelmass2N4 D E hradius hβ N F C := by
  obtain ⟨hy, hx, hd⟩ := legacy_scalar_threeFace_four_le_phase
    D E hradius hβ N G F C A
  unfold celmass2N4 omittedStreamFaceNorm phaseCelmass2N4
  calc
    _ ≤ 2 * ‖phaseOmittedNegYLp4 D E hradius hβ N F C‖ +
        2 * ‖phaseOmittedNegXLp4 D E hradius hβ N F C‖ +
        2 * ‖phaseOmittedNegDiagonalLp4 D E hradius hβ N F C‖ := by linarith
    _ = _ := by ring

/-- Transport any scalar-scale phase `N2` budget to the literal legacy
coefficient, with an explicit factor-four loss. -/
theorem legacy_hN2_of_phase_hN2
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    (A : PhaseZeroScalarFaceAgreement D G F) (P : Datum2)
    {r s C2 T : ℝ}
    (hphase : 4 * (r * s * phaseCelmass2N2xi D E hradius hβ N F C P) ^ 2 ≤ C2 * T) :
    4 * (r * s * celmass2N2xi D G P) ^ 2 ≤ 4 * (C2 * T) := by
  have hN := celmass2N2xi_le_two_mul_phaseCelmass2N2xi
    D E hradius hβ N G F C A P
  have hN0 : 0 ≤ celmass2N2xi D G P := by unfold celmass2N2xi; dsimp; positivity
  have hP0 : 0 ≤ 2 * phaseCelmass2N2xi D E hradius hβ N F C P :=
    mul_nonneg (by norm_num) (phaseCelmass2N2xi_nonneg D E hradius hβ N F C P)
  have hsquare : (celmass2N2xi D G P) ^ 2 ≤
      (2 * phaseCelmass2N2xi D E hradius hβ N F C P) ^ 2 :=
    (sq_le_sq₀ hN0 hP0).mpr hN
  have hmul := mul_le_mul_of_nonneg_left hsquare (sq_nonneg (r * s))
  calc
    4 * (r * s * celmass2N2xi D G P) ^ 2 =
        4 * ((r * s) ^ 2 * (celmass2N2xi D G P) ^ 2) := by ring
    _ ≤ 4 * ((r * s) ^ 2 *
        (2 * phaseCelmass2N2xi D E hradius hβ N F C P) ^ 2) := by gcongr
    _ = 4 * (4 * (r * s * phaseCelmass2N2xi D E hradius hβ N F C P) ^ 2) := by ring
    _ ≤ 4 * (C2 * T) := mul_le_mul_of_nonneg_left hphase (by norm_num)

/-- Transport any scalar-scale phase `N4` budget to the literal legacy
`omittedStreamFaceNorm`, again with only the displayed factor-four loss. -/
theorem legacy_hN4_of_phase_hN4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    (A : PhaseZeroScalarFaceAgreement D G F)
    {ν r s B4 T : ℝ} (hν : 0 < ν)
    (hphase : (256 / ν) *
      (r * s * phaseCelmass2N4 D E hradius hβ N F C) ^ 2 ≤ B4 * T) :
    (256 / ν) * (r * s * celmass2N4 D G) ^ 2 ≤ 4 * (B4 * T) := by
  have hN := celmass2N4_le_two_mul_phaseCelmass2N4 D E hradius hβ N G F C A
  have hN0 : 0 ≤ celmass2N4 D G := by
    unfold celmass2N4
    exact omittedStreamFaceNorm_nonneg _ _
  have hP0 : 0 ≤ 2 * phaseCelmass2N4 D E hradius hβ N F C :=
    mul_nonneg (by norm_num) (phaseCelmass2N4_nonneg D E hradius hβ N F C)
  have hsquare : (celmass2N4 D G) ^ 2 ≤
      (2 * phaseCelmass2N4 D E hradius hβ N F C) ^ 2 :=
    (sq_le_sq₀ hN0 hP0).mpr hN
  have hmul := mul_le_mul_of_nonneg_left hsquare (sq_nonneg (r * s))
  have hc : 0 ≤ 256 / ν := div_nonneg (by norm_num) hν.le
  calc
    (256 / ν) * (r * s * celmass2N4 D G) ^ 2 =
        (256 / ν) * ((r * s) ^ 2 * (celmass2N4 D G) ^ 2) := by ring
    _ ≤ (256 / ν) * ((r * s) ^ 2 *
        (2 * phaseCelmass2N4 D E hradius hβ N F C) ^ 2) := by gcongr
    _ = 4 * ((256 / ν) *
        (r * s * phaseCelmass2N4 D E hradius hβ N F C) ^ 2) := by ring
    _ ≤ 4 * (B4 * T) := mul_le_mul_of_nonneg_left hphase (by norm_num)

/-- Common-cutoff legacy `N2` and `N4` budgets from the actual phase budget.
The constants are `4 * 160 * F` and `4 * phaseNativeFourthBudgetConstant`;
no physical-response conclusion is drawn. -/
theorem legacy_hN2_hN4_of_leastNativeCommonDyadicCutoff
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    {ν r s d : ℝ} (G : FiniteRangeFaceField) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F (leastNativeCommonDyadicCutoff hβ r s))
    (A : PhaseZeroScalarFaceAgreement D G F)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    (4 * (r * s * celmass2N2xi D G (FiniteCell.pair p (s • p))) ^ 2 ≤
      (4 * (160 * dyadicIncrementSecondFactor E.beta)) * (s * d + s⁻¹)) ∧
    ((256 / ν) * (r * s * celmass2N4 D G) ^ 2 ≤
      (4 * phaseNativeFourthBudgetConstant ν E.beta) * (s * d + s⁻¹)) := by
  obtain ⟨h2, h4⟩ := phaseCelmass2_hN2_hN4_of_leastNativeCommonDyadicCutoff
    D E hradius hβ F C p hp hν hr hs hd
  constructor
  · have h := legacy_hN2_of_phase_hN2 D E hradius
      (by linarith : 10 < E.beta) _ G F C A (FiniteCell.pair p (s • p)) h2
    calc
      _ ≤ 4 * ((160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹)) := h
      _ = (4 * (160 * dyadicIncrementSecondFactor E.beta)) * (s * d + s⁻¹) := by ring
  · have h := legacy_hN4_of_phase_hN4 D E hradius hβ _ G F C A hν h4
    calc
      _ ≤ 4 * (phaseNativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹)) := h
      _ = (4 * phaseNativeFourthBudgetConstant ν E.beta) * (s * d + s⁻¹) := by ring

end

end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge

#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.PhaseZeroScalarFaceAgreement
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.phaseZero_moment_two_le
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.phaseZero_moment_four_le
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.celmass2N2xi_le_two_mul_phaseCelmass2N2xi
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.celmass2N4_le_two_mul_phaseCelmass2N4
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.legacy_hN2_hN4_of_leastNativeCommonDyadicCutoff
