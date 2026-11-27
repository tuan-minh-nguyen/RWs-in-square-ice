/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeCelmass2N2xiBridge
import SquareIce.Components.NativeNormalizedOmittedL4Tail

/-!
# Exact native `L⁴` bridge for the three-face `celmass2N4` amplitude

The normalized changing dyadic bands generate the original height along every
finite face path.  Absolute convergence in the native real `L⁴` space identifies
the shifted complexified remainder with each of the three literal omitted
faces, once the existing cumulative-cutoff dictionary identifies the finite-
range cutoff gradients with those path sums.  The three equalities are exact,
including complexification and the `N+1` indexing.

This module does not construct a changing-cell dictionary, prove `hN4`, or
substitute an `L²` estimate for the required fourth-moment norm.  The crossing-
arm and actual-radius interfaces and the strict exponent `18 < beta` remain
explicit.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNormalizedQhtail
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi

noncomputable section

local instance nativeCelmass2N4FactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The native real `L⁴` remainder after the cumulative cutoff `N`: its first
summand is dyadic band `N+1`, exactly complementing `Finset.range (N+1)`. -/
noncomputable def nativeRealTail4 (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (x : Lattice) : Lp ℝ 4 D.π :=
  ∑' j, dyadicIncrementLp4 D hfinite (N + 1 + j) x

/-- Isometric complexification on the real and complex stationary `L⁴`
spaces, realized by postcomposition on representatives. -/
noncomputable def complexifyLp4 {D : StationaryModel} (v : Lp ℝ 4 D.π) : Lp ℂ 4 D.π :=
  Complex.ofRealCLM.compLp v

lemma coeFn_complexifyLp4 {D : StationaryModel} (v : Lp ℝ 4 D.π) :
    complexifyLp4 v =ᵐ[D.π] fun ω => (v ω : ℂ) := by
  exact Complex.ofRealCLM.coeFn_compLp' v

/-- Complexification preserves the norm, not merely the norm up to a constant. -/
theorem norm_complexifyLp4 {D : StationaryModel} (v : Lp ℝ 4 D.π) :
    ‖complexifyLp4 v‖ = ‖v‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_enorm_ae
  filter_upwards [coeFn_complexifyLp4 v] with ω hω
  rw [hω]
  exact enorm_eq_iff_norm_eq.mpr (Complex.norm_real _)

/-- The full absolute native `L⁴` series is the original height increment on
one common almost-everywhere event. The proof uses finite-path generation and
absolute Banach-space convergence, with no cross-band orthogonality. -/
theorem coeFn_nativeFullSum_eq_height_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (x : Lattice) (p : ComponentFacePath 0 x) :
    ((∑' j, dyadicIncrementLp4 D (actualOddFiniteField D E hradius) j x) :
      Lp ℝ 4 D.π) =ᵐ[D.π]
      fun ω => ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → Lp ℝ 4 D.π := fun j => dyadicIncrementLp4 D hfinite j x
  have hs : Summable f :=
    summable_dyadicIncrementLp4_of_crossingArmTails D E hradius hβ x
  have hnorm : Summable (fun j => ‖f j‖) :=
    summable_norm_dyadicIncrementLp4_of_crossingArmTails D E hradius hβ x
  have he : (∑' j, ‖f j‖ₑ) ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr hnorm
  have hcoe : ∀ j, f j =ᵐ[D.π] dyadicIncrement D hfinite j x := by
    intro j
    exact coeFn_dyadicIncrementLp4 D hfinite j x
  have hraw : ∀ K : ℕ, ∀ᵐ ω ∂D.π, (∑ j ∈ Finset.range (K + 1), f j ω) =
      cumulativeNormalizedPathSum K ω p := by
    intro K
    filter_upwards [ae_all_iff.mpr hcoe, ae_all_iff.mpr hfinite] with ω hcω hfinω
    calc
      (∑ j ∈ Finset.range (K + 1), f j ω) =
          ∑ j ∈ Finset.range (K + 1), normalizedIncrementBetween
            (AEActualBandData.dyadicBand D hfinite j) x 0 ω := by
        apply Finset.sum_congr rfl
        intro j _hj
        simpa only [f, normalizedIncrementBetween, dyadicIncrement,
          normalizedIncrement] using hcω j
      _ = cumulativeNormalizedPathSum K ω p :=
        (cumulativeNormalizedPathSum_eq_sum_dyadicIncrementBetween
          D hfinite K p hfinω).symm
  filter_upwards [Lp.hasSum_coeFn_tsum he, ae_all_iff.mpr hraw,
    ae_tendsto_cumulativeNormalizedPathSum_height D hfinite]
    with ω hpoint hrawω hheight
  have hpartial : Tendsto (fun K => ∑ j ∈ Finset.range (K + 1), f j ω) atTop
      (𝓝 ((∑' j, f j) ω)) := by
    exact hpoint.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hcumulative : Tendsto (fun K => cumulativeNormalizedPathSum K ω p) atTop
      (𝓝 ((∑' j, f j) ω)) := by
    apply hpartial.congr'
    filter_upwards [] with K
    exact hrawω K
  simpa only [f, hfinite] using tendsto_nhds_unique hcumulative (hheight p)

/-- Exact real representative of the shifted native remainder. The retained
finite cutoff is deliberately explicit and is not asserted to have finite
range as a whole function. -/
theorem coeFn_nativeRealTail4_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (x : Lattice) (N : ℕ) (p : ComponentFacePath 0 x) :
    nativeRealTail4 D (actualOddFiniteField D E hradius) N x =ᵐ[D.π]
      fun ω => ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) -
        cumulativeNormalizedPathSum N ω p := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → Lp ℝ 4 D.π := fun j => dyadicIncrementLp4 D hfinite j x
  have hs : Summable f :=
    summable_dyadicIncrementLp4_of_crossingArmTails D E hradius hβ x
  have htail : nativeRealTail4 D hfinite N x =
      (∑' j, f j) - ∑ j ∈ Finset.range (N + 1), f j := by
    rw [eq_sub_iff_add_eq]
    calc
      nativeRealTail4 D hfinite N x + ∑ j ∈ Finset.range (N + 1), f j =
          (∑ j ∈ Finset.range (N + 1), f j) + nativeRealTail4 D hfinite N x :=
        add_comm _ _
      _ = (∑ j ∈ Finset.range (N + 1), f j) + ∑' j, f (j + (N + 1)) := by
        congr 1
        unfold nativeRealTail4
        apply tsum_congr
        intro j
        congr 1
        omega
      _ = ∑' j, f j := hs.sum_add_tsum_nat_add (N + 1)
  rw [htail]
  have hcoe : ∀ j, f j =ᵐ[D.π] dyadicIncrement D hfinite j x := by
    intro j
    exact coeFn_dyadicIncrementLp4 D hfinite j x
  have hraw : (fun ω => (∑ j ∈ Finset.range (N + 1), f j) ω) =ᵐ[D.π]
      fun ω => cumulativeNormalizedPathSum N ω p := by
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (N + 1)) f,
      ae_all_iff.mpr hcoe, ae_all_iff.mpr hfinite] with ω hsum hcω hfinω
    rw [hsum]
    calc
      (∑ j ∈ Finset.range (N + 1), f j ω) =
          ∑ j ∈ Finset.range (N + 1), normalizedIncrementBetween
            (AEActualBandData.dyadicBand D hfinite j) x 0 ω := by
        apply Finset.sum_congr rfl
        intro j _hj
        simpa only [f, normalizedIncrementBetween, dyadicIncrement,
          normalizedIncrement] using hcω j
      _ = cumulativeNormalizedPathSum N ω p :=
        (cumulativeNormalizedPathSum_eq_sum_dyadicIncrementBetween
          D hfinite N p hfinω).symm
  filter_upwards [Lp.coeFn_sub (∑' j, f j) (∑ j ∈ Finset.range (N + 1), f j),
    coeFn_nativeFullSum_eq_height_of_crossingArmTails D E hradius hβ x p, hraw]
    with ω hsub hfull hpart
  rw [hsub]
  simp only [Pi.sub_apply]
  have hfull' : (∑' j, f j) ω =
      ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) := by
    simpa only [f, hfinite] using hfull
  rw [hfull', hpart]

/-- Complex strong-stream representative of the same native remainder. -/
noncomputable def nativeComplexTail4 (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (x : Lattice) : Lp ℂ 4 D.π :=
  complexifyLp4 (nativeRealTail4 D hfinite N x)

theorem coeFn_nativeComplexTail4_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (x : Lattice) (N : ℕ) (p : ComponentFacePath 0 x) :
    nativeComplexTail4 D (actualOddFiniteField D E hradius) N x =ᵐ[D.π]
      fun ω => (((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) -
        cumulativeNormalizedPathSum N ω p : ℝ) := by
  filter_upwards [coeFn_complexifyLp4 (nativeRealTail4 D
      (actualOddFiniteField D E hradius) N x),
    coeFn_nativeRealTail4_of_crossingArmTails D E hradius hβ x N p]
    with ω hcomplex hreal
  change (complexifyLp4 (nativeRealTail4 D (actualOddFiniteField D E hradius) N x)) ω = _
  rw [hcomplex, hreal]


/-- The shifted native `L⁴` estimate after complexification. -/

theorem norm_nativeComplexTail4_le_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (x : Lattice) (N : ℕ) :
    ‖nativeComplexTail4 D (actualOddFiniteField D E hradius) N x‖ ≤
      (dyadicIncrementFourthFactor E.beta *
        (dyadicIncrementFourthRate E.beta) ^ (N + 1)) /
        (1 - dyadicIncrementFourthRate E.beta) := by
  rw [nativeComplexTail4, norm_complexifyLp4]
  exact norm_tsum_dyadicIncrementLp4_tail_le_of_crossingArmTails
    D E hradius hβ x (N + 1)

/-- The explicit native fourth-moment amplitude after cumulative cutoff `N`.
The tail starts at band `N+1`, and no square root or `L²` rate is used. -/
noncomputable def nativeShiftedTailBound4 (β : ℝ) (N : ℕ) : ℝ :=
  (dyadicIncrementFourthFactor β * (dyadicIncrementFourthRate β) ^ (N + 1)) /
    (1 - dyadicIncrementFourthRate β)

lemma nativeShiftedTailBound4_nonneg {β : ℝ} (hβ : 18 < β) (N : ℕ) :
    0 ≤ nativeShiftedTailBound4 β N := by
  have hq : dyadicIncrementFourthRate β < 1 :=
    dyadicIncrementFourthRate_lt_one hβ
  unfold nativeShiftedTailBound4
  exact div_nonneg
    (mul_nonneg (dyadicIncrementFourthFactor_nonneg _)
      (pow_nonneg (dyadicIncrementFourthRate_nonneg _) _))
    (sub_nonneg.mpr hq.le)

/-- The negative-`Y` omitted face is literally the complexified native `L⁴`
shifted sum, under its matching cumulative path-gradient identity. -/
theorem omittedNegYFace_toLp4_eq_nativeComplexTail4_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N) :
    (omittedNegYFace D (StationaryModel.cutoffFace D G)).toLp 4 =
      nativeComplexTail4 D (actualOddFiniteField D E hradius) N (-step 1) := by
  apply Lp.ext
  filter_upwards [(omittedNegYFace D (StationaryModel.cutoffFace D G)).coeFn_toLp 4,
    coeFn_nativeComplexTail4_of_crossingArmTails D E hradius hβ
      (-step 1) N C.negYPath, C.negY_gradient]
    with ω hface htail hgradient
  rw [hface, htail, omittedNegYFace_cutoffFace_complex]
  have hg := congrArg (fun r : ℝ => (r : ℂ)) hgradient
  push_cast at hg ⊢
  rw [normalizedHeight_zero]
  push_cast
  rw [hg]
  ring

/-- The negative-`X` omitted face has the same exact native identification,
with its own path and gradient premise. -/
theorem omittedNegXFace_toLp4_eq_nativeComplexTail4_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N) :
    (omittedNegXFace D (StationaryModel.cutoffFace D G)).toLp 4 =
      nativeComplexTail4 D (actualOddFiniteField D E hradius) N (-step 0) := by
  apply Lp.ext
  filter_upwards [(omittedNegXFace D (StationaryModel.cutoffFace D G)).coeFn_toLp 4,
    coeFn_nativeComplexTail4_of_crossingArmTails D E hradius hβ
      (-step 0) N C.negXPath, C.negX_gradient]
    with ω hface htail hgradient
  rw [hface, htail, omittedNegXFace_cutoffFace_complex]
  have hg := congrArg (fun r : ℝ => (r : ℂ)) hgradient
  push_cast at hg ⊢
  rw [normalizedHeight_zero]
  push_cast
  rw [hg]
  ring

/-- The omitted square-diagonal face uses its actual diagonal path. -/
theorem omittedNegDiagonalFace_toLp4_eq_nativeComplexTail4_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N) :
    (omittedNegDiagonalFace D (StationaryModel.cutoffFace D G)).toLp 4 =
      nativeComplexTail4 D (actualOddFiniteField D E hradius)
        N (-(step 0 + step 1)) := by
  apply Lp.ext
  filter_upwards [(omittedNegDiagonalFace D
      (StationaryModel.cutoffFace D G)).coeFn_toLp 4,
    coeFn_nativeComplexTail4_of_crossingArmTails D E hradius hβ
      (-(step 0 + step 1)) N C.negDiagonalPath, C.negDiagonal_gradient]
    with ω hface htail hgradient
  rw [hface, htail, omittedNegDiagonalFace_cutoffFace_complex]
  have hg := congrArg (fun r : ℝ => (r : ℂ)) hgradient
  push_cast at hg ⊢
  rw [normalizedHeight_zero]
  push_cast
  rw [hg]
  ring

/-- Exact native three-face identity for the literal `celmass2N4`.  All three
norms on the right are complex `L⁴` norms of the actual shifted native tail. -/
theorem celmass2N4_eq_native_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N) :
    celmass2N4 D G =
      ‖nativeComplexTail4 D (actualOddFiniteField D E hradius) N (-step 1)‖ +
      ‖nativeComplexTail4 D (actualOddFiniteField D E hradius) N (-step 0)‖ +
      ‖nativeComplexTail4 D (actualOddFiniteField D E hradius)
        N (-(step 0 + step 1))‖ := by
  rw [celmass2N4, omittedStreamFaceNorm,
    omittedNegYFace_toLp4_eq_nativeComplexTail4_of_crossingArmTails
      D E hradius hβ N G C,
    omittedNegXFace_toLp4_eq_nativeComplexTail4_of_crossingArmTails
      D E hradius hβ N G C,
    omittedNegDiagonalFace_toLp4_eq_nativeComplexTail4_of_crossingArmTails
      D E hradius hβ N G C]

/-- The exact native `L⁴` three-face bound.  The factor three counts exactly
the three faces; the radius, candidate-box and crossing-arm terms remain in
`nativeShiftedTailBound4`. -/
theorem celmass2N4_le_three_nativeShiftedTailBound4_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N) :
    celmass2N4 D G ≤ 3 * nativeShiftedTailBound4 E.beta N := by
  rw [celmass2N4_eq_native_of_crossingArmTails D E hradius hβ N G C]
  let A := nativeShiftedTailBound4 E.beta N
  have hy := norm_nativeComplexTail4_le_of_crossingArmTails
    D E hradius hβ (-step 1) N
  have hx := norm_nativeComplexTail4_le_of_crossingArmTails
    D E hradius hβ (-step 0) N
  have hd := norm_nativeComplexTail4_le_of_crossingArmTails
    D E hradius hβ (-(step 0 + step 1)) N
  change ‖nativeComplexTail4 D (actualOddFiniteField D E hradius) N (-step 1)‖ ≤ A at hy
  change ‖nativeComplexTail4 D (actualOddFiniteField D E hradius) N (-step 0)‖ ≤ A at hx
  change ‖nativeComplexTail4 D (actualOddFiniteField D E hradius)
    N (-(step 0 + step 1))‖ ≤ A at hd
  calc
    _ ≤ A + A + A := add_le_add (add_le_add hy hx) hd
    _ = 3 * A := by ring

/-- Common-scale squared consumer for the literal `hN4` coefficient.  This is
a bound on the actual omitted-face statistic, not a logarithmic response or a
changing-field comparison theorem. -/
theorem commonScale_celmass2N4_sq_le_native_budget
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N)
    {ν r s : ℝ} (hν : 0 < ν) (hrs : 0 ≤ r * s) :
    (256 / ν) * (r * s * celmass2N4 D G) ^ 2 ≤
      (256 / ν) * (r * s * (3 * nativeShiftedTailBound4 E.beta N)) ^ 2 := by
  have hN := celmass2N4_le_three_nativeShiftedTailBound4_of_crossingArmTails
    D E hradius hβ N G C
  have hN0 : 0 ≤ celmass2N4 D G := by
    unfold celmass2N4
    exact omittedStreamFaceNorm_nonneg _ _
  have ht0 : 0 ≤ 3 * nativeShiftedTailBound4 E.beta N :=
    mul_nonneg (by norm_num) (nativeShiftedTailBound4_nonneg hβ N)
  have hsq := (sq_le_sq₀ (mul_nonneg hrs hN0) (mul_nonneg hrs ht0)).mpr
    (mul_le_mul_of_nonneg_left hN hrs)
  exact mul_le_mul_of_nonneg_left hsq (div_nonneg (by norm_num) hν.le)

/-- Exact bounded consumer for the remaining native scale estimate.  The
`hbudget` premise is not proved here and is not hidden inside a constant. -/
theorem celmass2_hN4_of_native_budget
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N)
    {ν r s B4 T : ℝ} (hν : 0 < ν) (hrs : 0 ≤ r * s)
    (hbudget : (256 / ν) *
      (r * s * (3 * nativeShiftedTailBound4 E.beta N)) ^ 2 ≤ B4 * T) :
    (256 / ν) * (r * s * celmass2N4 D G) ^ 2 ≤ B4 * T :=
  (commonScale_celmass2N4_sq_le_native_budget
    D E hradius hβ N G C hν hrs).trans hbudget

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4

#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.nativeRealTail4
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.complexifyLp4
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.coeFn_complexifyLp4
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.norm_complexifyLp4
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.coeFn_nativeFullSum_eq_height_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.coeFn_nativeRealTail4_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.nativeComplexTail4
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.coeFn_nativeComplexTail4_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.norm_nativeComplexTail4_le_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.nativeShiftedTailBound4
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.nativeShiftedTailBound4_nonneg
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.omittedNegYFace_toLp4_eq_nativeComplexTail4_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.omittedNegXFace_toLp4_eq_nativeComplexTail4_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.omittedNegDiagonalFace_toLp4_eq_nativeComplexTail4_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.celmass2N4_eq_native_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.celmass2N4_le_three_nativeShiftedTailBound4_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.commonScale_celmass2N4_sq_le_native_budget
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.celmass2_hN4_of_native_budget

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.nativeRealTail4
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.complexifyLp4
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.coeFn_complexifyLp4
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.norm_complexifyLp4
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.coeFn_nativeFullSum_eq_height_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.coeFn_nativeRealTail4_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.nativeComplexTail4
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.coeFn_nativeComplexTail4_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.norm_nativeComplexTail4_le_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.nativeShiftedTailBound4
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.nativeShiftedTailBound4_nonneg
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.omittedNegYFace_toLp4_eq_nativeComplexTail4_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.omittedNegXFace_toLp4_eq_nativeComplexTail4_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.omittedNegDiagonalFace_toLp4_eq_nativeComplexTail4_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.celmass2N4_eq_native_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.celmass2N4_le_three_nativeShiftedTailBound4_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.commonScale_celmass2N4_sq_le_native_budget
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.celmass2_hN4_of_native_budget
