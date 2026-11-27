/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.ActualBandOmittedBridge
import SquareIce.Components.NativeNormalizedOmittedL2Tail
import SquareIce.Analysis.CumulativeNormalizedQhtail
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Native normalized omitted tails and the `celmass2` three-face coefficients

The one-copy normalized dyadic bands generate the original height along every
finite face path. We use that exact geometric identity, together with absolute
convergence of the native real `L²` increments, to identify a shifted Hilbert
sum with the height minus its cumulative cutoff. Complexification then gives
the scalar type used by the strong stationary-stream coefficients.

No conditional-sign orthogonality, stationary surrogate, or finite-range
assertion for the native cutoff is used. The results below do not by themselves
identify a `FiniteRangeFaceField` with the cumulative native cutoff.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNormalizedQhtail

noncomputable section

/-- The native real `L²` remainder after the cumulative cutoff `N`: its first
summand is dyadic band `N+1`, exactly complementing `Finset.range (N+1)`. -/
noncomputable def nativeRealTail (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (x : Lattice) : Lp ℝ 2 D.π :=
  ∑' j, dyadicIncrementLp D hfinite (N + 1 + j) x

/-- Isometric complexification on the real and complex stationary `L²`
spaces, realized by postcomposition on representatives. -/
noncomputable def complexifyLp {D : StationaryModel} (v : Lp ℝ 2 D.π) : Lp ℂ 2 D.π :=
  Complex.ofRealCLM.compLp v

lemma coeFn_complexifyLp {D : StationaryModel} (v : Lp ℝ 2 D.π) :
    complexifyLp v =ᵐ[D.π] fun ω => (v ω : ℂ) := by
  exact Complex.ofRealCLM.coeFn_compLp' v

/-- Complexification preserves the norm, not merely the norm up to a constant. -/
theorem norm_complexifyLp {D : StationaryModel} (v : Lp ℝ 2 D.π) :
    ‖complexifyLp v‖ = ‖v‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_enorm_ae
  filter_upwards [coeFn_complexifyLp v] with ω hω
  rw [hω]
  exact enorm_eq_iff_norm_eq.mpr (Complex.norm_real _)

/-- The full absolute native `L²` series is the original height increment on
one common almost-everywhere event. The proof uses finite-path generation and
absolute Hilbert convergence, with no cross-band orthogonality. -/
theorem coeFn_nativeFullSum_eq_height_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (x : Lattice) (p : ComponentFacePath 0 x) :
    ((∑' j, dyadicIncrementLp D (actualOddFiniteField D E hradius) j x) :
      Lp ℝ 2 D.π) =ᵐ[D.π]
      fun ω => ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → Lp ℝ 2 D.π := fun j => dyadicIncrementLp D hfinite j x
  have hs : Summable f :=
    summable_dyadicIncrementLp_of_crossingArmTails D E hradius hβ x
  have hnorm : Summable (fun j => ‖f j‖) :=
    summable_norm_dyadicIncrementLp_of_crossingArmTails D E hradius hβ x
  have he : (∑' j, ‖f j‖ₑ) ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr hnorm
  have hcoe : ∀ j, f j =ᵐ[D.π] dyadicIncrement D hfinite j x := by
    intro j
    exact coeFn_dyadicIncrementLp D hfinite j x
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
theorem coeFn_nativeRealTail_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (x : Lattice) (N : ℕ) (p : ComponentFacePath 0 x) :
    nativeRealTail D (actualOddFiniteField D E hradius) N x =ᵐ[D.π]
      fun ω => ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) -
        cumulativeNormalizedPathSum N ω p := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → Lp ℝ 2 D.π := fun j => dyadicIncrementLp D hfinite j x
  have hs : Summable f :=
    summable_dyadicIncrementLp_of_crossingArmTails D E hradius hβ x
  have htail : nativeRealTail D hfinite N x =
      (∑' j, f j) - ∑ j ∈ Finset.range (N + 1), f j := by
    rw [eq_sub_iff_add_eq]
    calc
      nativeRealTail D hfinite N x + ∑ j ∈ Finset.range (N + 1), f j =
          (∑ j ∈ Finset.range (N + 1), f j) + nativeRealTail D hfinite N x :=
        add_comm _ _
      _ = (∑ j ∈ Finset.range (N + 1), f j) + ∑' j, f (j + (N + 1)) := by
        congr 1
        unfold nativeRealTail
        apply tsum_congr
        intro j
        congr 1
        omega
      _ = ∑' j, f j := hs.sum_add_tsum_nat_add (N + 1)
  rw [htail]
  have hcoe : ∀ j, f j =ᵐ[D.π] dyadicIncrement D hfinite j x := by
    intro j
    exact coeFn_dyadicIncrementLp D hfinite j x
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
noncomputable def nativeComplexTail (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (x : Lattice) : Lp ℂ 2 D.π :=
  complexifyLp (nativeRealTail D hfinite N x)

theorem coeFn_nativeComplexTail_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (x : Lattice) (N : ℕ) (p : ComponentFacePath 0 x) :
    nativeComplexTail D (actualOddFiniteField D E hradius) N x =ᵐ[D.π]
      fun ω => (((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) -
        cumulativeNormalizedPathSum N ω p : ℝ) := by
  filter_upwards [coeFn_complexifyLp (nativeRealTail D
      (actualOddFiniteField D E hradius) N x),
    coeFn_nativeRealTail_of_crossingArmTails D E hradius hβ x N p]
    with ω hcomplex hreal
  change (complexifyLp (nativeRealTail D (actualOddFiniteField D E hradius) N x)) ω = _
  rw [hcomplex, hreal]

/-- The shifted geometric estimate transported unchanged through
complexification. -/
theorem norm_nativeComplexTail_le_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (x : Lattice) (N : ℕ) :
    ‖nativeComplexTail D (actualOddFiniteField D E hradius) N x‖ ≤
      (Real.sqrt (dyadicIncrementSecondFactor E.beta) *
        (Real.sqrt (dyadicIncrementSecondRate E.beta)) ^ (N + 1)) /
        (1 - Real.sqrt (dyadicIncrementSecondRate E.beta)) := by
  rw [nativeComplexTail, norm_complexifyLp]
  exact norm_tsum_dyadicIncrementLp_tail_le_of_crossingArmTails
    D E hradius hβ x (N + 1)

/-- The explicit geometric amplitude exported by the native crossing-arm
estimate after cutoff `N`. -/
noncomputable def nativeShiftedTailBound (β : ℝ) (N : ℕ) : ℝ :=
  (Real.sqrt (dyadicIncrementSecondFactor β) *
    (Real.sqrt (dyadicIncrementSecondRate β)) ^ (N + 1)) /
    (1 - Real.sqrt (dyadicIncrementSecondRate β))

lemma nativeShiftedTailBound_nonneg {β : ℝ} (hβ : 10 < β) (N : ℕ) :
    0 ≤ nativeShiftedTailBound β N := by
  have hq : Real.sqrt (dyadicIncrementSecondRate β) < 1 :=
    sqrt_dyadicIncrementSecondRate_lt_one hβ
  unfold nativeShiftedTailBound
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))
    (sub_nonneg.mpr hq.le)

/-- A finite-range cutoff can be compared with the native remainder only after
its three gradients have been identified with the cumulative path fields.
The paths and the three almost-everywhere identities are retained explicitly;
this structure does not assert whole-function finite range for the native
cumulative field itself. -/
structure CumulativeCutoffDictionary (D : StationaryModel) (G : FiniteRangeFaceField) (N : ℕ) where
  negYPath : ComponentFacePath 0 (-step 1)
  negXPath : ComponentFacePath 0 (-step 0)
  negDiagonalPath : ComponentFacePath 0 (-(step 0 + step 1))
  negY_gradient : ∀ᵐ ω ∂D.π,
    G.data.toFun ω (-step 1) - G.data.toFun ω 0 =
      cumulativeNormalizedPathSum N ω negYPath
  negX_gradient : ∀ᵐ ω ∂D.π,
    G.data.toFun ω (-step 0) - G.data.toFun ω 0 =
      cumulativeNormalizedPathSum N ω negXPath
  negDiagonal_gradient : ∀ᵐ ω ∂D.π,
    G.data.toFun ω (-(step 0 + step 1)) - G.data.toFun ω 0 =
      cumulativeNormalizedPathSum N ω negDiagonalPath

/-- The `W`-face remainder is literally the complexified native shifted sum,
not an analogous one-copy series with a omitted-face name. -/
theorem omittedNegYFace_toLp_eq_nativeComplexTail_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N) :
    (omittedNegYFace D (StationaryModel.cutoffFace D G)).toLp 2 =
      nativeComplexTail D (actualOddFiniteField D E hradius) N (-step 1) := by
  apply Lp.ext
  filter_upwards [(omittedNegYFace D (StationaryModel.cutoffFace D G)).coeFn_toLp 2,
    coeFn_nativeComplexTail_of_crossingArmTails D E hradius hβ
      (-step 1) N C.negYPath, C.negY_gradient]
    with ω hface htail hgradient
  rw [hface, htail, omittedNegYFace_cutoffFace_complex]
  have hg := congrArg (fun r : ℝ => (r : ℂ)) hgradient
  push_cast at hg ⊢
  rw [normalizedHeight_zero]
  push_cast
  rw [hg]
  ring

/-- The `U`-face has the same literal native-tail identification. -/
theorem omittedNegXFace_toLp_eq_nativeComplexTail_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N) :
    (omittedNegXFace D (StationaryModel.cutoffFace D G)).toLp 2 =
      nativeComplexTail D (actualOddFiniteField D E hradius) N (-step 0) := by
  apply Lp.ext
  filter_upwards [(omittedNegXFace D (StationaryModel.cutoffFace D G)).coeFn_toLp 2,
    coeFn_nativeComplexTail_of_crossingArmTails D E hradius hβ
      (-step 0) N C.negXPath, C.negX_gradient]
    with ω hface htail hgradient
  rw [hface, htail, omittedNegXFace_cutoffFace_complex]
  have hg := congrArg (fun r : ℝ => (r : ℂ)) hgradient
  push_cast at hg ⊢
  rw [normalizedHeight_zero]
  push_cast
  rw [hg]
  ring

/-- The diagonal face uses its own finite path; it is not replaced by a
one-axis increment or by an unconditional square-diagonal estimate. -/
theorem omittedNegDiagonalFace_toLp_eq_nativeComplexTail_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N) :
    (omittedNegDiagonalFace D (StationaryModel.cutoffFace D G)).toLp 2 =
      nativeComplexTail D (actualOddFiniteField D E hradius)
        N (-(step 0 + step 1)) := by
  apply Lp.ext
  filter_upwards [(omittedNegDiagonalFace D
      (StationaryModel.cutoffFace D G)).coeFn_toLp 2,
    coeFn_nativeComplexTail_of_crossingArmTails D E hradius hβ
      (-(step 0 + step 1)) N C.negDiagonalPath, C.negDiagonal_gradient]
    with ω hface htail hgradient
  rw [hface, htail, omittedNegDiagonalFace_cutoffFace_complex]
  have hg := congrArg (fun r : ℝ => (r : ℂ)) hgradient
  push_cast at hg ⊢
  rw [normalizedHeight_zero]
  push_cast
  rw [hg]
  ring

/-- Exact three-face/one-datum identity for `celmass2N2xi`.  Every norm on the
right is the norm of the actual native omitted-band Hilbert sum. -/
theorem celmass2N2xi_eq_native_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N)
    (P : FiniteCell.Datum2) :
    celmass2N2xi D G P =
      let xi := fun i => (WithLp.fst P).ofLp i
      |xi 0 + xi 1| *
        (‖nativeComplexTail D (actualOddFiniteField D E hradius) N (-step 1)‖ +
          ‖nativeComplexTail D (actualOddFiniteField D E hradius) N (-step 0)‖) +
      |xi 0 - xi 1| *
        ‖nativeComplexTail D (actualOddFiniteField D E hradius)
          N (-(step 0 + step 1))‖ := by
  rw [celmass2N2xi, omittedNegYFace_toLp_eq_nativeComplexTail_of_crossingArmTails
      D E hradius hβ N G C,
    omittedNegXFace_toLp_eq_nativeComplexTail_of_crossingArmTails
      D E hradius hβ N G C,
    omittedNegDiagonalFace_toLp_eq_nativeComplexTail_of_crossingArmTails
      D E hradius hβ N G C]

/-- The literal two-axis `N2xi` amplitude is bounded by the native geometric
shifted-tail bound, with both axis channels retained. -/
theorem celmass2N2xi_le_native_weight_mul_tailBound_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N)
    (P : FiniteCell.Datum2) :
    celmass2N2xi D G P ≤
      (2 * |(WithLp.fst P).ofLp 0 + (WithLp.fst P).ofLp 1| +
        |(WithLp.fst P).ofLp 0 - (WithLp.fst P).ofLp 1|) *
        nativeShiftedTailBound E.beta N := by
  rw [celmass2N2xi_eq_native_of_crossingArmTails D E hradius hβ N G C]
  dsimp only
  let xi := fun i => (WithLp.fst P).ofLp i
  let A := nativeShiftedTailBound E.beta N
  have hy := norm_nativeComplexTail_le_of_crossingArmTails
    D E hradius hβ (-step 1) N
  have hx := norm_nativeComplexTail_le_of_crossingArmTails
    D E hradius hβ (-step 0) N
  have hd := norm_nativeComplexTail_le_of_crossingArmTails
    D E hradius hβ (-(step 0 + step 1)) N
  change ‖nativeComplexTail D (actualOddFiniteField D E hradius) N (-step 1)‖ ≤ A at hy
  change ‖nativeComplexTail D (actualOddFiniteField D E hradius) N (-step 0)‖ ≤ A at hx
  change ‖nativeComplexTail D (actualOddFiniteField D E hradius)
    N (-(step 0 + step 1))‖ ≤ A at hd
  have hA : 0 ≤ A := nativeShiftedTailBound_nonneg hβ N
  calc
    _ ≤ |xi 0 + xi 1| * (A + A) + |xi 0 - xi 1| * A := by gcongr
    _ = (2 * |xi 0 + xi 1| + |xi 0 - xi 1|) * A := by ring

/-- Common-scale form of the native `N2xi` consequence.  The coefficient `4`
is exactly the one produced by `celmass2_L2_common_scale`; no additional
radius or face-count factor is inserted. -/
theorem four_mul_commonScale_celmass2N2xi_sq_le_native_budget
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N)
    (P : FiniteCell.Datum2) {r s : ℝ} (hrs : 0 ≤ r * s) :
    4 * (r * s * celmass2N2xi D G P) ^ 2 ≤
      4 * (r * s *
        ((2 * |(WithLp.fst P).ofLp 0 + (WithLp.fst P).ofLp 1| +
          |(WithLp.fst P).ofLp 0 - (WithLp.fst P).ofLp 1|) *
          nativeShiftedTailBound E.beta N)) ^ 2 := by
  have hN := celmass2N2xi_le_native_weight_mul_tailBound_of_crossingArmTails
    D E hradius hβ N G C P
  have hN0 : 0 ≤ celmass2N2xi D G P := by
    unfold celmass2N2xi
    dsimp only
    positivity
  have ht0 : 0 ≤ (2 * |(WithLp.fst P).ofLp 0 + (WithLp.fst P).ofLp 1| +
      |(WithLp.fst P).ofLp 0 - (WithLp.fst P).ofLp 1|) *
      nativeShiftedTailBound E.beta N :=
    mul_nonneg (by positivity) (nativeShiftedTailBound_nonneg hβ N)
  have hsq := (sq_le_sq₀ (mul_nonneg hrs hN0) (mul_nonneg hrs ht0)).mpr
    (mul_le_mul_of_nonneg_left hN hrs)
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

/-- The remaining `hN2` gate is reduced to a source-scale choice for the
explicit native geometric budget.  This theorem does not assert that choice,
nor any changing-field `celiso` or nonlocal `L⁴` estimate. -/
theorem celmass2_hN2_of_native_budget
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N)
    (P : FiniteCell.Datum2) {r s C2 T : ℝ} (hrs : 0 ≤ r * s)
    (hbudget : 4 * (r * s *
      ((2 * |(WithLp.fst P).ofLp 0 + (WithLp.fst P).ofLp 1| +
        |(WithLp.fst P).ofLp 0 - (WithLp.fst P).ofLp 1|) *
        nativeShiftedTailBound E.beta N)) ^ 2 ≤ C2 * T) :
    4 * (r * s * celmass2N2xi D G P) ^ 2 ≤ C2 * T :=
  (four_mul_commonScale_celmass2N2xi_sq_le_native_budget
    D E hradius hβ N G C P hrs).trans hbudget

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi


#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.nativeRealTail
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.complexifyLp
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.coeFn_complexifyLp
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.norm_complexifyLp
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.coeFn_nativeFullSum_eq_height_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.coeFn_nativeRealTail_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.nativeComplexTail
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.coeFn_nativeComplexTail_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.norm_nativeComplexTail_le_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.nativeShiftedTailBound
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.nativeShiftedTailBound_nonneg
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.CumulativeCutoffDictionary
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.omittedNegYFace_toLp_eq_nativeComplexTail_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.omittedNegXFace_toLp_eq_nativeComplexTail_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.omittedNegDiagonalFace_toLp_eq_nativeComplexTail_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.celmass2N2xi_eq_native_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.celmass2N2xi_le_native_weight_mul_tailBound_of_crossingArmTails
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.four_mul_commonScale_celmass2N2xi_sq_le_native_budget
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.celmass2_hN2_of_native_budget

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.nativeRealTail
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.complexifyLp
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.coeFn_complexifyLp
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.norm_complexifyLp
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.coeFn_nativeFullSum_eq_height_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.coeFn_nativeRealTail_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.nativeComplexTail
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.coeFn_nativeComplexTail_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.norm_nativeComplexTail_le_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.nativeShiftedTailBound
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.nativeShiftedTailBound_nonneg
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.CumulativeCutoffDictionary
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.omittedNegYFace_toLp_eq_nativeComplexTail_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.omittedNegXFace_toLp_eq_nativeComplexTail_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.omittedNegDiagonalFace_toLp_eq_nativeComplexTail_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.celmass2N2xi_eq_native_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.celmass2N2xi_le_native_weight_mul_tailBound_of_crossingArmTails
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.four_mul_commonScale_celmass2N2xi_sq_le_native_budget
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.celmass2_hN2_of_native_budget
