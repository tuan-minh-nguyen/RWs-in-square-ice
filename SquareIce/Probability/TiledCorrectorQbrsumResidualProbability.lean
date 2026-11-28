/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.TiledCorrectorQbrsumResidualOccupation
import SquareIce.Probability.TiledCorrectorPaperScaleSummability
import SquareIce.Probability.TiledCorrectorTimeBracket
import SquareIce.Probability.RealTimeCountDeconditioning

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Probability summability for the normalized cell-bracket residual

The residual estimate in `TiledCorrectorQbrsumResidualOccupation` is used on
`qgood`, exactly as in the paper's `(qbrsum)` argument.  Its deterministic
majorant tends to zero for every positive `δ`; summability comes from the
bad-event probabilities, not from summing that majorant.  This distinction is
essential because the paper chooses `0 < δ < 1/8`.

The main generic theorem concerns occupation integrals on a shared probability
space.  The subsequent literal path version evaluates the changing local
minimizer and residual on the actual rate-two square-ice clock/choice history.
It proves only the cell-residual part of `(qbrsum)`, not the divergence-current
or centered-`d_r` estimates, full corrected covariation, tightness or QIP.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorQbrsumResidualProbability

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- The paper's `qsize` lower bound forces the cell amplitude to infinity.
The square is removed with the nonnegative square root, so no radius
identification or numerical rate for the amplitude is introduced. -/
theorem tendsto_sourceScale_atTop_of_qsize
    (sCell : ℕ → ℝ) (radiusC : ℝ) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    Tendsto sCell atTop atTop := by
  have hlinear : Tendsto (fun n : ℕ => radiusC * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hradiusC
  have hsquare : Tendsto (fun n => sCell n ^ 2) atTop atTop := by
    apply tendsto_atTop_mono (fun n => (hqsize n).trans' ?_) hlinear
    have hn : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    exact mul_le_mul_of_nonneg_left hn hradiusC.le
  have hsqrt := Real.tendsto_sqrt_atTop.comp hsquare
  simpa only [Function.comp_def, Real.sqrt_sq (hsCell _).le] using hsqrt

/-- The exact twelfth-power tail used by `qavsum` is summable from
`qsize`.  The exponent six on the squared lower bound is strictly larger than
one, so this uses no numerical value of `sCell` or `sbar`. -/
theorem summable_sourceScale_inv_twelve_of_qsize
    (sCell : ℕ → ℝ) (radiusC : ℝ) (hradiusC : 0 < radiusC)
    (_hsCell : ∀ n, 0 < sCell n)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    Summable (fun n => (sCell n ^ 12)⁻¹) := by
  have hbase := summable_one_div_nat_add_one_pow (k := 6) (by norm_num)
  have hmajor : Summable (fun n : ℕ =>
      (radiusC ^ 6)⁻¹ * (1 / ((n : ℝ) + 1) ^ 6)) :=
    hbase.mul_left (radiusC ^ 6)⁻¹
  apply hmajor.of_nonneg_of_le (fun n => by positivity)
  intro n
  have hpow : radiusC ^ 6 * ((n : ℝ) + 1) ^ 6 ≤ sCell n ^ 12 := by
    calc
      radiusC ^ 6 * ((n : ℝ) + 1) ^ 6 =
          (radiusC * ((n : ℝ) + 1)) ^ 6 := by rw [mul_pow]
      _ ≤ (sCell n ^ 2) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (hqsize n) 6
      _ = sCell n ^ 12 := by ring
  have hden : 0 < radiusC ^ 6 * ((n : ℝ) + 1) ^ 6 := by positivity
  have hinv : (sCell n ^ 12)⁻¹ ≤
      (radiusC ^ 6 * ((n : ℝ) + 1) ^ 6)⁻¹ := by
    simpa only [← one_div] using one_div_le_one_div_of_le hden hpow
  calc
    (sCell n ^ 12)⁻¹ ≤ (radiusC ^ 6 * ((n : ℝ) + 1) ^ 6)⁻¹ := hinv
    _ = (radiusC ^ 6)⁻¹ * (1 / ((n : ℝ) + 1) ^ 6) := by
      rw [mul_inv]
      ring

/-- The finite-horizon residual majorant vanishes whenever the
amplitude-to-physical normalization has a finite limit and `δ` is positive.
This is a limit statement only; the majorant itself is not asserted summable. -/
theorem tendsto_cellBracketError_majorant
    (T a sCell : ℕ → ℝ) (C δ L : ℝ)
    (hδ : 0 < δ) (hsCell : ∀ n, 0 < sCell n) (ha : ∀ n, 0 < a n)
    (hsTop : Tendsto sCell atTop atTop)
    (hscale : Tendsto (fun n => T n * sCell n / (a n ^ 2)) atTop (𝓝 L)) :
    Tendsto (fun n => C * T n * sCell n ^ (1 - δ / 2) /
      (Real.sqrt 2 * a n ^ 2)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n => sCell n ^ (-δ / 2)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := δ / 2) (by linarith)).comp hsTop
    simpa only [Function.comp_def, neg_div] using h
  have hprod := hscale.mul hpow
  have heq : (fun n => C * T n * sCell n ^ (1 - δ / 2) /
      (Real.sqrt 2 * a n ^ 2)) = fun n =>
      (C / Real.sqrt 2) *
        ((T n * sCell n / (a n ^ 2)) * sCell n ^ (-δ / 2)) := by
    funext n
    have hrpow : sCell n ^ (1 - δ / 2) = sCell n * sCell n ^ (-δ / 2) := by
      calc
        sCell n ^ (1 - δ / 2) = sCell n ^ (1 + (-δ / 2)) := by congr 1; ring
        _ = sCell n ^ (1 : ℝ) * sCell n ^ (-δ / 2) :=
          Real.rpow_add (hsCell n) _ _
        _ = sCell n * sCell n ^ (-δ / 2) := by rw [Real.rpow_one]
    rw [hrpow]
    have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    have han : a n ≠ 0 := (ha n).ne'
    field_simp
  rw [heq]
  simpa using hprod.const_mul (C / Real.sqrt 2)

/-- **Summable normalized cell-residual exceptional probabilities.**  The
`good` hypothesis is the literal finite-horizon `qgood` occupation input:
integrability and the two `g,d` budgets.  On that event the existing
Cauchy--Schwarz theorem controls the residual.  Eventually every fixed
threshold event is therefore contained in `goodᶜ`, whose probabilities are
summable by `hbad`. -/
theorem summable_measureReal_cellBracketError_exception_of_qgood
    {Ω : Type*} {E : ℕ → Type*} [MeasurableSpace Ω]
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    (P : Measure Ω) [IsFiniteMeasure P]
    (μ : ℕ → Measure ℝ) (F R : ∀ n, Ω → ℝ → E n) (good : ℕ → Set Ω)
    (T a sCell : ℕ → ℝ) (C δ radiusC L : ℝ)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hradiusC : 0 < radiusC)
    (hT : ∀ n, 0 ≤ T n) (ha : ∀ n, 0 < a n) (hsCell : ∀ n, 0 < sCell n)
    (hscale : Tendsto (fun n => T n * sCell n / (a n ^ 2)) atTop (𝓝 L))
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2)
    (hgood : ∀ n z, z ∈ good n →
      Integrable (fun u => cellBracketG (sCell n) (F n z u) (R n z u)) (μ n) ∧
      Integrable (fun u => cellBracketD (F n z u) (R n z u)) (μ n) ∧
      (∫ u, cellBracketG (sCell n) (F n z u) (R n z u) ∂μ n) ≤
        C * T n * sCell n ^ (-δ) ∧
      (∫ u, cellBracketD (F n z u) (R n z u) ∂μ n) ≤ C * T n * sCell n)
    (hbad : Summable (fun n => P.real (good n)ᶜ))
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n => P.real {z |
      ε < |∫ u, cellBracketError (F n z u) (R n z u) ∂μ n| / a n ^ 2}) := by
  have hsTop := tendsto_sourceScale_atTop_of_qsize sCell radiusC hradiusC hsCell hqsize
  have hmajor := tendsto_cellBracketError_majorant T a sCell C δ L
    hδ hsCell ha hsTop hscale
  have hev : ∀ᶠ n in atTop,
      C * T n * sCell n ^ (1 - δ / 2) / (Real.sqrt 2 * a n ^ 2) < ε :=
    hmajor.eventually_lt_const hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  apply (summable_nat_add_iff N).mp
  have hbad' : Summable (fun n => P.real (good (n + N))ᶜ) :=
    (summable_nat_add_iff N).2 hbad
  apply hbad'.of_nonneg_of_le (fun _ => measureReal_nonneg)
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change z ∉ good (n + N)
  intro hzgood
  obtain ⟨hg, hd, hgb, hdb⟩ := hgood (n + N) z hzgood
  have hocc := abs_integral_cellBracketError_div_sq_le_normalized
    (μ := μ (n + N)) (F := F (n + N) z) (R := R (n + N) z)
    (s := sCell (n + N)) (C := C) (T := T (n + N)) (δ := δ) (a := a (n + N))
    (hsCell (n + N)) hC (hT (n + N)) (ha (n + N)) hg hd hgb hdb
  have hsmall := hN (n + N) (by omega)
  change ε < |∫ u, cellBracketError (F (n + N) z u) (R (n + N) z u)
    ∂μ (n + N)| / a (n + N) ^ 2 at hz
  linarith

/-- The changing-cell minimizing gradient on the actual augmented square-ice
path.  At continuous time `u`, the skeleton index is the literal realized
rate-two clock count and the choices are the same fibre `z.2`. -/
noncomputable def tiledQuenchedLocalGradient
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (S : Datum2)
    (ω : Environment) (θ : GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (u : ℝ) : U.EdgeField :=
  localGradient U ν hν (fieldCellFaceData G U
    (tiledClockSkeletonState U (ω, θ) start
      ((realizedJumpClock z.1).count u, z.2)) 0) S

/-- The matching changing-cell stream residual on the same augmented path,
with no independently resampled spatial or clock history. -/
noncomputable def tiledQuenchedLocalResidual
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (S : Datum2)
    (ω : Environment) (θ : GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (u : ℝ) : U.EdgeField :=
  localResidual U ν hν (fieldCellFaceData G U
    (tiledClockSkeletonState U (ω, θ) start
      ((realizedJumpClock z.1).count u, z.2)) 0) S

/-- The signed cell-bracket residual occupied from time zero to `T` on the
actual quenched square-ice path.  The restricted Lebesgue measure preserves
the positive finite-horizon orientation used by the occupation estimate. -/
noncomputable def tiledQuenchedCellBracketErrorIntegral
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (S : Datum2)
    (ω : Environment) (θ : GridOffset U) (start : Lattice) (T : ℝ)
    (z : QuenchedSpace) : ℝ :=
  ∫ u, cellBracketError
    (tiledQuenchedLocalGradient G U ν hν S ω θ start z u)
    (tiledQuenchedLocalResidual G U ν hν S ω θ start z u)
    ∂(volume.restrict (Set.Ioc 0 T))

/-- The exact finite-horizon `qgood` occupation package on one path fibre:
integrability and the two source `g,d` budgets.  This predicate does not
contain the residual-smallness conclusion proved below. -/
def TiledQuenchedGoodOccupation
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (S : Datum2)
    (ω : Environment) (θ : GridOffset U) (start : Lattice) (T s C δ : ℝ)
    (z : QuenchedSpace) : Prop :=
  Integrable (fun u => cellBracketG s
    (tiledQuenchedLocalGradient G U ν hν S ω θ start z u)
    (tiledQuenchedLocalResidual G U ν hν S ω θ start z u))
    (volume.restrict (Set.Ioc 0 T)) ∧
  Integrable (fun u => cellBracketD
    (tiledQuenchedLocalGradient G U ν hν S ω θ start z u)
    (tiledQuenchedLocalResidual G U ν hν S ω θ start z u))
    (volume.restrict (Set.Ioc 0 T)) ∧
  (∫ u, cellBracketG s
    (tiledQuenchedLocalGradient G U ν hν S ω θ start z u)
    (tiledQuenchedLocalResidual G U ν hν S ω θ start z u)
    ∂(volume.restrict (Set.Ioc 0 T))) ≤ C * T * s ^ (-δ) ∧
  (∫ u, cellBracketD
    (tiledQuenchedLocalGradient G U ν hν S ω θ start z u)
    (tiledQuenchedLocalResidual G U ν hν S ω θ start z u)
    ∂(volume.restrict (Set.Ioc 0 T))) ≤ C * T * s

/-- **Literal path-form summable residual bound at the physical dyadic
normalization.**  The cell and physical amplitudes remain distinct:
`qtnorm` compares them through `paperDyadicNormalizationRatio`.  The fixed
positive horizon multiplier is `m`, and the physical amplitude is exactly
`physicalDyadicSpatialScale sbar n`.

The hypotheses `hgood`/`hbadBound` are precisely the remaining source
occupation and exceptional-event inputs on the actual clock/choice path;
`qsize` proves the required bad-event summability.  No conclusion
about divergence currents, centred `d_r`, the other two bracket terms,
corrected-natural prefix reconstruction or full covariation is hidden here. -/
theorem summable_measureReal_tiledQuenchedCellBracketError_exception_of_paperScale
    (G : ℕ → FiniteRangeFaceField) (U : ℕ → Rect) (ν : ℕ → ℝ)
    (hν : ∀ n, 0 < ν n) (S : ℕ → Datum2)
    (sCell : ℕ → ℝ) (sbar : ℝ → ℝ) (ω : Environment)
    (θ : ∀ n, GridOffset (U n)) (start : Lattice) (good : ℕ → Set QuenchedSpace)
    (C δ radiusC m Cbad : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hradiusC : 0 < radiusC) (hm : 0 < m) (_hCbad : 0 ≤ Cbad)
    (hsCell : ∀ n, 0 < sCell n)
    (hsbar : ∀ n, 0 < sbar (Real.sqrt ((2 : ℝ) ^ n)))
    (hqtnorm : Tendsto (paperDyadicNormalizationRatio sCell sbar) atTop (𝓝 1))
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2)
    (hgood : ∀ n z, z ∈ good n →
      TiledQuenchedGoodOccupation (G n) (U n) (ν n) (hν n) (S n)
        ω (θ n) start ((2 : ℝ) ^ n * m) (sCell n) C δ z)
    (hbadBound : ∀ n, (independentQuenchedLaw ω start).real (good n)ᶜ ≤
      Cbad * (sCell n ^ 12)⁻¹)
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n => (independentQuenchedLaw ω start).real {z |
      ε < |tiledQuenchedCellBracketErrorIntegral
        (G n) (U n) (ν n) (hν n) (S n) ω (θ n) start
          ((2 : ℝ) ^ n * m) z| / physicalDyadicSpatialScale sbar n ^ 2}) := by
  have ha : ∀ n, 0 < physicalDyadicSpatialScale sbar n := by
    intro n
    rw [physicalDyadicSpatialScale_eq]
    exact Real.sqrt_pos.2 (mul_pos (by positivity) (hsbar n))
  have hT : ∀ n, 0 ≤ (2 : ℝ) ^ n * m := fun n => by positivity
  have hscale : Tendsto (fun n =>
      ((2 : ℝ) ^ n * m) * sCell n / physicalDyadicSpatialScale sbar n ^ 2)
      atTop (𝓝 m) := by
    have h : Tendsto (fun n => m * paperDyadicNormalizationRatio sCell sbar n)
        atTop (𝓝 m) := by simpa using hqtnorm.const_mul m
    apply h.congr'
    filter_upwards with n
    unfold paperDyadicNormalizationRatio
    ring
  have hbad : Summable (fun n => (independentQuenchedLaw ω start).real (good n)ᶜ) := by
    have hscaleBad := (summable_sourceScale_inv_twelve_of_qsize
      sCell radiusC hradiusC hsCell hqsize).mul_left Cbad
    exact hscaleBad.of_nonneg_of_le (fun _ => measureReal_nonneg) hbadBound
  exact
    (summable_measureReal_cellBracketError_exception_of_qgood
      (P := independentQuenchedLaw ω start)
      (μ := fun n => volume.restrict (Set.Ioc 0 ((2 : ℝ) ^ n * m)))
      (F := fun n z u => tiledQuenchedLocalGradient
        (G n) (U n) (ν n) (hν n) (S n) ω (θ n) start z u)
      (R := fun n z u => tiledQuenchedLocalResidual
        (G n) (U n) (ν n) (hν n) (S n) ω (θ n) start z u)
      (good := good) (T := fun n => (2 : ℝ) ^ n * m)
      (a := physicalDyadicSpatialScale sbar) (sCell := sCell)
      C δ radiusC m hC hδ hradiusC hT ha hsCell hscale
      (hqsize := hqsize)
      (hgood := by
        intro n z hz
        exact hgood n z hz)
      (hbad := hbad) (ε := ε) hε)

end

end SquareIce.FullPlaneWalk.TiledCorrectorQbrsumResidualProbability
