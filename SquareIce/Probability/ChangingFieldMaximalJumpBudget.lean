/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.QuenchedChangingFieldFourthJump
import SquareIce.Probability.QuenchedJ1Annealing
import SquareIce.Probability.TiledCorrectorQjumpQuantitativeBudget

/-!
# Annealed maximal normalized jumps and explicit changing-field budgets

The quenched maximal-jump estimate is integrated once more over the stationary
environment.  Cauchy--Schwarz then controls the annealed expected maximal
normalized squared jump by the square root of the annealed normalized fourth
jump moment.  The proof establishes the outer integrability, rather than
using Bochner's integral-zero convention for nonintegrable functions.

At the changing-field scale, an even quartic decay exponent `2*r` with `2 ≤ r`
therefore gives a summable maximal-jump majorant and a shifted Basel-tail
budget.  The original corrector, cell data, time `2^n*m` and physical spatial
normalization vary at every index.  No new cell-moment or radius theorem is
asserted: all such inputs remain hypotheses.  The endpoint `r = 1` is not
promoted to summability.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

set_option maxHeartbeats 800000

namespace SquareIce.FullPlaneWalk.ChangingFieldMaximalJump

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open RealizedTrajectory RealizedTrajectory.Canonical
open CorrectedMaximalSquaredJump
open QuenchedChangingField
open QuenchedJ1

noncomputable section

/-- Joint environment/path measurability of the actual finite-time maximal
squared corrected jump.  The random realized count is evaluated, not replaced
by a deterministic cardinal bound. -/
private lemma measurable_maxSquaredJump_joint
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u) (start : Lattice) :
    Measurable (fun z : Environment × (ℕ × (ℕ → Choice)) =>
      maxSquaredJump u z.1 start z.2) := by
  let F : (Environment × (ℕ → Choice)) → ℕ → ℝ≥0 := fun z n =>
    (Finset.range n).sup fun k => ‖correctedSkeletonJump u z.1 start z.2 k‖₊ ^ 2
  have hF : Measurable F := measurable_pi_lambda _ (fun n => by
    apply measurable_finset_sup_nnreal
    intro k _hk
    exact (measurable_correctedSkeletonJump_joint hu start k).nnnorm.pow_const 2)
  change Measurable (fun q : Environment × (ℕ × (ℕ → Choice)) =>
    (F (q.1, q.2.2) q.2.1 : ℝ))
  exact measurable_subtype_coe.comp (measurable_nat_eval.comp
    ((measurable_fst.comp measurable_snd).prodMk
      (hF.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))

/-- Joint measurability after subordination by the literal realized clock and
normalization by `a^2`. -/
private lemma measurable_canonicalNormalizedMaxSquaredJump_joint
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (start : Lattice) (t a : ℝ) :
    Measurable (fun z : Environment × (RateTwoClockSpace × (ℕ → Choice)) =>
      canonicalNormalizedMaxSquaredJump u z.1 start t a z.2) := by
  exact ((measurable_maxSquaredJump_joint hu start).comp
    (measurable_fst.prodMk
      ((measurable_countSkeletonAt realCount t (measurable_realCount t)).comp
        measurable_snd))).div_const _

/-- The annealed expected maximal normalized squared corrected jump, written as
the environment mixture of the actual quenched expectations. -/
noncomputable def annealedNormalizedMaxSquaredJump
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ))
    (start : Lattice) (t a : ℝ) : ℝ :=
  ∫ ω, ∫ z, canonicalNormalizedMaxSquaredJump u ω start t a z
    ∂independentQuenchedLaw ω start ∂D.π

lemma annealedNormalizedMaxSquaredJump_nonneg
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ))
    (start : Lattice) (t a : ℝ) :
    0 ≤ annealedNormalizedMaxSquaredJump D u start t a := by
  exact integral_nonneg fun ω => integral_nonneg fun z =>
    canonicalNormalizedMaxSquaredJump_nonneg u ω start t a z

/-- **Two-stage Cauchy--Schwarz for the actual maximal corrected jump.**
The corrector band supplies the same local fourth-jump integrability used by
the quenched theorem.  The conclusion includes environment integrability of the
quenched maximal-jump expectation. -/
theorem integrable_and_annealedNormalizedMaxSquaredJump_le_sqrt
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (start : Lattice) (t a : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => ∫ z, canonicalNormalizedMaxSquaredJump u ω start t a z
      ∂independentQuenchedLaw ω start) D.π ∧
    annealedNormalizedMaxSquaredJump D u start t a ≤
      Real.sqrt (fullPlaneAnnealedCorrectedFourthJumpMoment D u start t / a ^ 4) := by
  let M : Environment → ℝ := fun ω => ∫ z,
    canonicalNormalizedMaxSquaredJump u ω start t a z ∂independentQuenchedLaw ω start
  let E : Environment → ℝ := fun ω =>
    fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t / a ^ 4
  have hM : Measurable M := by
    have h := (measurable_canonicalNormalizedMaxSquaredJump_joint hu start t a).stronglyMeasurable
      |>.integral_kernel_prod_right' (κ := quenchedClockSkeletonKernel start)
    simpa only [M, quenchedClockSkeletonKernel_apply] using h.measurable
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω => integral_nonneg fun z =>
    canonicalNormalizedMaxSquaredJump_nonneg u ω start t a z
  have hE : Integrable E D.π := by
    exact (integrable_fullPlaneQuenchedCorrectedFourthJumpMoment
      D hu hB hbound start t).div_const _
  have hsq (ω : Environment) : M ω ^ 2 ≤ E ω := by
    have hinner := (integral_canonicalNormalizedMaxSquaredJump_le_sqrt
      hu ω start t a ht (integrable_correctorFourthJumpEnergy_of_bounded
        hu hB hbound ω start t)).2
    have hE0 : 0 ≤ E ω := div_nonneg
      (fullPlaneQuenchedCorrectedFourthJumpMoment_nonneg u ω start t) (by positivity)
    calc
      M ω ^ 2 ≤ (Real.sqrt (E ω)) ^ 2 := pow_le_pow_left₀ (hM0 ω) hinner 2
      _ = E ω := Real.sq_sqrt hE0
  have h := integrable_and_integral_le_sqrt_of_sq_le D.π hM hM0 hE hsq
  refine ⟨h.1, ?_⟩
  change (∫ ω, M ω ∂D.π) ≤
    Real.sqrt (fullPlaneAnnealedCorrectedFourthJumpMoment D u start t / a ^ 4)
  calc
    (∫ ω, M ω ∂D.π) ≤ Real.sqrt (∫ ω, E ω ∂D.π) := h.2
    _ = Real.sqrt (fullPlaneAnnealedCorrectedFourthJumpMoment D u start t / a ^ 4) := by
      congr 1
      simpa only [E, fullPlaneAnnealedCorrectedFourthJumpMoment] using
        (integral_div (μ := D.π) (a ^ 4) (fun ω =>
          fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t))

/-- The literal annealed expected maximal normalized squared jump for the
changing tiled corrector.  Its cell, coefficient field and physical scale all
retain their dyadic dependence. -/
noncomputable def dyadicChangingFieldAnnealedMaxSquaredJumpError
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) (m : ℝ) (n : ℕ) : ℝ :=
  annealedNormalizedMaxSquaredJump D
    (tiledTrialVector D (G n) (U n) (ν n) (hν n)
      (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n)))
    start ((2 : ℝ) ^ n * m) (qpaperNormalization ((2 : ℝ) ^ n) (s n))

lemma dyadicChangingFieldAnnealedMaxSquaredJumpError_nonneg
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) (m : ℝ) (n : ℕ) :
    0 ≤ dyadicChangingFieldAnnealedMaxSquaredJumpError
      D G U ν hν qP qQ start s m n := by
  exact annealedNormalizedMaxSquaredJump_nonneg _ _ _ _ _

/-- The two annealed jump statistics are related by a genuine square-root
inequality, including integrability of every quenched maximal-jump expectation
over the environment. -/
theorem integrable_and_dyadicChangingFieldAnnealedMaxSquaredJumpError_le_sqrt
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m) (n : ℕ) :
    Integrable (fun ω => ∫ z, canonicalNormalizedMaxSquaredJump
      (tiledTrialVector D (G n) (U n) (ν n) (hν n)
        (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n)))
      ω start ((2 : ℝ) ^ n * m) (qpaperNormalization ((2 : ℝ) ^ n) (s n)) z
      ∂independentQuenchedLaw ω start) D.π ∧
    dyadicChangingFieldAnnealedMaxSquaredJumpError
      D G U ν hν qP qQ start s m n ≤
    Real.sqrt (dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m n) := by
  let _ : Nonempty Environment := nonempty_of_isProbabilityMeasure D.π
  let u := tiledTrialVector D (G n) (U n) (ν n) (hν n)
    (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n))
  let B := tiledTrialVectorBand (G n) (U n) (ν n) (hν n)
    (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n))
  have hu : Measurable u := measurable_tiledTrialVector D (G n) (U n) (ν n) (hν n) _ _
  have hB : 0 ≤ B := tiledTrialVectorBand_nonneg D (G n) (U n) (ν n) (hν n)
    _ _ (Classical.choice inferInstance)
  have hbound : ∀ ω, ‖u ω‖ ≤ B :=
    norm_tiledTrialVector_le_tiledTrialVectorBand D (G n) (U n) (ν n) (hν n) _ _
  exact integrable_and_annealedNormalizedMaxSquaredJump_le_sqrt
    D hu hB hbound start _ _ (mul_nonneg (pow_nonneg (by norm_num) n) hm)

private lemma summable_shifted_one_div_nat_add_one_sq_maxJump (j : ℕ) :
    Summable (fun n : ℕ => (1 : ℝ) / ((n + j + 1 : ℕ) : ℝ) ^ 2) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
    (j + 1)).2 hasSum_zeta_two.summable
  apply h.congr
  intro n
  congr 3

private lemma tsum_shifted_one_div_nat_add_one_sq_maxJump (j : ℕ) :
    (∑' n : ℕ, (1 : ℝ) / ((n + j + 1 : ℕ) : ℝ) ^ 2) =
      paperQjumpQuarticTailBudget j := by
  have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add (j + 1)
  rw [hasSum_zeta_two.tsum_eq, Finset.sum_range_succ'] at h
  have hsum : (∑ i ∈ Finset.range j,
        (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) +
      (∑' n : ℕ, (1 : ℝ) / ((n + j + 1 : ℕ) : ℝ) ^ 2) =
        Real.pi ^ 2 / 6 := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h
  unfold paperQjumpQuarticTailBudget
  linarith

/-- A scaled shifted `r`-series is summable for `r ≥ 2`, with the unconsumed
Basel terms as an explicit upper budget. -/
private lemma summable_and_tsum_scaled_pseries_tail_le_maxJump
    {A : ℝ} (hA : 0 ≤ A) {r : ℕ} (hr : 2 ≤ r) (j : ℕ) :
    Summable (fun n : ℕ => A / ((n + j + 1 : ℕ) : ℝ) ^ r) ∧
    (∑' n : ℕ, A / ((n + j + 1 : ℕ) : ℝ) ^ r) ≤
      A * paperQjumpQuarticTailBudget j := by
  let q : ℕ → ℝ := fun n => A / ((n + j + 1 : ℕ) : ℝ) ^ r
  let p : ℕ → ℝ := fun n => A * ((1 : ℝ) / ((n + j + 1 : ℕ) : ℝ) ^ 2)
  have hp : Summable p := (summable_shifted_one_div_nat_add_one_sq_maxJump j).mul_left A
  have hpoint (n : ℕ) : q n ≤ p n := by
    dsimp [q, p]
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left hA (by positivity)
    exact pow_le_pow_right₀ (by
      have : (1 : ℕ) ≤ n + j + 1 := by omega
      exact_mod_cast this) hr
  have hq : Summable q := hp.of_nonneg_of_le (fun n => by dsimp [q]; positivity) hpoint
  refine ⟨hq, ?_⟩
  calc
    (∑' n, q n) ≤ ∑' n, p n := hq.tsum_le_tsum hpoint hp
    _ = A * ∑' n : ℕ, (1 : ℝ) / ((n + j + 1 : ℕ) : ℝ) ^ 2 := tsum_mul_left
    _ = A * paperQjumpQuarticTailBudget j := by
      rw [tsum_shifted_one_div_nat_add_one_sq_maxJump]

private lemma sqrt_mul_div_pow_two_mul_maxJump
    {L C x : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hx : 0 ≤ x) (r : ℕ) :
    Real.sqrt (L * (C / x ^ (2 * r))) = Real.sqrt (L * C) / x ^ r := by
  have hpow : x ^ (2 * r) = (x ^ r) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hpow, show L * (C / (x ^ r) ^ 2) = (L * C) / (x ^ r) ^ 2 by ring,
    Real.sqrt_div (mul_nonneg hL hC), Real.sqrt_sq (pow_nonneg hx r)]

private lemma nonnegative_cscale_of_compare_maxJump {sCell s Cscale : ℝ}
    (hs : 0 < s) (hcompare : sCell ^ 2 ≤ Cscale * s ^ 2) : 0 ≤ Cscale := by
  by_contra hneg
  have hCs : Cscale < 0 := lt_of_not_ge hneg
  have hprod : Cscale * s ^ 2 < 0 := mul_neg_of_neg_of_pos hCs (pow_pos hs 2)
  nlinarith [sq_nonneg sCell]

/-- **Pointwise maximal-jump majorant at the actual changing-field scale.**
The square root of the quartic `16*m*K*Cscale*b_n` bound is retained exactly;
there is no replacement by the raw bounded-corrector estimate. -/
theorem dyadicChangingFieldAnnealedMaxSquaredJumpError_le_pseries
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (N sCell s : ℕ → ℝ) {K Cscale Cradius radiusC m : ℝ}
    (r : ℕ) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (2 * r + 1)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) (n : ℕ) :
    dyadicChangingFieldAnnealedMaxSquaredJumpError
      D G U ν hν qP qQ start s m n ≤
    Real.sqrt (16 * m * K * Cscale * (Cradius / radiusC ^ (2 * r))) /
      ((n + 1 : ℕ) : ℝ) ^ r := by
  let L : ℝ := 16 * m * K * Cscale
  let C : ℝ := Cradius / radiusC ^ (2 * r)
  have hCs : 0 ≤ Cscale := nonnegative_cscale_of_compare_maxJump (hs 0) (hcompare 0)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmax := (integrable_and_dyadicChangingFieldAnnealedMaxSquaredJumpError_le_sqrt
    D G U ν hν qP qQ start s hm n).2
  have he : dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m n ≤ L * (C / ((n + 1 : ℕ) : ℝ) ^ (2 * r)) := by
    have hfirst := dyadicChangingFieldError_le_quarticScale
      D G U ν hν qP qQ start N sCell s hK hm hs hsharpP hsharpQ hcompare n
    have hsecond := paperQjumpQuarticScaleTerm_le_pseries
      N sCell Cradius radiusC (2 * r) hCradius hradiusC hsCell hradius hqsize n
    exact hfirst.trans (mul_le_mul_of_nonneg_left hsecond hL)
  calc
    dyadicChangingFieldAnnealedMaxSquaredJumpError
        D G U ν hν qP qQ start s m n ≤
        Real.sqrt (dyadicChangingFieldCoordinateCorrectedFourthJumpError
          D G U ν hν qP qQ start s m n) := hmax
    _ ≤ Real.sqrt (L * (C / ((n + 1 : ℕ) : ℝ) ^ (2 * r))) :=
      Real.sqrt_le_sqrt he
    _ = Real.sqrt (L * C) / ((n + 1 : ℕ) : ℝ) ^ r :=
      sqrt_mul_div_pow_two_mul_maxJump hL hC (by positivity) r
    _ = Real.sqrt (16 * m * K * Cscale * (Cradius / radiusC ^ (2 * r))) /
      ((n + 1 : ℕ) : ℝ) ^ r := rfl

/-- **Summable annealed maximal-jump tail with an explicit Basel budget.**
If the quartic scale has exponent `2*r` and `2 ≤ r`, the expected maximal
normalized squared jumps themselves are summable after every cutoff.  This is
strictly stronger than deducing convergence from summable fourth-jump errors.
All sharp cell statistics and radius/scale premises remain exactly those of the
quartic estimate. -/
theorem summable_and_tsum_dyadicChangingFieldAnnealedMaxSquaredJumpError_tail_le
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (N sCell s : ℕ → ℝ) {K Cscale Cradius radiusC m : ℝ}
    (r : ℕ) (hr : 2 ≤ r) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (2 * r + 1)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) (j : ℕ) :
    Summable (fun n => dyadicChangingFieldAnnealedMaxSquaredJumpError
      D G U ν hν qP qQ start s m (n + j)) ∧
    (∑' n, dyadicChangingFieldAnnealedMaxSquaredJumpError
      D G U ν hν qP qQ start s m (n + j)) ≤
    Real.sqrt (16 * m * K * Cscale * (Cradius / radiusC ^ (2 * r))) *
      paperQjumpQuarticTailBudget j := by
  let A : ℝ := Real.sqrt (16 * m * K * Cscale * (Cradius / radiusC ^ (2 * r)))
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  obtain ⟨hmajor, hbudget⟩ := summable_and_tsum_scaled_pseries_tail_le_maxJump hA hr j
  have hpoint (n : ℕ) : dyadicChangingFieldAnnealedMaxSquaredJumpError
      D G U ν hν qP qQ start s m (n + j) ≤
      A / ((n + j + 1 : ℕ) : ℝ) ^ r := by
    exact dyadicChangingFieldAnnealedMaxSquaredJumpError_le_pseries
      D G U ν hν qP qQ start N sCell s r hK hm hCradius hradiusC
      hsCell hs hsharpP hsharpQ hcompare hradius hqsize (n + j)
  have he : Summable (fun n => dyadicChangingFieldAnnealedMaxSquaredJumpError
      D G U ν hν qP qQ start s m (n + j)) := hmajor.of_nonneg_of_le
    (fun n => dyadicChangingFieldAnnealedMaxSquaredJumpError_nonneg
      D G U ν hν qP qQ start s m (n + j)) hpoint
  refine ⟨he, ?_⟩
  exact (he.tsum_le_tsum hpoint hmajor).trans hbudget

/-- Total annealed maximal-jump budget, the `j = 0` specialization. -/
theorem summable_and_tsum_dyadicChangingFieldAnnealedMaxSquaredJumpError_le_pi_sq
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (N sCell s : ℕ → ℝ) {K Cscale Cradius radiusC m : ℝ}
    (r : ℕ) (hr : 2 ≤ r) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (2 * r + 1)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    Summable (dyadicChangingFieldAnnealedMaxSquaredJumpError
      D G U ν hν qP qQ start s m) ∧
    (∑' n, dyadicChangingFieldAnnealedMaxSquaredJumpError
      D G U ν hν qP qQ start s m n) ≤
    Real.sqrt (16 * m * K * Cscale * (Cradius / radiusC ^ (2 * r))) *
      (Real.pi ^ 2 / 6) := by
  simpa only [Nat.add_zero, paperQjumpQuarticTailBudget, Finset.range_zero,
    Finset.sum_empty, sub_zero] using
    summable_and_tsum_dyadicChangingFieldAnnealedMaxSquaredJumpError_tail_le
      D G U ν hν qP qQ start N sCell s r hr hK hm hCradius hradiusC
      hsCell hs hsharpP hsharpQ hcompare hradius hqsize 0

/-- The square-root endpoint is genuinely harmonic: this numerical majorant is
not summable.  It does not assert divergence of any particular square-ice
process; it explains why the preceding theorem requires `r ≥ 2`. -/
theorem not_summable_sqrt_one_div_nat_add_one_sq :
    ¬ Summable (fun n : ℕ => Real.sqrt ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  have heq : (fun n : ℕ => Real.sqrt ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)) =
      (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    funext n
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
  rw [heq]
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 1).1
  simpa only [Nat.cast_add, Nat.cast_one] using h

end

end SquareIce.FullPlaneWalk.ChangingFieldMaximalJump
