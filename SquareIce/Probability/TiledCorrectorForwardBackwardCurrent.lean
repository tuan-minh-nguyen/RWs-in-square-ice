/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorQbrsumDivergenceProbability

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Forward/backward current compensation on the augmented tiled path

This module proves the algebraic part of `(qfb)` for a real current on the
original environment/grid-offset state.  The forward residual has the actual
signed jump sum minus its outgoing-rate occupation.  The backward endpoint
residual is the source expression `-A_T` minus the adjoint-rate occupation.
The two adjoint-rate pairings `c_e + T_e c_-e = 1` and
`c_-e + T_-e c_e = 1` make their sum the literal backward-divergence
occupation.

The signed sum is evaluated at the random number of arrivals before the
horizon.  The holding-sum form exposes every completed holding interval and
the unfinished terminal interval on the same prefix-dependent clock/choice
path.  No new trajectory, resampled offset, or deterministic count is used.

We also prove pointwise, stationary-expectation, and linear-horizon annealed
bounds for the forward and backward bracket densities.  The terminal `(qfb)`
identity and all bracket estimates are specialized to the literal
arrow-weighted squared-field current consumed by `hcur`; their bounded-density
premise is discharged from the fixed-bond minimizing-field bounds.

These are not proofs that the residuals are martingales in forward and
reversed filtrations.  The reversed filtration/realization, its right and left
limits, the square-integrable martingale bracket identities, Doob's maximal
inequality, and the linear-horizon `qcur` estimate remain separate inputs.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Translate a current defined at the origin of the augmented state. -/
def qfbCurrentTranslate {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (z : Lattice) :
    Axis → (Environment × GridOffset U) → ℝ :=
  fun i a => V i (jointTranslate U z a)

/-- The ordinary backward divergence of a current at the augmented origin. -/
def qfbCurrentDivergence (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) : ℝ :=
  ∑ i : Axis, (qfbCurrentTranslate V (-step i) i a - V i a)

/-- Forward adjoint rate `c_e^* = T_e c_-e`. -/
def qfbAdjointForwardRate (U : Rect) (i : Axis)
    (a : Environment × GridOffset U) : ℝ :=
  currentBackwardRate (jointTranslate U (step i) a).1 0 i

/-- Backward adjoint rate `c_-e^* = T_-e c_e`. -/
def qfbAdjointBackwardRate (U : Rect) (i : Axis)
    (a : Environment × GridOffset U) : ℝ :=
  currentForwardRate (jointTranslate U (-step i) a).1 0 i

/-- Drift of the signed forward jump sum. -/
def qfbForwardCompensator (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) : ℝ :=
  ∑ i : Axis,
    (currentForwardRate a.1 0 i * V i a -
      currentBackwardRate a.1 0 i * qfbCurrentTranslate V (-step i) i a)

/-- Drift of the signed jump sum in the time-reversed compensated formula. -/
def qfbBackwardCompensator (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) : ℝ :=
  ∑ i : Axis,
    (qfbAdjointForwardRate U i a * V i a -
      qfbAdjointBackwardRate U i a * qfbCurrentTranslate V (-step i) i a)

/-- The first exact adjoint-rate pairing, pointwise on the augmented state. -/
theorem qfb_forwardRate_add_adjointForwardRate (U : Rect) (i : Axis)
    (a : Environment × GridOffset U) :
    currentForwardRate a.1 0 i + qfbAdjointForwardRate U i a = 1 := by
  simp [qfbAdjointForwardRate, currentForwardRate, currentBackwardRate,
    jointTranslate, arrow_translate]
  ring

/-- The second exact adjoint-rate pairing, pointwise on the augmented state. -/
theorem qfb_backwardRate_add_adjointBackwardRate (U : Rect) (i : Axis)
    (a : Environment × GridOffset U) :
    currentBackwardRate a.1 0 i + qfbAdjointBackwardRate U i a = 1 := by
  simp [qfbAdjointBackwardRate, currentForwardRate, currentBackwardRate,
    jointTranslate, arrow_translate]
  ring

/-- The two compensated drift densities add to minus the backward divergence. -/
theorem qfb_compensators_add (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    qfbForwardCompensator U V a + qfbBackwardCompensator U V a =
      -qfbCurrentDivergence U V a := by
  unfold qfbForwardCompensator qfbBackwardCompensator qfbCurrentDivergence
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  have hf := qfb_forwardRate_add_adjointForwardRate U i a
  have hb := qfb_backwardRate_add_adjointBackwardRate U i a
  calc
    (currentForwardRate a.1 0 i * V i a -
          currentBackwardRate a.1 0 i * qfbCurrentTranslate V (-step i) i a) +
        (qfbAdjointForwardRate U i a * V i a -
          qfbAdjointBackwardRate U i a * qfbCurrentTranslate V (-step i) i a) =
      (currentForwardRate a.1 0 i + qfbAdjointForwardRate U i a) * V i a -
        (currentBackwardRate a.1 0 i + qfbAdjointBackwardRate U i a) *
          qfbCurrentTranslate V (-step i) i a := by ring
    _ = V i a - qfbCurrentTranslate V (-step i) i a := by rw [hf, hb]; ring
    _ = -(qfbCurrentTranslate V (-step i) i a - V i a) := by ring

/-- The signed value of one tiled jump, evaluated in its pre-jump state. -/
def qfbSignedJump {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) : Choice → ℝ
  | (i, true) => V i a
  | (i, false) => -qfbCurrentTranslate V (-step i) i a

/-- Signed current jumps through a prefix of the original outgoing skeleton. -/
def qfbSignedJumpSum (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ)
    (C : ℕ → Choice) : ℝ :=
  ∑ k ∈ Finset.range N, qfbSignedJump V (tiledSkeletonState U a start C k) (C k)

/-- Occupation of an arbitrary real observable on the actual clock/choice path. -/
def qfbCurrentOccupation (U : Rect)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ)
    (z : QuenchedSpace) : ℝ :=
  ∫ u, Φ (tiledClockSkeletonState U a start
    ((realizedJumpClock z.1).count u, z.2)) ∂(volume.restrict (Set.Ioc 0 T))

/-- The forward compensated residual at the random terminal count. -/
def qfbForwardResidual (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ)
    (z : QuenchedSpace) : ℝ :=
  qfbSignedJumpSum U V a start ((realizedJumpClock z.1).count T) z.2 -
    qfbCurrentOccupation U (qfbForwardCompensator U V) a start T z

/-- The backward endpoint residual after its jump sum has been identified with `-A_T`. -/
def qfbBackwardResidual (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ)
    (z : QuenchedSpace) : ℝ :=
  -qfbSignedJumpSum U V a start ((realizedJumpClock z.1).count T) z.2 -
    qfbCurrentOccupation U (qfbBackwardCompensator U V) a start T z

/-- Every real observable on the original path is integrable on a finite interval. -/
theorem integrableOn_qfbCurrentOccupand (U : Rect)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) {s t : ℝ} :
    IntegrableOn (fun u => Φ (tiledClockSkeletonState U a start
      ((realizedJumpClock z.1).count u, z.2))) (Set.Ioc s t) := by
  rcases a with ⟨ω, θ⟩
  exact integrableOn_realizedTiledSkeletonOccupation U ω θ start Φ z

/-- The terminal forward/backward identity on the unchanged augmented path. -/
theorem qfb_residuals_add (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ)
    (z : QuenchedSpace) :
    qfbForwardResidual U V a start T z + qfbBackwardResidual U V a start T z =
      qfbCurrentOccupation U (qfbCurrentDivergence U V) a start T z := by
  let μ := volume.restrict (Set.Ioc 0 T)
  let path : ℝ → Environment × GridOffset U := fun u =>
    tiledClockSkeletonState U a start ((realizedJumpClock z.1).count u, z.2)
  have hf : Integrable (fun u => qfbForwardCompensator U V (path u)) μ :=
    integrableOn_qfbCurrentOccupand U (qfbForwardCompensator U V) a start z
  have hb : Integrable (fun u => qfbBackwardCompensator U V (path u)) μ :=
    integrableOn_qfbCurrentOccupand U (qfbBackwardCompensator U V) a start z
  have hsum : (∫ u, (qfbForwardCompensator U V (path u) +
      qfbBackwardCompensator U V (path u)) ∂μ) =
      -∫ u, qfbCurrentDivergence U V (path u) ∂μ := by
    calc
      _ = ∫ u, -qfbCurrentDivergence U V (path u) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with u
        exact qfb_compensators_add U V (path u)
      _ = _ := integral_neg _
  unfold qfbForwardResidual qfbBackwardResidual qfbCurrentOccupation
  change qfbSignedJumpSum U V a start ((realizedJumpClock z.1).count T) z.2 -
      (∫ u, qfbForwardCompensator U V (path u) ∂μ) +
    (-qfbSignedJumpSum U V a start ((realizedJumpClock z.1).count T) z.2 -
      (∫ u, qfbBackwardCompensator U V (path u) ∂μ)) =
    ∫ u, qfbCurrentDivergence U V (path u) ∂μ
  calc
    _ = -((∫ u, qfbForwardCompensator U V (path u) ∂μ) +
        ∫ u, qfbBackwardCompensator U V (path u) ∂μ) := by ring
    _ = -(∫ u, (qfbForwardCompensator U V (path u) +
        qfbBackwardCompensator U V (path u)) ∂μ) := by rw [integral_add hf hb]
    _ = -(-∫ u, qfbCurrentDivergence U V (path u) ∂μ) := by rw [hsum]
    _ = _ := by ring

/-- Exact completed/unfinished holding decomposition of a path occupation. -/
theorem qfbCurrentOccupation_eq_holdingSum (U : Rect)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) {T : ℝ} (hT : 0 ≤ T) :
    qfbCurrentOccupation U Φ a start T z =
      (∑ k ∈ Finset.range ((realizedJumpClock z.1).count T),
        (realizedJumpClock z.1).holdingTime k •
          Φ (tiledSkeletonState U a start z.2 k)) +
      (T - (realizedJumpClock z.1).holdingStart ((realizedJumpClock z.1).count T)) •
        Φ (tiledSkeletonState U a start z.2 ((realizedJumpClock z.1).count T)) := by
  rcases a with ⟨ω, θ⟩
  exact integral_realizedTiledSkeletonOccupation_eq_holdingSum
    U ω θ start Φ z hT

/-- The forward residual retains its random jumps and its unfinished terminal drift. -/
theorem qfbForwardResidual_eq_holdingSum (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) {T : ℝ} (hT : 0 ≤ T) :
    qfbForwardResidual U V a start T z =
      (∑ k ∈ Finset.range ((realizedJumpClock z.1).count T),
        (qfbSignedJump V (tiledSkeletonState U a start z.2 k) (z.2 k) -
          (realizedJumpClock z.1).holdingTime k •
            qfbForwardCompensator U V (tiledSkeletonState U a start z.2 k))) -
      (T - (realizedJumpClock z.1).holdingStart ((realizedJumpClock z.1).count T)) •
        qfbForwardCompensator U V (tiledSkeletonState U a start z.2
          ((realizedJumpClock z.1).count T)) := by
  rw [qfbForwardResidual, qfbCurrentOccupation_eq_holdingSum U
    (qfbForwardCompensator U V) a start z hT, qfbSignedJumpSum,
    Finset.sum_sub_distrib]
  ring

/-- The literal tiled divergence current viewed as a current at the augmented origin. -/
def tiledArrowWeightedOriginCurrent (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Axis → (Environment × GridOffset U) → ℝ :=
  fun i a => tiledArrowWeightedSquare G U ν hν P i a 0

/-- Translation of the origin current is evaluation at the corresponding physical bond. -/
theorem qfbCurrentTranslate_tiledArrowWeightedOriginCurrent
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (z : Lattice)
    (a : Environment × GridOffset U) :
    qfbCurrentTranslate (tiledArrowWeightedOriginCurrent G U ν hν P) z i a =
      tiledArrowWeightedSquare G U ν hν P i a z := by
  unfold qfbCurrentTranslate tiledArrowWeightedOriginCurrent
  simpa only [sub_self] using
    (tiledArrowWeightedSquare_covariant G U ν hν P i z a z)

/-- The origin-current divergence is literally the existing tiled current density. -/
theorem qfbCurrentDivergence_tiledArrowWeightedOriginCurrent
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) :
    qfbCurrentDivergence U (tiledArrowWeightedOriginCurrent G U ν hν P) a =
      currentDivergenceData
        (fun i => tiledArrowWeightedSquare G U ν hν P i a) 0 := by
  unfold qfbCurrentDivergence currentDivergenceData
  rw [Fin.sum_univ_two, qfbCurrentTranslate_tiledArrowWeightedOriginCurrent,
    qfbCurrentTranslate_tiledArrowWeightedOriginCurrent]
  rfl

/-- Forward instantaneous quadratic-variation density of the signed current jumps. -/
def qfbForwardBracketDensity (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) : ℝ :=
  ∑ i : Axis,
    (currentForwardRate a.1 0 i * (V i a) ^ 2 +
      currentBackwardRate a.1 0 i * (qfbCurrentTranslate V (-step i) i a) ^ 2)

/-- Backward instantaneous quadratic-variation density in the reversed formula. -/
def qfbBackwardBracketDensity (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) : ℝ :=
  ∑ i : Axis,
    (qfbAdjointForwardRate U i a * (V i a) ^ 2 +
      qfbAdjointBackwardRate U i a * (qfbCurrentTranslate V (-step i) i a) ^ 2)

/-- Sum of the two unweighted current squares used in the source bracket bound. -/
def qfbCurrentEnergy (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) : ℝ :=
  ∑ i : Axis, ((V i a) ^ 2 + (qfbCurrentTranslate V (-step i) i a) ^ 2)

/-- The unweighted squared norm at the augmented origin. -/
def qfbCurrentSquaredNorm {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) : ℝ :=
  ∑ i : Axis, (V i a) ^ 2

/-- Forward bracket density is nonnegative, with no ellipticity assumption. -/
theorem qfbForwardBracketDensity_nonneg (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    0 ≤ qfbForwardBracketDensity U V a := by
  unfold qfbForwardBracketDensity
  apply Finset.sum_nonneg
  intro i _hi
  exact add_nonneg
    (mul_nonneg (currentRate_nonneg a.1 0 (i, true)) (sq_nonneg _))
    (mul_nonneg (currentRate_nonneg a.1 0 (i, false)) (sq_nonneg _))

/-- Backward bracket density is nonnegative because both adjoint rates are outgoing rates. -/
theorem qfbBackwardBracketDensity_nonneg (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    0 ≤ qfbBackwardBracketDensity U V a := by
  unfold qfbBackwardBracketDensity qfbAdjointForwardRate qfbAdjointBackwardRate
  apply Finset.sum_nonneg
  intro i _hi
  exact add_nonneg
    (mul_nonneg (currentRate_nonneg _ _ (i, false)) (sq_nonneg _))
    (mul_nonneg (currentRate_nonneg _ _ (i, true)) (sq_nonneg _))

/-- The forward bracket is bounded by the unweighted current energy. -/
theorem qfbForwardBracketDensity_le_energy (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    qfbForwardBracketDensity U V a ≤ qfbCurrentEnergy U V a := by
  unfold qfbForwardBracketDensity qfbCurrentEnergy
  apply Finset.sum_le_sum
  intro i _hi
  calc
    currentForwardRate a.1 0 i * (V i a) ^ 2 +
        currentBackwardRate a.1 0 i * (qfbCurrentTranslate V (-step i) i a) ^ 2 ≤
      1 * (V i a) ^ 2 + 1 * (qfbCurrentTranslate V (-step i) i a) ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_right (currentRate_le_one a.1 0 (i, true)) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (currentRate_le_one a.1 0 (i, false)) (sq_nonneg _))
    _ = (V i a) ^ 2 + (qfbCurrentTranslate V (-step i) i a) ^ 2 := by ring

/-- The backward bracket obeys the same bound before time reversal. -/
theorem qfbBackwardBracketDensity_le_energy (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    qfbBackwardBracketDensity U V a ≤ qfbCurrentEnergy U V a := by
  unfold qfbBackwardBracketDensity qfbCurrentEnergy qfbAdjointForwardRate
    qfbAdjointBackwardRate
  apply Finset.sum_le_sum
  intro i _hi
  calc
    currentBackwardRate (jointTranslate U (step i) a).1 0 i * (V i a) ^ 2 +
        currentForwardRate (jointTranslate U (-step i) a).1 0 i *
          (qfbCurrentTranslate V (-step i) i a) ^ 2 ≤
      1 * (V i a) ^ 2 + 1 * (qfbCurrentTranslate V (-step i) i a) ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_right (currentRate_le_one _ _ (i, false)) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (currentRate_le_one _ _ (i, true)) (sq_nonneg _))
    _ = (V i a) ^ 2 + (qfbCurrentTranslate V (-step i) i a) ^ 2 := by ring

/-- The two bracket densities together cost at most twice the current energy. -/
theorem qfb_bracketDensities_add_le_two_energy (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    qfbForwardBracketDensity U V a + qfbBackwardBracketDensity U V a ≤
      2 * qfbCurrentEnergy U V a := by
  have hf := qfbForwardBracketDensity_le_energy U V a
  have hb := qfbBackwardBracketDensity_le_energy U V a
  linarith

/-- The source `(qfb)` identity for the literal divergence current used in `hcur`. -/
theorem qfb_residuals_add_tiledQuenchedDivergenceCurrent
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ) (z : QuenchedSpace) :
    qfbForwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P) a start T z +
      qfbBackwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P) a start T z =
        tiledQuenchedDivergenceCurrentIntegral G U ν hν P a start T z := by
  rw [qfb_residuals_add]
  unfold qfbCurrentOccupation tiledQuenchedDivergenceCurrentIntegral
  apply integral_congr_ae
  filter_upwards [] with u
  exact qfbCurrentDivergence_tiledArrowWeightedOriginCurrent G U ν hν P _

/-- Integrability of the unweighted squared norm from componentwise `L²` hypotheses. -/
theorem integrable_qfbCurrentSquaredNorm {U : Rect}
    {μ : Measure (Environment × GridOffset U)}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Integrable (fun a => (V i a) ^ 2) μ) :
    Integrable (qfbCurrentSquaredNorm V) μ := by
  unfold qfbCurrentSquaredNorm
  exact integrable_finsetSum Finset.univ (fun i _hi => hV i)

/-- Backward translates of component squares are integrable by joint stationarity. -/
theorem integrable_qfbCurrentTranslate_sq (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Integrable (fun a => (V i a) ^ 2) (jointLaw D U)) (i : Axis) :
    Integrable (fun a => (qfbCurrentTranslate V (-step i) i a) ^ 2)
      (jointLaw D U) := by
  have h := ((measurePreserving_jointTranslate D U (-step i)).integrable_comp
      (hV i).aestronglyMeasurable).2 (hV i)
  exact h

/-- Integrability of the unweighted two-bond current energy. -/
theorem integrable_qfbCurrentEnergy (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Integrable (fun a => (V i a) ^ 2) (jointLaw D U)) :
    Integrable (qfbCurrentEnergy U V) (jointLaw D U) := by
  unfold qfbCurrentEnergy
  apply integrable_finsetSum
  intro i _hi
  exact (hV i).add (integrable_qfbCurrentTranslate_sq D U V hV i)

/-- Joint stationarity makes the unweighted energy exactly twice the origin second moment. -/
theorem integral_qfbCurrentEnergy (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Integrable (fun a => (V i a) ^ 2) (jointLaw D U)) :
    (∫ a, qfbCurrentEnergy U V a ∂jointLaw D U) =
      2 * ∫ a, qfbCurrentSquaredNorm V a ∂jointLaw D U := by
  have hback (i : Axis) :
      (∫ a, (qfbCurrentTranslate V (-step i) i a) ^ 2 ∂jointLaw D U) =
        ∫ a, (V i a) ^ 2 ∂jointLaw D U := by
    let e := jointTranslateEquiv D U (-step i)
    change (∫ a, (V i (e a)) ^ 2 ∂jointLaw D U) = _
    exact (measurePreserving_jointTranslate D U (-step i)).integral_comp'
      (fun a => (V i a) ^ 2)
  unfold qfbCurrentEnergy qfbCurrentSquaredNorm at *
  erw [integral_finsetSum Finset.univ (fun i _hi =>
    (hV i).add (integrable_qfbCurrentTranslate_sq D U V hV i))]
  calc
    (∑ i : Axis, ∫ a, ((V i a) ^ 2 +
        (qfbCurrentTranslate V (-step i) i a) ^ 2) ∂jointLaw D U) =
        ∑ i : Axis, ((∫ a, (V i a) ^ 2 ∂jointLaw D U) +
          ∫ a, (qfbCurrentTranslate V (-step i) i a) ^ 2 ∂jointLaw D U) := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact integral_add (hV i) (integrable_qfbCurrentTranslate_sq D U V hV i)
    _ = ∑ i : Axis, 2 * ∫ a, (V i a) ^ 2 ∂jointLaw D U := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [hback i]
      ring
    _ = 2 * ∑ i : Axis, ∫ a, (V i a) ^ 2 ∂jointLaw D U := by
      rw [Finset.mul_sum]
    _ = _ := by
      congr 1
      exact (integral_finsetSum Finset.univ (fun i _hi => hV i)).symm

/-- Joint measurability of a fixed translation of the augmented state. -/
theorem measurable_qfbJointTranslate (U : Rect) (z : Lattice) :
    Measurable (jointTranslate U z) := by
  exact (measurable_jointTranslate_uncurry U).comp (measurable_id.prodMk measurable_const)

/-- The forward adjoint rate is measurable. -/
theorem measurable_qfbAdjointForwardRate (U : Rect) (i : Axis) :
    Measurable (qfbAdjointForwardRate U i) := by
  exact ((measurable_currentBackwardRate 0 i).comp measurable_fst).comp
    (measurable_qfbJointTranslate U (step i))

/-- The backward adjoint rate is measurable. -/
theorem measurable_qfbAdjointBackwardRate (U : Rect) (i : Axis) :
    Measurable (qfbAdjointBackwardRate U i) := by
  exact ((measurable_currentForwardRate 0 i).comp measurable_fst).comp
    (measurable_qfbJointTranslate U (-step i))

/-- The forward bracket density is integrable whenever all current components are in `L²`. -/
theorem integrable_qfbForwardBracketDensity (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Integrable (fun a => (V i a) ^ 2) (jointLaw D U)) :
    Integrable (qfbForwardBracketDensity U V) (jointLaw D U) := by
  unfold qfbForwardBracketDensity
  apply integrable_finsetSum
  intro i _hi
  apply Integrable.add
  · apply (hV i).bdd_mul
      (((measurable_currentForwardRate 0 i).comp measurable_fst).aestronglyMeasurable)
    filter_upwards [] with a
    change ‖currentForwardRate a.1 0 i‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (currentForwardRate_nonneg a.1 0 i)]
    exact currentRate_le_one a.1 0 (i, true)
  · apply (integrable_qfbCurrentTranslate_sq D U V hV i).bdd_mul
      (((measurable_currentBackwardRate 0 i).comp measurable_fst).aestronglyMeasurable)
    filter_upwards [] with a
    change ‖currentBackwardRate a.1 0 i‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (currentBackwardRate_nonneg a.1 0 i)]
    exact currentRate_le_one a.1 0 (i, false)

/-- The backward bracket density is integrable from the same component hypotheses. -/
theorem integrable_qfbBackwardBracketDensity (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Integrable (fun a => (V i a) ^ 2) (jointLaw D U)) :
    Integrable (qfbBackwardBracketDensity U V) (jointLaw D U) := by
  unfold qfbBackwardBracketDensity
  apply integrable_finsetSum
  intro i _hi
  apply Integrable.add
  · apply (hV i).bdd_mul (measurable_qfbAdjointForwardRate U i).aestronglyMeasurable
    filter_upwards [] with a
    change ‖currentBackwardRate (jointTranslate U (step i) a).1 0 i‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (currentBackwardRate_nonneg _ _ i)]
    exact currentRate_le_one _ _ (i, false)
  · apply (integrable_qfbCurrentTranslate_sq D U V hV i).bdd_mul
      (measurable_qfbAdjointBackwardRate U i).aestronglyMeasurable
    filter_upwards [] with a
    change ‖currentForwardRate (jointTranslate U (-step i) a).1 0 i‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (currentForwardRate_nonneg _ _ i)]
    exact currentRate_le_one _ _ (i, true)

/-- Stationary expectation of the forward bracket is at most two current second moments. -/
theorem integral_qfbForwardBracketDensity_le (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Integrable (fun a => (V i a) ^ 2) (jointLaw D U)) :
    (∫ a, qfbForwardBracketDensity U V a ∂jointLaw D U) ≤
      2 * ∫ a, qfbCurrentSquaredNorm V a ∂jointLaw D U := by
  calc
    _ ≤ ∫ a, qfbCurrentEnergy U V a ∂jointLaw D U :=
      integral_mono (integrable_qfbForwardBracketDensity D U V hV)
        (integrable_qfbCurrentEnergy D U V hV) (qfbForwardBracketDensity_le_energy U V)
    _ = _ := integral_qfbCurrentEnergy D U V hV

/-- The reversed bracket has the same stationary expectation bound. -/
theorem integral_qfbBackwardBracketDensity_le (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Integrable (fun a => (V i a) ^ 2) (jointLaw D U)) :
    (∫ a, qfbBackwardBracketDensity U V a ∂jointLaw D U) ≤
      2 * ∫ a, qfbCurrentSquaredNorm V a ∂jointLaw D U := by
  calc
    _ ≤ ∫ a, qfbCurrentEnergy U V a ∂jointLaw D U :=
      integral_mono (integrable_qfbBackwardBracketDensity D U V hV)
        (integrable_qfbCurrentEnergy D U V hV) (qfbBackwardBracketDensity_le_energy U V)
    _ = _ := integral_qfbCurrentEnergy D U V hV

/-- The combined stationary bracket budget is at most four current second moments. -/
theorem integral_qfb_bracketDensities_add_le (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Integrable (fun a => (V i a) ^ 2) (jointLaw D U)) :
    (∫ a, (qfbForwardBracketDensity U V a + qfbBackwardBracketDensity U V a)
      ∂jointLaw D U) ≤ 4 * ∫ a, qfbCurrentSquaredNorm V a ∂jointLaw D U := by
  rw [integral_add (integrable_qfbForwardBracketDensity D U V hV)
    (integrable_qfbBackwardBracketDensity D U V hV)]
  have hf := integral_qfbForwardBracketDensity_le D U V hV
  have hb := integral_qfbBackwardBracketDensity_le D U V hV
  linarith

/-- Measurability of the forward bracket density for measurable current components. -/
theorem measurable_qfbForwardBracketDensity {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) :
    Measurable (qfbForwardBracketDensity U V) := by
  unfold qfbForwardBracketDensity
  apply Finset.measurable_sum
  intro i _hi
  apply Measurable.add
  · exact ((measurable_currentForwardRate 0 i).comp measurable_fst).mul
      ((hV i).pow_const (2 : ℕ))
  · exact ((measurable_currentBackwardRate 0 i).comp measurable_fst).mul
      (((hV i).comp (measurable_qfbJointTranslate U (-step i))).pow_const (2 : ℕ))

/-- Measurability of the reversed bracket density for measurable current components. -/
theorem measurable_qfbBackwardBracketDensity {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) :
    Measurable (qfbBackwardBracketDensity U V) := by
  unfold qfbBackwardBracketDensity
  apply Finset.measurable_sum
  intro i _hi
  apply Measurable.add
  · exact (measurable_qfbAdjointForwardRate U i).mul ((hV i).pow_const (2 : ℕ))
  · exact (measurable_qfbAdjointBackwardRate U i).mul
      (((hV i).comp (measurable_qfbJointTranslate U (-step i))).pow_const (2 : ℕ))

/-- Linear-horizon expected forward bracket bound on the actual augmented occupation.
The bounded-density premise is the initial bounded-current stage of the source argument. -/
theorem re_tiledAnnealedOccupation_qfbForwardBracket_le (D : StationaryModel)
    (U : Rect) (V : Axis → (Environment × GridOffset U) → ℝ)
    (hVm : ∀ i, Measurable (V i))
    (hV : ∀ i, Integrable (fun a => (V i a) ^ 2) (jointLaw D U))
    {B : ℝ} (hB : ∀ a, ‖(qfbForwardBracketDensity U V a : ℂ)‖ ≤ B)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (tiledAnnealedOccupation D U
      (fun a => (qfbForwardBracketDensity U V a : ℂ)) start T).re ≤
      2 * T * ∫ a, qfbCurrentSquaredNorm V a ∂jointLaw D U := by
  have hm : Measurable (fun a => (qfbForwardBracketDensity U V a : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_qfbForwardBracketDensity V hVm)
  have heq : (tiledAnnealedOccupation D U
      (fun a => (qfbForwardBracketDensity U V a : ℂ)) start T).re =
      T * ∫ a, qfbForwardBracketDensity U V a ∂jointLaw D U := by
    rw [tiledAnnealedOccupation_eq D U _ hm hB start T]
    simp [RCLike.real_smul_eq_coe_mul, integral_complex_ofReal, Complex.mul_re]
  rw [heq]
  calc
    T * (∫ a, qfbForwardBracketDensity U V a ∂jointLaw D U) ≤
        T * (2 * ∫ a, qfbCurrentSquaredNorm V a ∂jointLaw D U) :=
      mul_le_mul_of_nonneg_left (integral_qfbForwardBracketDensity_le D U V hV) hT
    _ = _ := by ring

/-- The same explicit linear-horizon bound for the reversed bracket occupation. -/
theorem re_tiledAnnealedOccupation_qfbBackwardBracket_le (D : StationaryModel)
    (U : Rect) (V : Axis → (Environment × GridOffset U) → ℝ)
    (hVm : ∀ i, Measurable (V i))
    (hV : ∀ i, Integrable (fun a => (V i a) ^ 2) (jointLaw D U))
    {B : ℝ} (hB : ∀ a, ‖(qfbBackwardBracketDensity U V a : ℂ)‖ ≤ B)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (tiledAnnealedOccupation D U
      (fun a => (qfbBackwardBracketDensity U V a : ℂ)) start T).re ≤
      2 * T * ∫ a, qfbCurrentSquaredNorm V a ∂jointLaw D U := by
  have hm : Measurable (fun a => (qfbBackwardBracketDensity U V a : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_qfbBackwardBracketDensity V hVm)
  have heq : (tiledAnnealedOccupation D U
      (fun a => (qfbBackwardBracketDensity U V a : ℂ)) start T).re =
      T * ∫ a, qfbBackwardBracketDensity U V a ∂jointLaw D U := by
    rw [tiledAnnealedOccupation_eq D U _ hm hB start T]
    simp [RCLike.real_smul_eq_coe_mul, integral_complex_ofReal, Complex.mul_re]
  rw [heq]
  calc
    T * (∫ a, qfbBackwardBracketDensity U V a ∂jointLaw D U) ≤
        T * (2 * ∫ a, qfbCurrentSquaredNorm V a ∂jointLaw D U) :=
      mul_le_mul_of_nonneg_left (integral_qfbBackwardBracketDensity_le D U V hV) hT
    _ = _ := by ring

/-- Fixed-bond arrow-weighted current components are square integrable on finite measures. -/
theorem integrable_tiledArrowWeightedOriginCurrent_sq
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) {μ : Measure (Environment × GridOffset U)}
    [IsFiniteMeasure μ] :
    Integrable (fun a => (tiledArrowWeightedOriginCurrent G U ν hν P i a) ^ 2) μ := by
  let A : ℝ := Classical.choose (exists_tiledMinimizingValue_bound G U ν hν P i 0)
  have hA (a : Environment × GridOffset U) :
      ‖tiledMinimizingValue G U ν hν P i a 0‖ ≤ A :=
    Classical.choose_spec (exists_tiledMinimizingValue_bound G U ν hν P i 0) a
  have hm : Measurable (fun a => tiledArrowWeightedOriginCurrent G U ν hν P i a) := by
    unfold tiledArrowWeightedOriginCurrent tiledArrowWeightedSquare
    exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      ((measurable_arrow i 0).comp measurable_fst)).mul
        ((measurable_tiledMinimizingValue_apply G U ν hν P i 0).pow_const (2 : ℕ))
  apply Integrable.of_bound (hm.pow_const (2 : ℕ)).aestronglyMeasurable ((A ^ 2) ^ 2)
  filter_upwards [] with a
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA a)
  have hsquare {y C : ℝ} (hy : ‖y‖ ≤ C) : y ^ 2 ≤ C ^ 2 := by
    have hC : 0 ≤ C := (norm_nonneg y).trans hy
    have hya : |y| ≤ C := by simpa only [Real.norm_eq_abs] using hy
    have hs := (sq_le_sq₀ (abs_nonneg y) hC).2 hya
    simpa only [sq_abs] using hs
  have harrow : ‖(arrow i a.1 0 : ℝ)‖ = 1 := by
    rcases arrow_pm i a.1 0 with h | h <;> simp [h]
  have hcurrent : ‖tiledArrowWeightedOriginCurrent G U ν hν P i a‖ ≤ A ^ 2 := by
    unfold tiledArrowWeightedOriginCurrent tiledArrowWeightedSquare
    rw [norm_mul, harrow, one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsquare (hA a)
  have hs := hsquare hcurrent
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg
    (tiledArrowWeightedOriginCurrent G U ν hν P i a))]
  exact hs

/-- The actual tiled forward bracket obeys the stationary second-moment bound. -/
theorem integral_qfbForwardBracketDensity_tiled_le (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, qfbForwardBracketDensity U (tiledArrowWeightedOriginCurrent G U ν hν P) a
      ∂jointLaw D U) ≤ 2 * ∫ a,
        qfbCurrentSquaredNorm (tiledArrowWeightedOriginCurrent G U ν hν P) a
        ∂jointLaw D U := by
  exact integral_qfbForwardBracketDensity_le D U
    (tiledArrowWeightedOriginCurrent G U ν hν P)
    (fun i => integrable_tiledArrowWeightedOriginCurrent_sq G U ν hν P i)

/-- The actual tiled reversed bracket obeys the same bound. -/
theorem integral_qfbBackwardBracketDensity_tiled_le (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, qfbBackwardBracketDensity U (tiledArrowWeightedOriginCurrent G U ν hν P) a
      ∂jointLaw D U) ≤ 2 * ∫ a,
        qfbCurrentSquaredNorm (tiledArrowWeightedOriginCurrent G U ν hν P) a
        ∂jointLaw D U := by
  exact integral_qfbBackwardBracketDensity_le D U
    (tiledArrowWeightedOriginCurrent G U ν hν P)
    (fun i => integrable_tiledArrowWeightedOriginCurrent_sq G U ν hν P i)

/-- Fixed-bond components of the literal tiled current have a uniform bound. -/
theorem exists_tiledArrowWeightedOriginCurrent_bound
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ‖tiledArrowWeightedOriginCurrent G U ν hν P i a‖ ≤ B := by
  obtain ⟨A, hA⟩ := exists_tiledMinimizingValue_bound G U ν hν P i 0
  have hsquare {y C : ℝ} (hy : ‖y‖ ≤ C) : y ^ 2 ≤ C ^ 2 := by
    have hC : 0 ≤ C := (norm_nonneg y).trans hy
    have hya : |y| ≤ C := by simpa only [Real.norm_eq_abs] using hy
    have hs := (sq_le_sq₀ (abs_nonneg y) hC).2 hya
    simpa only [sq_abs] using hs
  refine ⟨A ^ 2, sq_nonneg _, fun a => ?_⟩
  have harrow : ‖(arrow i a.1 0 : ℝ)‖ = 1 := by
    rcases arrow_pm i a.1 0 with h | h <;> simp [h]
  unfold tiledArrowWeightedOriginCurrent tiledArrowWeightedSquare
  rw [norm_mul, harrow, one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hsquare (hA a)

/-- Measurability of each fixed-bond component of the literal tiled current. -/
theorem measurable_tiledArrowWeightedOriginCurrent
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) :
    Measurable (tiledArrowWeightedOriginCurrent G U ν hν P i) := by
  unfold tiledArrowWeightedOriginCurrent tiledArrowWeightedSquare
  exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    ((measurable_arrow i 0).comp measurable_fst)).mul
      ((measurable_tiledMinimizingValue_apply G U ν hν P i 0).pow_const (2 : ℕ))

/-- A common uniform bound for both literal tiled qfb bracket densities. -/
theorem exists_qfbBracketDensity_tiled_bound
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∃ B : ℝ,
      (∀ a, ‖(qfbForwardBracketDensity U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a : ℂ)‖ ≤ B) ∧
      (∀ a, ‖(qfbBackwardBracketDensity U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a : ℂ)‖ ≤ B) := by
  let A : Axis → ℝ := fun i => Classical.choose
    (exists_tiledArrowWeightedOriginCurrent_bound G U ν hν P i)
  have hAcur (i : Axis) (a : Environment × GridOffset U) :
      ‖tiledArrowWeightedOriginCurrent G U ν hν P i a‖ ≤ A i :=
    (Classical.choose_spec (exists_tiledArrowWeightedOriginCurrent_bound G U ν hν P i)).2 a
  let B : ℝ := ∑ i : Axis, ((A i) ^ 2 + (A i) ^ 2)
  have hsquare {y C : ℝ} (hy : ‖y‖ ≤ C) : y ^ 2 ≤ C ^ 2 := by
    have hC : 0 ≤ C := (norm_nonneg y).trans hy
    have hya : |y| ≤ C := by simpa only [Real.norm_eq_abs] using hy
    have hs := (sq_le_sq₀ (abs_nonneg y) hC).2 hya
    simpa only [sq_abs] using hs
  have henergy (a : Environment × GridOffset U) :
      qfbCurrentEnergy U (tiledArrowWeightedOriginCurrent G U ν hν P) a ≤ B := by
    unfold qfbCurrentEnergy
    apply Finset.sum_le_sum
    intro i _hi
    exact add_le_add (hsquare (hAcur i a))
      (hsquare (hAcur i (jointTranslate U (-step i) a)))
  have hf (a : Environment × GridOffset U) :
      ‖qfbForwardBracketDensity U (tiledArrowWeightedOriginCurrent G U ν hν P) a‖ ≤ B := by
    calc
      _ = qfbForwardBracketDensity U (tiledArrowWeightedOriginCurrent G U ν hν P) a :=
        Real.norm_of_nonneg (qfbForwardBracketDensity_nonneg U _ a)
      _ ≤ qfbCurrentEnergy U (tiledArrowWeightedOriginCurrent G U ν hν P) a :=
        qfbForwardBracketDensity_le_energy U _ a
      _ ≤ B := henergy a
  have hb (a : Environment × GridOffset U) :
      ‖qfbBackwardBracketDensity U (tiledArrowWeightedOriginCurrent G U ν hν P) a‖ ≤ B := by
    calc
      _ = qfbBackwardBracketDensity U (tiledArrowWeightedOriginCurrent G U ν hν P) a :=
        Real.norm_of_nonneg (qfbBackwardBracketDensity_nonneg U _ a)
      _ ≤ qfbCurrentEnergy U (tiledArrowWeightedOriginCurrent G U ν hν P) a :=
        qfbBackwardBracketDensity_le_energy U _ a
      _ ≤ B := henergy a
  refine ⟨B, ?_, ?_⟩
  · intro a
    simpa only [Complex.norm_real] using hf a
  · intro a
    simpa only [Complex.norm_real] using hb a

/-- Fully instantiated linear-horizon forward bracket bound for the actual tiled current. -/
theorem re_tiledAnnealedOccupation_qfbForwardBracket_tiled_le (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (tiledAnnealedOccupation D U (fun a =>
      (qfbForwardBracketDensity U (tiledArrowWeightedOriginCurrent G U ν hν P) a : ℂ))
      start T).re ≤ 2 * T * ∫ a,
        qfbCurrentSquaredNorm (tiledArrowWeightedOriginCurrent G U ν hν P) a
        ∂jointLaw D U := by
  obtain ⟨B, hB, _hb⟩ := exists_qfbBracketDensity_tiled_bound G U ν hν P
  exact re_tiledAnnealedOccupation_qfbForwardBracket_le D U
    (tiledArrowWeightedOriginCurrent G U ν hν P)
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P)
    (fun i => integrable_tiledArrowWeightedOriginCurrent_sq G U ν hν P i) hB start hT

/-- Fully instantiated linear-horizon reversed bracket bound for the actual tiled current. -/
theorem re_tiledAnnealedOccupation_qfbBackwardBracket_tiled_le (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (tiledAnnealedOccupation D U (fun a =>
      (qfbBackwardBracketDensity U (tiledArrowWeightedOriginCurrent G U ν hν P) a : ℂ))
      start T).re ≤ 2 * T * ∫ a,
        qfbCurrentSquaredNorm (tiledArrowWeightedOriginCurrent G U ν hν P) a
        ∂jointLaw D U := by
  obtain ⟨B, _hf, hB⟩ := exists_qfbBracketDensity_tiled_bound G U ν hν P
  exact re_tiledAnnealedOccupation_qfbBackwardBracket_le D U
    (tiledArrowWeightedOriginCurrent G U ν hν P)
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P)
    (fun i => integrable_tiledArrowWeightedOriginCurrent_sq G U ν hν P i) hB start hT

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
