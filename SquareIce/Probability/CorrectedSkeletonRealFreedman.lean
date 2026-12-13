/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.BoundedFreedmanRunningMaximum
import SquareIce.Probability.TiledCorrectorSkeletonMartingale
import SquareIce.Probability.CompletedArrivalOptionalStopping
import SquareIce.Probability.GlobalUnfinishedJumpDeconditioning
import SquareIce.Analysis.MassiveResponse.ActualTiledAxisResidual

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Bounded-jump Freedman estimate for the real corrected skeleton

The outgoing square-ice skeleton has bounded corrected innovations, unlike the
completed-arrival process with its unbounded centred holding-time term.  This
module constructs the exact real conditional-variance bracket of one corrected
coordinate and applies the two-sided running-maximum Freedman inequality on the
actual history-dependent skeleton law.

The index is skeleton time, not continuous physical time.  No clock
subordination, spatial optional stopping, normalized bracket limit, changing-cell
statistics, tightness, FCLT or QIP is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedSkeletonRealFreedman

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.Probability.BoundedFreedman

/-- The real coordinate of the actual complex corrected outgoing skeleton. -/
def correctedSkeletonRealCoordinate (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : ℕ → (ℕ → Choice) → ℝ :=
  fun n C => (correctedSkeletonMartingale i F ω start C n).re

/-- Real projection preserves the genuine outgoing-skeleton martingale. -/
theorem martingale_correctedSkeletonRealCoordinate (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    Martingale (correctedSkeletonRealCoordinate i F ω start)
      correctedSkeletonFiltration (skeletonLaw ω start) := by
  have hM := martingale_correctedSkeleton i F ω start
  constructor
  · intro n
    exact Complex.continuous_re.comp_stronglyMeasurable
      (adapted_correctedSkeletonMartingale i F ω start n)
  · intro m n hmn
    have hc := Complex.reCLM.comp_condExp_comm (μ := skeletonLaw ω start)
      (m := correctedSkeletonFiltration m) (hM.integrable n)
    have hfun : (Complex.reCLM ∘ fun C => correctedSkeletonMartingale i F ω start C n) =
        correctedSkeletonRealCoordinate i F ω start n := rfl
    rw [hfun] at hc
    filter_upwards [hc, hM.condExp_ae_eq hmn] with C hC hCM
    simp only [Function.comp_apply] at hC
    rw [← hC, hCM]
    rfl

@[simp] theorem correctedSkeletonRealCoordinate_zero (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) :
    correctedSkeletonRealCoordinate i F ω start 0 C = 0 := by
  simp [correctedSkeletonRealCoordinate]

/-- Exact real second moment in the first outgoing increment, or in the next
outgoing increment after a revealed choice prefix. -/
noncomputable def correctedSkeletonRealBracketDensity (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : ℕ → (ℕ → Choice) → ℝ
  | 0, _ => ∫ C, (correctedSkeletonInnovation i F ω start C 0).re ^ 2
      ∂skeletonLaw ω start
  | a + 1, C => ∫ c, (nextCorrectedIncrement i F ω start (frestrictLe a C) c).re ^ 2
      ∂nextChoiceKernel ω start a (frestrictLe a C)

/-- The cumulative real predictable quadratic variation through skeleton time
`n`; its first summand pays for the initial jump. -/
noncomputable def correctedSkeletonRealCumulativeBracket (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) : (ℕ → Choice) → ℝ :=
  ∑ k ∈ Finset.range n, correctedSkeletonRealBracketDensity i F ω start k

lemma correctedSkeletonRealBracketDensity_nonneg (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ) (C : ℕ → Choice) :
    0 ≤ correctedSkeletonRealBracketDensity i F ω start k C := by
  cases k with
  | zero => exact integral_nonneg fun C => sq_nonneg _
  | succ a => exact integral_nonneg fun c => sq_nonneg _

lemma stronglyMeasurable_correctedSkeletonRealBracketDensity
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[correctedSkeletonFiltration k]
      (correctedSkeletonRealBracketDensity i F ω start k) := by
  cases k with
  | zero => exact stronglyMeasurable_const
  | succ a =>
      let g : ((j : ↥(Finset.Iic a)) → Choice) → ℝ := fun h => ∫ c,
        (nextCorrectedIncrement i F ω start h c).re ^ 2 ∂nextChoiceKernel ω start a h
      have hg : Measurable g := measurable_of_countable _
      change StronglyMeasurable[Filtration.piLE a] (fun C : ℕ → Choice => g (frestrictLe a C))
      rw [Filtration.piLE_eq_comap_frestrictLe]
      exact (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

/-- The bracket through `k+1` is already measurable at skeleton time `k`. -/
lemma stronglyMeasurable_predecessor_correctedSkeletonRealCumulativeBracket
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[correctedSkeletonFiltration k]
      (correctedSkeletonRealCumulativeBracket i F ω start (k + 1)) := by
  unfold correctedSkeletonRealCumulativeBracket
  apply Finset.stronglyMeasurable_sum
  intro j hj
  apply (stronglyMeasurable_correctedSkeletonRealBracketDensity
    i F ω start j).mono
  exact correctedSkeletonFiltration.mono
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

lemma correctedSkeletonRealCoordinate_succ_sub (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    correctedSkeletonRealCoordinate i F ω start (k + 1) C -
        correctedSkeletonRealCoordinate i F ω start k C =
      (correctedSkeletonInnovation i F ω start C k).re := by
  unfold correctedSkeletonRealCoordinate
  rw [correctedSkeletonMartingale_succ_eq_add_innovation]
  simp

/-- The conditional second moment of every real skeleton increment is exactly
its matching outgoing-kernel bracket density. -/
theorem condExp_sq_correctedSkeletonRealCoordinate_sub
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    (skeletonLaw ω start)[fun C =>
      (correctedSkeletonRealCoordinate i F ω start (k + 1) C -
        correctedSkeletonRealCoordinate i F ω start k C) ^ 2 |
      correctedSkeletonFiltration k] =ᵐ[skeletonLaw ω start]
      correctedSkeletonRealBracketDensity i F ω start k := by
  let P := skeletonLaw ω start
  cases k with
  | zero =>
      have hfun : (fun C : ℕ → Choice =>
          (correctedSkeletonRealCoordinate i F ω start 1 C -
            correctedSkeletonRealCoordinate i F ω start 0 C) ^ 2) =
          (fun C => (correctedSkeletonInnovation i F ω start C 0).re ^ 2) := by
        funext C
        rw [correctedSkeletonRealCoordinate_succ_sub]
      change P[_ | ⊥] =ᵐ[P] _
      rw [hfun, condExp_bot]
      filter_upwards with C
      simp [correctedSkeletonRealBracketDensity, P]
  | succ a =>
      let X : (ℕ → Choice) → ((j : ↥(Finset.Iic a)) → Choice) := fun C => frestrictLe a C
      let Y : (ℕ → Choice) → Choice := fun C => C (a + 1)
      let H : ((j : ↥(Finset.Iic a)) → Choice) × Choice → ℝ := fun q =>
        (nextCorrectedIncrement i F ω start q.1 q.2).re ^ 2
      have hpair (C : ℕ → Choice) : H (X C, Y C) =
          (correctedSkeletonRealCoordinate i F ω start (a + 2) C -
            correctedSkeletonRealCoordinate i F ω start (a + 1) C) ^ 2 := by
        change (nextCorrectedIncrement i F ω start (frestrictLe a C) (C (a + 1))).re ^ 2 = _
        rw [nextCorrectedIncrement_eq_correctedSkeletonInnovation,
          show a + 2 = (a + 1) + 1 by omega,
          correctedSkeletonRealCoordinate_succ_sub]
      have hX : Measurable X := measurable_frestrictLe a
      have hY : Measurable Y := measurable_pi_apply (a + 1)
      have hH : StronglyMeasurable H := (measurable_of_finite H).stronglyMeasurable
      have hbound (q : ((j : ↥(Finset.Iic a)) → Choice) × Choice) : ‖H q‖ ≤
          (completedJumpScalarBound F) ^ 2 := by
        have hnorm := norm_nextCorrectedIncrement_le' i F ω start q.1 q.2
        have habs : |(nextCorrectedIncrement i F ω start q.1 q.2).re| ≤
            completedJumpScalarBound F :=
          (Complex.abs_re_le_norm _).trans hnorm
        have hb : 0 ≤ completedJumpScalarBound F := by
          have hF : 0 ≤ F.bound :=
            (norm_nonneg (F.toFun (translate start ω))).trans (F.norm_le _)
          unfold completedJumpScalarBound
          linarith
        have hsq := (sq_le_sq₀ (abs_nonneg _) hb).mpr habs
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [sq_abs] using hsq
      have hHint : Integrable (fun C : ℕ → Choice => H (X C, Y C)) P := by
        apply Integrable.of_bound (hH.comp_measurable (hX.prodMk hY)).aestronglyMeasurable
          ((completedJumpScalarBound F) ^ 2)
        exact ae_of_all _ fun C => hbound (X C, Y C)
      have hcond := condExp_prod_ae_eq_integral_condDistrib
        (μ := P) (X := X) (Y := Y) (f := H) hX hY.aemeasurable hH hHint
      have hdist : condDistrib Y X P =ᵐ[P.map X] nextChoiceKernel ω start a := by
        exact condDistrib_skeletonLaw ω start a
      have hdist' : ∀ᵐ C ∂P, condDistrib Y X P (X C) = nextChoiceKernel ω start a (X C) :=
        ae_of_ae_map hX.aemeasurable hdist
      rw [show (fun C : ℕ → Choice =>
        (correctedSkeletonRealCoordinate i F ω start (a + 2) C -
          correctedSkeletonRealCoordinate i F ω start (a + 1) C) ^ 2) =
        (fun C => H (X C, Y C)) from funext (fun C => (hpair C).symm)]
      change P[_ | Filtration.piLE a] =ᵐ[P] _
      rw [Filtration.piLE_eq_comap_frestrictLe]
      filter_upwards [hcond, hdist'] with C hC hkC
      rw [hC, hkC]
      rfl

/-- **Actual real-coordinate Freedman bound on the outgoing square-ice
skeleton.**  The exceptional event controls all skeleton times `0,…,n` and is
gated by the literal terminal real predictable bracket.  The jump parameter is
the existing uniform corrected-innovation bound. -/
theorem measure_le_runningMax_abs_correctedSkeletonRealCoordinate_and_bracket_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
    (skeletonLaw ω start) {C : ℕ → Choice |
      t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |correctedSkeletonRealCoordinate i F ω start k C|) ∧
      correctedSkeletonRealCumulativeBracket i F ω start n C ≤ v} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2 /
        (2 * (v + completedJumpScalarBound F * t / 3))))) := by
  let M := correctedSkeletonRealCoordinate i F ω start
  let V := correctedSkeletonRealCumulativeBracket i F ω start
  let b := completedJumpScalarBound F
  have hF : 0 ≤ F.bound :=
    (norm_nonneg (F.toFun (translate start ω))).trans (F.norm_le _)
  have hb : 0 < b := by
    unfold b completedJumpScalarBound
    linarith
  have hM0 : ∀ C, M 0 C = 0 := by
    intro C
    exact correctedSkeletonRealCoordinate_zero i F ω start C
  have hV0 : ∀ C, V 0 C = 0 := by
    intro C
    simp [V, correctedSkeletonRealCumulativeBracket]
  have hsucc (k : ℕ) (C : ℕ → Choice) : V (k + 1) C = V k C +
      correctedSkeletonRealBracketDensity i F ω start k C := by
    simp [V, correctedSkeletonRealCumulativeBracket, Finset.sum_range_succ]
  have hVmono : ∀ k C, V k C ≤ V (k + 1) C := by
    intro k C
    rw [hsucc]
    exact le_add_of_nonneg_right (correctedSkeletonRealBracketDensity_nonneg
      i F ω start k C)
  have hVdom : ∀ k, (skeletonLaw ω start)[fun C =>
      (M (k + 1) C - M k C) ^ 2 | correctedSkeletonFiltration k] ≤ᵐ[skeletonLaw ω start]
      fun C => V (k + 1) C - V k C := by
    intro k
    filter_upwards [condExp_sq_correctedSkeletonRealCoordinate_sub
      i F ω start k] with C hC
    rw [hsucc]
    dsimp only [M] at hC ⊢
    simp only [add_sub_cancel_left]
    exact hC.le
  have hinc : ∀ k, k < n → ∀ C, |M (k + 1) C - M k C| ≤ b := by
    intro k _hk C
    dsimp only [M]
    rw [correctedSkeletonRealCoordinate_succ_sub]
    exact (Complex.abs_re_le_norm _).trans (by
      simpa only [b, completedJumpScalarBound] using
        (DeterministicTime.norm_correctedSkeletonInnovation_le_uniform
          i F ω start C k))
  change (skeletonLaw ω start) {C : ℕ → Choice |
    t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => |M k C|) ∧ V n C ≤ v} ≤
    ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * (v + b * t / 3)))))
  exact measure_le_runningMax_abs_and_le
    (martingale_correctedSkeletonRealCoordinate i F ω start) hM0
    (fun k => stronglyMeasurable_predecessor_correctedSkeletonRealCumulativeBracket
      i F ω start k) hV0 hVmono hVdom hb n hinc hv ht

/-- **Coordinate-unit tiled-cell specialization.**  For `i=0` or `i=1` this
is respectively the actual `e₁` or `e₂` coordinate associated to the literal
offset-marginal tiled corrector.  The stream component `s` is retained.  The
real bracket here is the one generated by this corrected process; it is not
identified with the separate augmented-environment bracket in
`TiledCorrectorCenteredSkeletonBracket`. -/
theorem measure_le_runningMax_abs_axisTiledCorrectedSkeletonRealCoordinate_and_bracket_le
    (D : StationaryModel) (G : StationaryCellTrial.FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (i : Axis) (s : ℝ)
    (ω : Environment) (start : Lattice) (n : ℕ) {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
    (skeletonLaw ω start) {C : ℕ → Choice |
      t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |correctedSkeletonRealCoordinate i
          (tiledTrialObservable D G U ν hν
            (StationaryCellTrial.ActualAxisResidual.axisDatum i s)) ω start k C|) ∧
      correctedSkeletonRealCumulativeBracket i
        (tiledTrialObservable D G U ν hν
          (StationaryCellTrial.ActualAxisResidual.axisDatum i s)) ω start n C ≤ v} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2 /
        (2 * (v + completedJumpScalarBound
          (tiledTrialObservable D G U ν hν
            (StationaryCellTrial.ActualAxisResidual.axisDatum i s)) * t / 3))))) := by
  exact measure_le_runningMax_abs_correctedSkeletonRealCoordinate_and_bracket_le
    i (tiledTrialObservable D G U ν hν
      (StationaryCellTrial.ActualAxisResidual.axisDatum i s)) ω start n hv ht

end

end SquareIce.FullPlaneWalk.CorrectedSkeletonRealFreedman
