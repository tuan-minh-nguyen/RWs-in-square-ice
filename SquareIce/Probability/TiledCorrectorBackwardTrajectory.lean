/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorBackwardCompletedProcess

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Adjoint completed-jump trajectory for the backward current

The trajectory is built by Ionescu--Tulcea from the adjoint outgoing PMF and
its history-dependent next-choice kernel on the original augmented state.
The same independent rate-two clock and the same completed-prefix filtration
as in the forward construction are used.

The raw innovation at jump `k` is evaluated at the actual pre-jump augmented
state and at the original outgoing-choice coordinate. Its next-prefix form has
zero adjoint conditional mean and its second moment is the literal backward
bracket density at that prefix, divided by two. The finite choice reversal in
the preceding module supplies the path-space `(T-t)` correspondence; this file
does not assert a generic all-time reversal or real-time optional sampling.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Topology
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

/-- After a prefix through jump `k`, the adjoint kernel uses the literal
adjoint rates at the augmented pre-jump state for jump `k+1`. -/
noncomputable def qfbAdjointNextChoiceKernel (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    Kernel ((i : Iic k) → Choice) Choice :=
  Kernel.ofFunOfCountable (fun h =>
    (qfbAdjointChoicePMF U
      (tiledSkeletonState U a start (prefixChoices h) (k + 1))).toMeasure)

instance qfbAdjointNextChoiceKernel_isMarkov (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    IsMarkovKernel (qfbAdjointNextChoiceKernel U a start k) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure (qfbAdjointChoicePMF U
      (tiledSkeletonState U a start (prefixChoices h) (k + 1))).toMeasure
    infer_instance

/-- The adjoint outgoing-choice trajectory on the original augmented state. -/
noncomputable def qfbAdjointSkeletonLaw (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) : Measure (ℕ → Choice) :=
  Kernel.trajMeasure (qfbAdjointChoicePMF U (jointTranslate U start a)).toMeasure
    (qfbAdjointNextChoiceKernel U a start)

instance qfbAdjointSkeletonLaw_isProbability (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) :
    IsProbabilityMeasure (qfbAdjointSkeletonLaw U a start) := by
  unfold qfbAdjointSkeletonLaw
  infer_instance

/-- The independent rate-two clock and adjoint outgoing trajectory. -/
noncomputable def qfbAdjointClockSkeletonLaw (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) :
    Measure ((ℕ → ℝ) × (ℕ → Choice)) :=
  dynkinRateTwoGapLaw.prod (qfbAdjointSkeletonLaw U a start)

instance qfbAdjointClockSkeletonLaw_isProbability (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) :
    IsProbabilityMeasure (qfbAdjointClockSkeletonLaw U a start) := by
  unfold qfbAdjointClockSkeletonLaw
  infer_instance

/-- Joint law of the next independent holding time and adjoint choice after a
completed clock/choice prefix. -/
noncomputable def qfbAdjointCompletedNextKernel (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    Kernel (((i : Iic k) → ℝ) × ((i : Iic k) → Choice)) (ℝ × Choice) :=
  (Kernel.const _ (expMeasure (2 : ℝ))) ×ₖ
    (qfbAdjointNextChoiceKernel U a start k).prodMkLeft ((i : Iic k) → ℝ)

instance qfbAdjointCompletedNextKernel_isMarkov (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    IsMarkovKernel (qfbAdjointCompletedNextKernel U a start k) := by
  unfold qfbAdjointCompletedNextKernel
  infer_instance

/-- Conditional on both completed prefixes, the next clock gap and adjoint
choice have their explicit product law. -/
theorem condDistrib_qfbAdjointCompletedNext (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    condDistrib (completedJumpNext k) (completedJumpPrefix k)
        (qfbAdjointClockSkeletonLaw U a start) =ᵐ[
          (qfbAdjointClockSkeletonLaw U a start).map (completedJumpPrefix k)]
      qfbAdjointCompletedNextKernel U a start k := by
  have hnext : Measurable (completedJumpNext k) := by
    unfold completedJumpNext
    fun_prop
  apply condDistrib_ae_eq_of_measure_eq_compProd (completedJumpPrefix k) hnext.aemeasurable
  have hprefix : (qfbAdjointClockSkeletonLaw U a start).map (completedJumpPrefix k) =
      (dynkinRateTwoGapLaw.map (frestrictLe k)).prod
        ((qfbAdjointSkeletonLaw U a start).map (frestrictLe k)) := by
    unfold qfbAdjointClockSkeletonLaw completedJumpPrefix
    exact (Measure.map_prod_map dynkinRateTwoGapLaw (qfbAdjointSkeletonLaw U a start)
      (measurable_frestrictLe k) (measurable_frestrictLe k)).symm
  rw [hprefix]
  unfold qfbAdjointCompletedNextKernel
  rw [compProd_prod_kernel_eq_map_rearrange]
  rw [← map_gapPrefix_next_dynkin]
  have hskel : (qfbAdjointSkeletonLaw U a start).map (frestrictLe k) ⊗ₘ
      qfbAdjointNextChoiceKernel U a start k =
      (qfbAdjointSkeletonLaw U a start).map
        (fun C => (frestrictLe k C, C (k + 1))) := by
    unfold qfbAdjointSkeletonLaw
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  rw [hskel]
  rw [Measure.map_prod_map dynkinRateTwoGapLaw (qfbAdjointSkeletonLaw U a start)
    (by fun_prop) (by fun_prop)]
  rw [Measure.map_map (prodProdProdCommMeasurable _ _ _ _).symm.measurable
    (by fun_prop : Measurable (Prod.map
      (fun T : ℕ → ℝ => (frestrictLe k T, T (k + 1)))
      (fun C : ℕ → Choice => (frestrictLe k C, C (k + 1)))))]
  unfold completedJumpNext completedJumpPrefix qfbAdjointClockSkeletonLaw
  congr 1

/-- The raw backward innovation at jump `k`, on the actual clock/choice path. -/
def qfbBackwardRawInnovation (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : (ℕ → ℝ) × (ℕ → Choice)) (k : ℕ) : ℝ :=
  qfbBackwardCompletedInnovation U V (tiledSkeletonState U a start z.2 k)
    (z.1 k, z.2 k)

/-- The next backward innovation written using only the two completed prefixes
and the next holding/choice pair. -/
def qfbBackwardNextInnovation (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (q : (((i : Iic k) → ℝ) × ((i : Iic k) → Choice)) × (ℝ × Choice)) : ℝ :=
  qfbBackwardCompletedInnovation U V
    (tiledSkeletonState U a start (prefixChoices q.1.2) (k + 1)) q.2

/-- Evaluation of the next-prefix innovation on the actual trajectory. -/
theorem qfbBackwardNextInnovation_apply (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    qfbBackwardNextInnovation U V a start
      (completedJumpPrefix k z, completedJumpNext k z) =
      qfbBackwardRawInnovation U V a start z (k + 1) := by
  have hw : walkState start (prefixChoices (frestrictLe k z.2)) (k + 1) =
      walkState start z.2 (k + 1) := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    simp [prefixChoices, frestrictLe_apply, Nat.lt_succ_iff.mp hj]
  unfold qfbBackwardNextInnovation qfbBackwardRawInnovation
    completedJumpPrefix completedJumpNext tiledSkeletonState
  rw [hw]

/-- The next-prefix innovation is strongly measurable. Arbitrary current
values enter only through the countable finite choice prefix. -/
theorem stronglyMeasurable_qfbBackwardNextInnovation (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ} :
    StronglyMeasurable (qfbBackwardNextInnovation U V a start (k := k)) := by
  let b : ((i : Iic k) → Choice) → Environment × GridOffset U := fun h =>
    tiledSkeletonState U a start (prefixChoices h) (k + 1)
  let d : ((i : Iic k) → Choice) → ℝ := fun h => qfbBackwardCompensator U V (b h)
  have hJ : StronglyMeasurable (fun q :
      (((i : Iic k) → ℝ) × ((i : Iic k) → Choice)) × (ℝ × Choice) =>
      qfbSignedJump V (b q.1.2) q.2.2 - d q.1.2 / 2) := by
    exact ((measurable_of_countable (fun q : ((i : Iic k) → Choice) × Choice =>
      qfbSignedJump V (b q.1) q.2 - d q.1 / 2)).comp
        (by fun_prop : Measurable (fun q :
          (((i : Iic k) → ℝ) × ((i : Iic k) → Choice)) × (ℝ × Choice) =>
          (q.1.2, q.2.2)))).stronglyMeasurable
  have hd : Measurable (fun q :
      (((i : Iic k) → ℝ) × ((i : Iic k) → Choice)) × (ℝ × Choice) => d q.1.2) := by
    exact (measurable_of_countable d).comp (by fun_prop)
  have hh : Measurable (fun q :
      (((i : Iic k) → ℝ) × ((i : Iic k) → Choice)) × (ℝ × Choice) =>
      qfbCenteredHolding q.2.1) := by
    exact (measurable_const.sub measurable_id).comp (by fun_prop)
  exact hJ.add (hh.stronglyMeasurable.mul hd.stronglyMeasurable)

/-- The next-prefix mean is zero under the explicit adjoint product kernel. -/
theorem integral_qfbBackwardNextInnovation (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (p : ((i : Iic k) → ℝ) × ((i : Iic k) → Choice)) :
    (∫ y, qfbBackwardNextInnovation U V a start (p, y)
      ∂qfbAdjointCompletedNextKernel U a start k p) = 0 := by
  simp only [qfbBackwardNextInnovation]
  rw [qfbAdjointCompletedNextKernel, Kernel.prod_apply]
  simp only [Kernel.const_apply, Kernel.prodMkLeft_apply, qfbAdjointNextChoiceKernel]
  exact integral_qfbBackwardCompletedInnovation U V _

/-- The next-prefix conditional second moment is half the backward bracket at
the literal augmented pre-jump state. -/
theorem integral_qfbBackwardNextInnovation_sq (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (p : ((i : Iic k) → ℝ) × ((i : Iic k) → Choice)) :
    (∫ y, (qfbBackwardNextInnovation U V a start (p, y)) ^ 2
      ∂qfbAdjointCompletedNextKernel U a start k p) =
      qfbBackwardBracketDensity U V
        (tiledSkeletonState U a start (prefixChoices p.2) (k + 1)) / 2 := by
  simp only [qfbBackwardNextInnovation]
  rw [qfbAdjointCompletedNextKernel, Kernel.prod_apply]
  simp only [Kernel.const_apply, Kernel.prodMkLeft_apply, qfbAdjointNextChoiceKernel]
  exact integral_qfbBackwardCompletedInnovation_sq U V _

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Current measurability gives measurability of the backward compensator. -/
theorem measurable_qfbBackwardCompensator {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) :
    Measurable (qfbBackwardCompensator U V) := by
  unfold qfbBackwardCompensator
  apply Finset.measurable_sum
  intro i _hi
  exact (measurable_qfbAdjointForwardRate U i).mul (hV i) |>.sub
    ((measurable_qfbAdjointBackwardRate U i).mul
      ((hV i).comp (measurable_qfbJointTranslate U (-step i))))

/-- The signed current jump is jointly measurable in its augmented state and
finite outgoing choice when all current components are measurable. -/
theorem measurable_qfbSignedJump_uncurried {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) :
    Measurable (fun q : (Environment × GridOffset U) × Choice =>
      qfbSignedJump V q.1 q.2) := by
  apply measurable_from_prod_countable_left
  intro c
  rcases c with ⟨i, b⟩
  cases b
  · exact ((hV i).comp (measurable_qfbJointTranslate U (-step i))).neg
  · exact hV i

/-- A uniform current bound controls every signed jump by the same constant. -/
theorem norm_qfbSignedJump_le (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i a, |V i a| ≤ B) (a : Environment × GridOffset U) (c : Choice) :
    ‖qfbSignedJump V a c‖ ≤ B := by
  rcases c with ⟨i, b⟩
  cases b
  · simpa only [qfbSignedJump, qfbCurrentTranslate, norm_neg, Real.norm_eq_abs] using
      hB i (jointTranslate U (-step i) a)
  · simpa only [qfbSignedJump, Real.norm_eq_abs] using hB i a

/-- A uniform current bound controls the four-term backward compensator by
`4*B`; no cancellation or positivity of `B` is assumed in the proof. -/
theorem norm_qfbBackwardCompensator_le (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i a, |V i a| ≤ B) (a : Environment × GridOffset U) :
    ‖qfbBackwardCompensator U V a‖ ≤ 4 * B := by
  have hr (c : Choice) : ‖qfbAdjointRate U a c‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (qfbAdjointRate_nonneg U a c)]
    exact qfbAdjointRate_le_one U a c
  have hVB (i : Axis) (b : Environment × GridOffset U) : ‖V i b‖ ≤ B := by
    simpa only [Real.norm_eq_abs] using hB i b
  unfold qfbBackwardCompensator
  calc
    ‖∑ i : Axis, (qfbAdjointForwardRate U i a * V i a -
      qfbAdjointBackwardRate U i a * qfbCurrentTranslate V (-step i) i a)‖ ≤
      ∑ i : Axis, ‖qfbAdjointForwardRate U i a * V i a -
        qfbAdjointBackwardRate U i a * qfbCurrentTranslate V (-step i) i a‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Axis, (2 * B) := by
      apply Finset.sum_le_sum
      intro i _hi
      calc
        ‖qfbAdjointForwardRate U i a * V i a -
          qfbAdjointBackwardRate U i a * qfbCurrentTranslate V (-step i) i a‖ ≤
            ‖qfbAdjointForwardRate U i a * V i a‖ +
              ‖qfbAdjointBackwardRate U i a * qfbCurrentTranslate V (-step i) i a‖ :=
          norm_sub_le _ _
        _ = ‖qfbAdjointRate U a (i, true)‖ * ‖V i a‖ +
              ‖qfbAdjointRate U a (i, false)‖ *
                ‖qfbCurrentTranslate V (-step i) i a‖ := by rw [norm_mul, norm_mul]; rfl
        _ ≤ 1 * B + 1 * B := by
          have hVT : ‖qfbCurrentTranslate V (-step i) i a‖ ≤ B := by
            exact hVB i (jointTranslate U (-step i) a)
          apply add_le_add
          · exact mul_le_mul (hr (i, true)) (hVB i a) (norm_nonneg _) zero_le_one
          · exact mul_le_mul (hr (i, false)) hVT (norm_nonneg _) zero_le_one
        _ = 2 * B := by ring
    _ = 4 * B := by simp; ring

/-- The centered real holding coordinate is square integrable. -/
theorem memLp_qfbCenteredHolding :
    MemLp qfbCenteredHolding 2 (expMeasure (2 : ℝ)) := by
  refine (memLp_two_iff_integrable_sq_norm (f := qfbCenteredHolding)
    (measurable_const.sub measurable_id).aestronglyMeasurable).2 ?_
  simpa only [Real.norm_eq_abs, sq_abs] using integrable_qfbCenteredHolding_sq

/-- The raw backward innovation is strongly measurable on the actual product
clock/choice space. -/
theorem stronglyMeasurable_qfbBackwardRawInnovation (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (a : Environment × GridOffset U)
    (start : Lattice) (k : ℕ) :
    StronglyMeasurable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      qfbBackwardRawInnovation U V a start z k) := by
  have hstate : Measurable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      tiledSkeletonState U a start z.2 k) :=
    (measurable_tiledSkeletonProcess_at U a start k).comp measurable_snd
  have hchoice : Measurable (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have hholding : Measurable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      qfbCenteredHolding (z.1 k)) := by
    exact (measurable_const.sub measurable_id).comp
      ((measurable_pi_apply k).comp measurable_fst)
  exact (((measurable_qfbSignedJump_uncurried V hV).comp
      (hstate.prodMk hchoice)).sub
    (((measurable_qfbBackwardCompensator V hV).comp hstate).div_const 2)).add
    (hholding.mul ((measurable_qfbBackwardCompensator V hV).comp hstate)) |>.stronglyMeasurable

/-- Under a uniform current bound, every raw backward innovation is in `L²`
on the independent-clock/adjoint-trajectory law. -/
theorem memLp_qfbBackwardRawInnovation (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    MemLp (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      qfbBackwardRawInnovation U V a start z k) 2
      (qfbAdjointClockSkeletonLaw U a start) := by
  let P := qfbAdjointClockSkeletonLaw U a start
  let b : (ℕ → ℝ) × (ℕ → Choice) → Environment × GridOffset U := fun z =>
    tiledSkeletonState U a start z.2 k
  let J : (ℕ → ℝ) × (ℕ → Choice) → ℝ := fun z =>
    qfbSignedJump V (b z) (z.2 k) - qfbBackwardCompensator U V (b z) / 2
  let d : (ℕ → ℝ) × (ℕ → Choice) → ℝ := fun z => qfbBackwardCompensator U V (b z)
  have hstate : Measurable b :=
    (measurable_tiledSkeletonProcess_at U a start k).comp measurable_snd
  have hJmeas : StronglyMeasurable J :=
    (((measurable_qfbSignedJump_uncurried V hV).comp
      (hstate.prodMk ((measurable_pi_apply k).comp measurable_snd))).sub
      (((measurable_qfbBackwardCompensator V hV).comp hstate).div_const 2)).stronglyMeasurable
  have hJbound : ∀ z, ‖J z‖ ≤ 3 * B := by
    intro z
    calc
      ‖J z‖ ≤ ‖qfbSignedJump V (b z) (z.2 k)‖ +
          ‖qfbBackwardCompensator U V (b z) / 2‖ := norm_sub_le _ _
      _ ≤ B + (4 * B) / 2 := by
        apply add_le_add (norm_qfbSignedJump_le U V hB _ _)
        rw [norm_div, Real.norm_ofNat]
        exact div_le_div_of_nonneg_right (norm_qfbBackwardCompensator_le U V hB _)
          (by norm_num)
      _ = 3 * B := by ring
  have hJ : MemLp J 2 P := MemLp.of_bound hJmeas.aestronglyMeasurable (3 * B)
    (ae_of_all _ hJbound)
  have hbase : MemLp (fun T : ℕ → ℝ => qfbCenteredHolding (T k)) 2
      dynkinRateTwoGapLaw := by
    have h := memLp_qfbCenteredHolding.comp_measurePreserving
      ((hasLaw_dynkinRateTwoGapLaw_apply k).measurePreserving (measurable_pi_apply k))
    exact h
  have hH : MemLp (fun z : (ℕ → ℝ) × (ℕ → Choice) => qfbCenteredHolding (z.1 k)) 2 P := by
    change MemLp (fun z : (ℕ → ℝ) × (ℕ → Choice) => qfbCenteredHolding (z.1 k)) 2
      (dynkinRateTwoGapLaw.prod (qfbAdjointSkeletonLaw U a start))
    exact hbase.comp_fst _
  have hHd : MemLp (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      qfbCenteredHolding (z.1 k) * d z) 2 P := by
    apply hH.of_le_mul (c := 4 * B)
      (hH.1.mul (((measurable_qfbBackwardCompensator V hV).comp hstate).aestronglyMeasurable))
    filter_upwards with z
    change ‖qfbCenteredHolding (z.1 k) * d z‖ ≤ 4 * B * ‖qfbCenteredHolding (z.1 k)‖
    calc
      _ = ‖qfbCenteredHolding (z.1 k)‖ * ‖d z‖ := norm_mul _ _
      _ = ‖d z‖ * ‖qfbCenteredHolding (z.1 k)‖ := mul_comm _ _
      _ ≤ 4 * B * ‖qfbCenteredHolding (z.1 k)‖ :=
        mul_le_mul_of_nonneg_right (norm_qfbBackwardCompensator_le U V hB _)
          (norm_nonneg (qfbCenteredHolding (z.1 k)))
  change MemLp (fun z => J z + qfbCenteredHolding (z.1 k) * d z) 2 P
  exact hJ.add hHd

/-- Integrability of the raw innovation follows from its proved `L²` bound. -/
theorem integrable_qfbBackwardRawInnovation (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    Integrable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      qfbBackwardRawInnovation U V a start z k)
      (qfbAdjointClockSkeletonLaw U a start) :=
  (memLp_qfbBackwardRawInnovation U V hV hB a start k).integrable (by norm_num)

/-- Square integrability of the raw innovation, with no accumulated bound. -/
theorem integrable_qfbBackwardRawInnovation_sq (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    Integrable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      (qfbBackwardRawInnovation U V a start z k) ^ 2)
      (qfbAdjointClockSkeletonLaw U a start) :=
  (memLp_qfbBackwardRawInnovation U V hV hB a start k).integrable_sq

/-- The genuine completed-prefix conditional mean of the adjoint backward
innovation vanishes. -/
theorem condExp_qfbBackwardRawInnovation_succ (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    (qfbAdjointClockSkeletonLaw U a start)[
      fun z => qfbBackwardRawInnovation U V a start z (k + 1) |
        (Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE k (X := fun _ : ℕ => Choice))] =ᵐ[
      qfbAdjointClockSkeletonLaw U a start] 0 := by
  let P := qfbAdjointClockSkeletonLaw U a start
  let X := completedJumpPrefix k
  let Y := completedJumpNext k
  let H := qfbBackwardNextInnovation U V a start (k := k)
  have hXY (z : (ℕ → ℝ) × (ℕ → Choice)) : H (X z, Y z) =
      qfbBackwardRawInnovation U V a start z (k + 1) :=
    qfbBackwardNextInnovation_apply U V a start z
  have hfun : (fun z => qfbBackwardRawInnovation U V a start z (k + 1)) =
      (fun z => H (X z, Y z)) := funext (fun z => (hXY z).symm)
  have hfi : Integrable (fun z => H (X z, Y z)) P := by
    rw [← hfun]
    exact integrable_qfbBackwardRawInnovation U V hV hB a start (k + 1)
  have hX : Measurable X := by unfold X completedJumpPrefix; fun_prop
  have hY : Measurable Y := by unfold Y completedJumpNext; fun_prop
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := P) (X := X) (Y := Y) (f := H) hX hY.aemeasurable
    (stronglyMeasurable_qfbBackwardNextInnovation U V a start) hfi
  have hdist : condDistrib Y X P =ᵐ[P.map X] qfbAdjointCompletedNextKernel U a start k :=
    condDistrib_qfbAdjointCompletedNext U a start k
  have hdist' : ∀ᵐ z ∂P, condDistrib Y X P (X z) =
      qfbAdjointCompletedNextKernel U a start k (X z) := ae_of_ae_map hX.aemeasurable hdist
  rw [hfun, completedJumpPast_eq_comap_prefix]
  change P[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_qfbBackwardNextInnovation U V a start (X z)

/-- The genuine completed-prefix conditional second moment is the literal
backward bracket density at the augmented prefix state, divided by two. -/
theorem condExp_qfbBackwardRawInnovation_sq_succ (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    (qfbAdjointClockSkeletonLaw U a start)[
      fun z => (qfbBackwardRawInnovation U V a start z (k + 1)) ^ 2 |
        (Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE k (X := fun _ : ℕ => Choice))] =ᵐ[
      qfbAdjointClockSkeletonLaw U a start]
      fun z => qfbBackwardBracketDensity U V
        (tiledSkeletonState U a start (prefixChoices (completedJumpPrefix k z).2)
          (k + 1)) / 2 := by
  let P := qfbAdjointClockSkeletonLaw U a start
  let X := completedJumpPrefix k
  let Y := completedJumpNext k
  let H := fun q => (qfbBackwardNextInnovation U V a start (k := k) q) ^ 2
  have hXY (z : (ℕ → ℝ) × (ℕ → Choice)) : H (X z, Y z) =
      (qfbBackwardRawInnovation U V a start z (k + 1)) ^ 2 := by
    unfold H
    rw [qfbBackwardNextInnovation_apply]
  have hfun : (fun z => (qfbBackwardRawInnovation U V a start z (k + 1)) ^ 2) =
      (fun z => H (X z, Y z)) := funext (fun z => (hXY z).symm)
  have hfi : Integrable (fun z => H (X z, Y z)) P := by
    rw [← hfun]
    exact integrable_qfbBackwardRawInnovation_sq U V hV hB a start (k + 1)
  have hX : Measurable X := by unfold X completedJumpPrefix; fun_prop
  have hY : Measurable Y := by unfold Y completedJumpNext; fun_prop
  have hH : StronglyMeasurable H :=
    (stronglyMeasurable_qfbBackwardNextInnovation U V a start).pow 2
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := P) (X := X) (Y := Y) (f := H) hX hY.aemeasurable hH hfi
  have hdist : condDistrib Y X P =ᵐ[P.map X] qfbAdjointCompletedNextKernel U a start k :=
    condDistrib_qfbAdjointCompletedNext U a start k
  have hdist' : ∀ᵐ z ∂P, condDistrib Y X P (X z) =
      qfbAdjointCompletedNextKernel U a start k (X z) := ae_of_ae_map hX.aemeasurable hdist
  rw [hfun, completedJumpPast_eq_comap_prefix]
  change P[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
    fun z => qfbBackwardBracketDensity U V
      (tiledSkeletonState U a start (prefixChoices (X z).2) (k + 1)) / 2
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_qfbBackwardNextInnovation_sq U V a start (X z)

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- The `k`-th raw innovation expressed using only the completed prefix through
`k`. This supplies adaptation without measurability assumptions on `V`. -/
def qfbBackwardPrefixInnovation (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (p : ((i : Iic k) → ℝ) × ((i : Iic k) → Choice)) : ℝ :=
  qfbBackwardCompletedInnovation U V
    (tiledSkeletonState U a start (prefixChoices p.2) k)
    (p.1 ⟨k, by simp⟩, p.2 ⟨k, by simp⟩)

/-- The prefix form evaluates to the raw innovation on the actual trajectory. -/
theorem qfbBackwardPrefixInnovation_apply (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    qfbBackwardPrefixInnovation U V a start (completedJumpPrefix k z) =
      qfbBackwardRawInnovation U V a start z k := by
  have hw : walkState start (prefixChoices (frestrictLe k z.2)) k =
      walkState start z.2 k := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    simp [prefixChoices, frestrictLe_apply, Nat.le_of_lt hj]
  unfold qfbBackwardPrefixInnovation qfbBackwardRawInnovation
    completedJumpPrefix tiledSkeletonState
  rw [hw]
  simp [frestrictLe_apply]

/-- Strong measurability of the completed-prefix innovation. -/
theorem stronglyMeasurable_qfbBackwardPrefixInnovation (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ} :
    StronglyMeasurable (qfbBackwardPrefixInnovation U V a start (k := k)) := by
  let b : ((i : Iic k) → Choice) → Environment × GridOffset U := fun h =>
    tiledSkeletonState U a start (prefixChoices h) k
  let d : ((i : Iic k) → Choice) → ℝ := fun h => qfbBackwardCompensator U V (b h)
  have hJ : StronglyMeasurable (fun p : ((i : Iic k) → ℝ) × ((i : Iic k) → Choice) =>
      qfbSignedJump V (b p.2) (p.2 ⟨k, by simp⟩) - d p.2 / 2) := by
    exact ((measurable_of_countable (fun h : (i : Iic k) → Choice =>
      qfbSignedJump V (b h) (h ⟨k, by simp⟩) - d h / 2)).comp measurable_snd).stronglyMeasurable
  have hd : Measurable (fun p : ((i : Iic k) → ℝ) × ((i : Iic k) → Choice) => d p.2) :=
    (measurable_of_countable d).comp measurable_snd
  have hh : Measurable (fun p : ((i : Iic k) → ℝ) × ((i : Iic k) → Choice) =>
      qfbCenteredHolding (p.1 ⟨k, by simp⟩)) := by
    exact (measurable_const.sub measurable_id).comp
      ((measurable_pi_apply (⟨k, by simp⟩ : Iic k)).comp measurable_fst)
  exact hJ.add (hh.stronglyMeasurable.mul hd.stronglyMeasurable)

/-- The raw innovation is measurable for the completed clock/choice prefix at
its own jump index. -/
theorem stronglyMeasurable_qfbBackwardRawInnovation_product (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[(Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE k (X := fun _ : ℕ => Choice))]
      (fun z : (ℕ → ℝ) × (ℕ → Choice) => qfbBackwardRawInnovation U V a start z k) := by
  rw [completedJumpPast_eq_comap_prefix]
  have heq : (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      qfbBackwardRawInnovation U V a start z k) =
      (qfbBackwardPrefixInnovation U V a start (k := k)) ∘ completedJumpPrefix k := by
    funext z
    exact (qfbBackwardPrefixInnovation_apply U V a start z).symm
  rw [heq]
  exact (stronglyMeasurable_qfbBackwardPrefixInnovation U V a start).comp_measurable
    (Measurable.of_comap_le le_rfl)

/-- Prefix monotonicity for a raw innovation at an earlier completed jump. -/
theorem stronglyMeasurable_qfbBackwardRawInnovation_product_mono (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k j : ℕ} (hk : k ≤ j) :
    StronglyMeasurable[(Filtration.piLE j (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE j (X := fun _ : ℕ => Choice))]
      (fun z : (ℕ → ℝ) × (ℕ → Choice) => qfbBackwardRawInnovation U V a start z k) :=
  (stronglyMeasurable_qfbBackwardRawInnovation_product U V a start k).mono
    (completedJumpMeasurableSpace_prod_mono (Filtration.piLE.mono hk)
      (Filtration.piLE.mono hk))

/-- Cumulative completed backward innovations on the original clock/choice
path. This is the completed-jump process, not its deterministic-time sample. -/
def qfbBackwardRawProcess (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (n : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) : ℝ :=
  ∑ k ∈ Finset.range n, qfbBackwardRawInnovation U V a start z k

/-- The cumulative process is exactly the signed backward jump sum minus every
completed holding-time compensator. -/
theorem qfbBackwardRawProcess_eq_jumpSum_sub (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (n : ℕ)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    qfbBackwardRawProcess U V a start n z =
      qfbSignedJumpSum U V a start n z.2 -
        ∑ k ∈ Finset.range n, z.1 k * qfbBackwardCompensator U V
          (tiledSkeletonState U a start z.2 k) := by
  unfold qfbBackwardRawProcess qfbSignedJumpSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _hk
  exact qfbBackwardCompletedInnovation_eq_jump_sub U V _ _

/-- Adaptation of the cumulative completed backward process. -/
theorem adapted_qfbBackwardRawProcess (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    StronglyAdapted completedJumpFiltration (qfbBackwardRawProcess U V a start) := by
  intro n
  cases n with
  | zero =>
      change StronglyMeasurable[⊥] (qfbBackwardRawProcess U V a start 0)
      have hz : qfbBackwardRawProcess U V a start 0 = (fun _ => (0 : ℝ)) := by
        funext z
        rfl
      rw [hz]
      exact stronglyMeasurable_zero
  | succ j =>
      change StronglyMeasurable[(Filtration.piLE j (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE j (X := fun _ : ℕ => Choice))]
        (qfbBackwardRawProcess U V a start (j + 1))
      unfold qfbBackwardRawProcess
      rw [← Finset.sum_fn]
      exact stronglyMeasurable_sum (Finset.range (j + 1)) (fun k hk =>
        stronglyMeasurable_qfbBackwardRawInnovation_product_mono U V a start
          (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

/-- The cumulative process is integrable term by term under the uniform
current bound. -/
theorem integrable_qfbBackwardRawProcess (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (n : ℕ) :
    Integrable (qfbBackwardRawProcess U V a start n)
      (qfbAdjointClockSkeletonLaw U a start) := by
  unfold qfbBackwardRawProcess
  apply integrable_finsetSum
  intro k _hk
  exact integrable_qfbBackwardRawInnovation U V hV hB a start k

/-- The initial adjoint choice has the initial adjoint PMF. -/
theorem qfbAdjointSkeletonLaw_map_zero (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) :
    (qfbAdjointSkeletonLaw U a start).map (fun C => C 0) =
      (qfbAdjointChoicePMF U (jointTranslate U start a)).toMeasure := by
  have heval : (fun C : ℕ → Choice => C 0) =
      (fun h : (i : Iic 0) → Choice => h ⟨0, by simp⟩) ∘ frestrictLe 0 := rfl
  rw [heval, ← Measure.map_map (by fun_prop) (by fun_prop)]
  unfold qfbAdjointSkeletonLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id (μ := (qfbAdjointChoicePMF U (jointTranslate U start a)).toMeasure) using 1
  congr 1

/-- The first raw backward innovation has unconditional mean zero under the
initial adjoint outgoing law and independent rate-two holding time. -/
theorem integral_qfbBackwardRawInnovation_zero (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    (∫ z : (ℕ → ℝ) × (ℕ → Choice), qfbBackwardRawInnovation U V a start z 0
      ∂qfbAdjointClockSkeletonLaw U a start) = 0 := by
  let P := qfbAdjointClockSkeletonLaw U a start
  have heval : P.map (fun z : (ℕ → ℝ) × (ℕ → Choice) => (z.1 0, z.2 0)) =
      (expMeasure (2 : ℝ)).prod
        (qfbAdjointChoicePMF U (jointTranslate U start a)).toMeasure := by
    change (dynkinRateTwoGapLaw.prod (qfbAdjointSkeletonLaw U a start)).map
      (Prod.map (fun T : ℕ → ℝ => T 0) (fun C : ℕ → Choice => C 0)) = _
    rw [← Measure.map_prod_map dynkinRateTwoGapLaw (qfbAdjointSkeletonLaw U a start)
      (measurable_pi_apply 0) (measurable_pi_apply 0),
      (hasLaw_dynkinRateTwoGapLaw_apply 0).map_eq, qfbAdjointSkeletonLaw_map_zero]
  have hm : StronglyMeasurable (qfbBackwardCompletedInnovation U V (jointTranslate U start a)) := by
    unfold qfbBackwardCompletedInnovation
    apply StronglyMeasurable.add
    · exact ((measurable_of_countable (fun c : Choice =>
        qfbSignedJump V (jointTranslate U start a) c -
          qfbBackwardCompensator U V (jointTranslate U start a) / 2)).comp
          measurable_snd).stronglyMeasurable
    · exact (((measurable_const.sub measurable_id).comp measurable_fst).stronglyMeasurable).mul
        stronglyMeasurable_const
  change (∫ z : (ℕ → ℝ) × (ℕ → Choice),
    qfbBackwardCompletedInnovation U V (jointTranslate U start a) (z.1 0, z.2 0) ∂P) = 0
  rw [← integral_map (by fun_prop) hm.aestronglyMeasurable, heval]
  exact integral_qfbBackwardCompletedInnovation U V (jointTranslate U start a)

/-- **Adjoint completed-jump martingale for the backward current.** The theorem
uses the constructed outgoing trajectory and its completed filtration; it does
not redefine the terminal residual as a martingale or claim optional sampling. -/
theorem martingale_qfbBackwardRawProcess (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) :
    Martingale (qfbBackwardRawProcess U V a start) completedJumpFiltration
      (qfbAdjointClockSkeletonLaw U a start) := by
  apply martingale_nat (adapted_qfbBackwardRawProcess U V a start)
    (integrable_qfbBackwardRawProcess U V hV hB a start)
  intro n
  cases n with
  | zero =>
      change qfbBackwardRawProcess U V a start 0 =ᵐ[qfbAdjointClockSkeletonLaw U a start]
        (qfbAdjointClockSkeletonLaw U a start)[qfbBackwardRawProcess U V a start 1 | ⊥]
      rw [condExp_bot]
      simp only [qfbBackwardRawProcess, Finset.range_one, Finset.sum_singleton,
        integral_qfbBackwardRawInnovation_zero]
      exact EventuallyEq.rfl
  | succ k =>
      change qfbBackwardRawProcess U V a start (k + 1) =ᵐ[
        qfbAdjointClockSkeletonLaw U a start]
        (qfbAdjointClockSkeletonLaw U a start)[qfbBackwardRawProcess U V a start (k + 2) |
          (Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
            (Filtration.piLE k (X := fun _ : ℕ => Choice))]
      have hdecomp : qfbBackwardRawProcess U V a start (k + 2) =
          qfbBackwardRawProcess U V a start (k + 1) +
            (fun z => qfbBackwardRawInnovation U V a start z (k + 1)) := by
        funext z
        simp [qfbBackwardRawProcess, Finset.sum_range_succ]
      rw [hdecomp]
      have hcondM : (qfbAdjointClockSkeletonLaw U a start)[
          qfbBackwardRawProcess U V a start (k + 1) |
            (Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
              (Filtration.piLE k (X := fun _ : ℕ => Choice))] =
          qfbBackwardRawProcess U V a start (k + 1) := by
        exact condExp_of_stronglyMeasurable (completedJumpFiltration.le (k + 1))
          (adapted_qfbBackwardRawProcess U V a start (k + 1))
          (integrable_qfbBackwardRawProcess U V hV hB a start (k + 1))
      filter_upwards [condExp_add (integrable_qfbBackwardRawProcess U V hV hB a start (k + 1))
          (integrable_qfbBackwardRawInnovation U V hV hB a start (k + 1))
          ((Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
            (Filtration.piLE k (X := fun _ : ℕ => Choice))),
        condExp_qfbBackwardRawInnovation_succ U V hV hB a start k] with z hadd hzero
      rw [hadd, hcondM]
      simp only [Pi.add_apply, Pi.zero_apply] at hzero ⊢
      rw [hzero, add_zero]

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
