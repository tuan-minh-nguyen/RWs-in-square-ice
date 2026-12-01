import SquareIce.Analysis.O2DiscreteEighthMoment
import SquareIce.Analysis.O2DyadicPathMaximum
import SquareIce.Probability.TiledCorrectorForwardJumpCompensation

/-!
# Eighth powers of the actual completed-arrival current

We use the existing quenched martingale on the original clock/choice law.
The pointwise moment majorant is local in the pre-jump state. A uniform
bound on the current is used for integrability, not in that majorant.
Annealed occupation, stopping and adjoint transfer remain to be assembled.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments

open SquareIce SquareIce.InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid
open SquareIce.Analysis.O2DiscreteEighthMoment
open SquareIce.Analysis.O2DyadicPathMaximum

noncomputable section

/-- Sum of the four absolute incident current values. -/
def currentBudget {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) : ℝ :=
  ∑ i : Axis, (‖V i a‖ + ‖qfbCurrentTranslate V (-step i) i a‖)

theorem currentBudget_nonneg {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) : 0 ≤ currentBudget V a :=
  Finset.sum_nonneg (fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem norm_signedJump_le_currentBudget {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (c : Choice) :
    ‖qfbSignedJump V a c‖ ≤ currentBudget V a := by
  rcases c with ⟨i,b⟩
  have h : ‖V i a‖ + ‖qfbCurrentTranslate V (-step i) i a‖ ≤
      currentBudget V a := by
    unfold currentBudget
    exact Finset.single_le_sum
      (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
  cases b
  · simp only [qfbSignedJump,norm_neg]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans h
  · simp only [qfbSignedJump]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans h

theorem norm_forwardCompensator_le_currentBudget {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    ‖qfbForwardCompensator U V a‖ ≤ currentBudget V a := by
  unfold qfbForwardCompensator currentBudget
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hf : ‖currentForwardRate a.1 0 i‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (currentForwardRate_nonneg a.1 0 i)]
    exact currentRate_le_one a.1 0 (i,true)
  have hb : ‖currentBackwardRate a.1 0 i‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (currentBackwardRate_nonneg a.1 0 i)]
    exact currentRate_le_one a.1 0 (i,false)
  calc
    _ ≤ ‖currentForwardRate a.1 0 i*V i a‖ +
        ‖currentBackwardRate a.1 0 i*qfbCurrentTranslate V (-step i) i a‖ :=
      norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul,norm_mul]
      exact add_le_add
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (norm_nonneg (V i a)))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb
          (norm_nonneg (qfbCurrentTranslate V (-step i) i a)))

/-- The eighth moment of a completed innovation is dominated by a product
of an eighth power of the local current and a function of the new holding time.
There is no independence assumption in this pointwise inequality. -/
theorem rawInnovation_eight_le_localBudget {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (k : ℕ) :
    qfbRawCompletedInnovation V a start z k ^8 ≤
      (6+390625*(z.1 k)^8)*
        currentBudget V (tiledSkeletonState U a start z.2 k)^8 := by
  let b := tiledSkeletonState U a start z.2 k
  let B := currentBudget V b
  have hB : 0 ≤ B := currentBudget_nonneg V b
  have h : ‖qfbRawCompletedInnovation V a start z k‖ ≤ B + |z.1 k|*B := by
    unfold qfbRawCompletedInnovation
    calc
      _ ≤ ‖qfbSignedJump V b (z.2 k)‖ +
          ‖z.1 k*qfbForwardCompensator U V b‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul,Real.norm_eq_abs (z.1 k)]
        exact add_le_add (norm_signedJump_le_currentBudget V b _)
          (mul_le_mul_of_nonneg_left (norm_forwardCompensator_le_currentBudget V b)
            (abs_nonneg _))
  calc
    _ = ‖qfbRawCompletedInnovation V a start z k‖^8 := by
      rw [Real.norm_eq_abs,abs_pow_eight]
    _ ≤ (B+|z.1 k|*B)^8 := pow_le_pow_left₀ (norm_nonneg _) h _
    _ ≤ 6*B^8+390625*(|z.1 k|*B)^8 :=
      add_pow_eight_le _ _ hB (mul_nonneg (abs_nonneg _) hB)
    _ = _ := by rw [mul_pow,abs_pow_eight]; ring

/-- The actual rate-two gap belongs to L8 on the original product law. -/
theorem memLp_gap_eight (ω : Environment) (start : Lattice) (k : ℕ) :
    MemLp (fun z : QuenchedSpace => z.1 k) 8
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hid : MemLp id 8 (expMeasure (2 : ℝ)) := by
    apply (integrable_norm_rpow_iff (p := (8 : ℝ≥0∞))
      (by fun_prop : AEStronglyMeasurable (id : ℝ → ℝ) (expMeasure (2:ℝ)))
      (by norm_num) (by simp)).1
    have h := SquareIce.Probability.integrable_pow_expMeasure_of_pos (by norm_num : (0:ℝ)<2) 8
    have hp : (8:ℝ≥0∞).toReal = ((8:ℕ):ℝ) := by norm_num
    rw [hp]
    simpa only [id_eq,Real.norm_eq_abs,Real.rpow_natCast,abs_pow_eight] using h
  have hk := hid.comp_measurePreserving
    ((hasLaw_dynkinRateTwoGapLaw_apply k).measurePreserving (measurable_pi_apply k))
  change MemLp (fun z : QuenchedSpace => z.1 k) 8
    (dynkinRateTwoGapLaw.prod (skeletonLaw ω start))
  exact hk.comp_fst (skeletonLaw ω start)

/-- L8 membership of a bounded-current innovation, using the same gap
and choice laws as the audited L2 construction. -/
theorem memLp_rawInnovation_eight {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (k : ℕ) :
    MemLp (fun z => qfbRawCompletedInnovation V a start z k) 8
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  have hJm : StronglyMeasurable (fun z : QuenchedSpace =>
      qfbSkeletonJump V a start z.2 k) := by
    exact (stronglyMeasurable_qfbSkeletonJump V a start k).comp_measurable
      (measurable_snd.mono (completedJumpFiltration.le (k + 1)) le_rfl)
  have hqm : StronglyMeasurable (fun z : QuenchedSpace =>
      qfbSkeletonDrift V a start z.2 k) := by
    exact (stronglyMeasurable_qfbSkeletonDrift V a start k).comp_measurable
      (measurable_snd.mono (completedJumpFiltration.le (k + 1)) le_rfl)
  have hJ : MemLp (fun z : QuenchedSpace => qfbSkeletonJump V a start z.2 k) 8 P :=
    MemLp.of_bound hJm.aestronglyMeasurable B
      (ae_of_all _ (fun z => norm_qfbSkeletonJump_le V hB a start z.2 k))
  have hprod : MemLp (fun z : QuenchedSpace =>
      z.1 k * qfbSkeletonDrift V a start z.2 k) 8 P := by
    apply (memLp_gap_eight a.1 start k).of_le_mul (c := 4*B)
      (Measurable.mul (measurable_pi_apply k |>.comp measurable_fst)
        hqm.measurable |>.aestronglyMeasurable)
    filter_upwards with z
    calc
      ‖z.1 k*qfbSkeletonDrift V a start z.2 k‖ =
          ‖z.1 k‖*‖qfbSkeletonDrift V a start z.2 k‖ := norm_mul _ _
      _ ≤ ‖z.1 k‖*(4*B) := mul_le_mul_of_nonneg_left
        (norm_qfbForwardCompensator_le V hB _) (norm_nonneg _)
      _ = (4*B)*‖z.1 k‖ := mul_comm _ _
  exact hJ.sub hprod

theorem memLp_rawCompletedProcess_eight {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (N : ℕ) :
    MemLp (qfbRawCompletedProcess V a start N) 8
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  unfold qfbRawCompletedProcess
  apply memLp_finsetSum (Finset.range N) (p := 8)
  intro k hk
  exact memLp_rawInnovation_eight V hB a start k

/-- A direct client of the discrete martingale estimate on the original
completed-arrival filtration. The eighth-moment premise concerns only
the individual innovations, not the accumulated process. -/
theorem integral_rawCompletedProcess_eight_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ k, (∫ z, qfbRawCompletedInnovation V a start z k ^8
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤ K) (n : ℕ) :
    (∫ z, qfbRawCompletedProcess V a start n z ^8
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤ 4294967296*K*(n:ℝ)^4 := by
  apply terminal_eighth_moment_martingale
    (dynkinQuenchedClockSkeletonLaw a.1 start) completedJumpFiltration
    (qfbRawCompletedProcess V a start) (martingale_qfbRawCompletedProcess V hB a start)
    (memLp_rawCompletedProcess_eight V hB a start)
    (by intro z; simp [qfbRawCompletedProcess]) K hK
  intro k
  have he (z : QuenchedSpace) : qfbRawCompletedProcess V a start (k+1) z -
      qfbRawCompletedProcess V a start k z =
        qfbRawCompletedInnovation V a start z k := by
    simp only [qfbRawCompletedProcess,Finset.sum_range_succ]
    ring
  simpa only [he] using hbound k


/-- Absolute innovation bound before taking moments. This is also useful
on the event of an unusually large completed-arrival count. -/
theorem norm_rawInnovation_le_weightedBudget {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (k : ℕ) :
    ‖qfbRawCompletedInnovation V a start z k‖ ≤
      (1 + |z.1 k|) * currentBudget V
        (tiledSkeletonState U a start z.2 k) := by
  let b := tiledSkeletonState U a start z.2 k
  let B := currentBudget V b
  unfold qfbRawCompletedInnovation
  calc
    _ ≤ ‖qfbSignedJump V b (z.2 k)‖ +
        ‖z.1 k * qfbForwardCompensator U V b‖ := norm_sub_le _ _
    _ ≤ B + |z.1 k| * B := by
      rw [norm_mul, Real.norm_eq_abs (z.1 k)]
      exact add_le_add (norm_signedJump_le_currentBudget V b _)
        (mul_le_mul_of_nonneg_left (norm_forwardCompensator_le_currentBudget V b)
          (abs_nonneg _))
    _ = _ := by dsimp [B,b]; ring

/-- A deterministic completed prefix estimate. On the event that the
first N arrivals occur by t, the sum of the nonnegative gaps is at most t.
The bound is not a uniform quenched estimate on the local current. -/
theorem norm_rawCompletedProcess_le_count_add_time {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (N : ℕ) (t B : ℝ) (hB : 0 ≤ B)
    (hgap : ∀ k ∈ Finset.range N, 0 ≤ z.1 k)
    (htime : (∑ k ∈ Finset.range N, z.1 k) ≤ t)
    (hcurrent : ∀ k ∈ Finset.range N,
      currentBudget V (tiledSkeletonState U a start z.2 k) ≤ B) :
    ‖qfbRawCompletedProcess V a start N z‖ ≤ ((N : ℝ) + t) * B := by
  unfold qfbRawCompletedProcess
  calc
    _ ≤ ∑ k ∈ Finset.range N, ‖qfbRawCompletedInnovation V a start z k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, (1 + z.1 k) * B := by
      apply Finset.sum_le_sum
      intro k hk
      have h := norm_rawInnovation_le_weightedBudget V a start z k
      rw [abs_of_nonneg (hgap k hk)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hcurrent k hk)
        (by linarith only [hgap k hk]))
    _ = ((N : ℝ) + ∑ k ∈ Finset.range N, z.1 k) * B := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_left htime _) hB

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
