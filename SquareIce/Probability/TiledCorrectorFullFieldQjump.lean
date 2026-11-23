/-
Full-field fourth-jump reduction for the actual full-plane square-ice clock.

The jump of the corrected displacement is already the full minimizing-field
jump, up to the datum/gradient identification supplied by a cell construction:
`Δx + u(τ_{Δx}ω) - u(ω)`. We do not split it again into a unit jump and a
corrector-value jump. The four-choice envelope is stationary at every skeleton
time, giving `2t M₄(F)` and its paper-normalized consequences.

The remaining sharp input is explicit: bound `fullFieldFourthMoment` for the
environment-marginal corrector actually used by the process. The joint-offset
cell fourth energy in `TiledCorrectorQmomFourth` is a different object; no
equality is asserted. This is not `qip`, an FCLT, or corrector removal.
-/
import SquareIce.Probability.ActualTiledCorrectorQjump
import SquareIce.Probability.TiledCorrectorQmomFourth

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

set_option maxHeartbeats 800000

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- The full field associated with one possible directed jump of a real
corrector. Additive drift terms do not jump. -/
def fullFieldJump (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (c : Choice) : WithLp 2 (ℝ × ℝ) :=
  euclideanEmbed (spatialJump c) + u (translate (spatialJump c) ω) - u ω

/-- Finite four-choice envelope of the literal full-field fourth powers. -/
def fullFieldFourthEnvelope (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) : ℝ :=
  ∑ c : Choice, ‖fullFieldJump u ω c‖ ^ 4

/-- The full-field fourth moment used in the new `qjump` reduction. -/
noncomputable def fullFieldFourthMoment (D : StationaryModel)
    (u : Environment → WithLp 2 (ℝ × ℝ)) : ℝ :=
  ∫ ω, fullFieldFourthEnvelope u ω ∂D.π

lemma fullFieldFourthEnvelope_nonneg (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) : 0 ≤ fullFieldFourthEnvelope u ω := by
  unfold fullFieldFourthEnvelope
  positivity

lemma fullFieldFourthMoment_nonneg (D : StationaryModel)
    (u : Environment → WithLp 2 (ℝ × ℝ)) : 0 ≤ fullFieldFourthMoment D u := by
  exact integral_nonneg fun _ => fullFieldFourthEnvelope_nonneg u _

lemma measurable_fullFieldFourthEnvelope
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u) :
    Measurable (fullFieldFourthEnvelope u) := by
  unfold fullFieldFourthEnvelope
  apply Finset.measurable_sum
  intro c _hc
  have htrans : Measurable (fun ω => u (translate (spatialJump c) ω)) :=
    hu.comp (measurable_translate (spatialJump c))
  have hjump : Measurable (fun ω => fullFieldJump u ω c) :=
    (measurable_const.add htrans).sub hu
  exact hjump.norm.pow_const 4

lemma norm_fullFieldJump_le {u : Environment → WithLp 2 (ℝ × ℝ)}
    {B : ℝ} (_hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (c : Choice) :
    ‖fullFieldJump u ω c‖ ≤ 1 + 2 * B := by
  calc
    ‖fullFieldJump u ω c‖ ≤
        ‖euclideanEmbed (spatialJump c) + u (translate (spatialJump c) ω)‖ + ‖u ω‖ := by
      exact norm_sub_le _ _
    _ ≤ (‖euclideanEmbed (spatialJump c)‖ + ‖u (translate (spatialJump c) ω)‖) + B := by
      have hAdd := norm_add_le (euclideanEmbed (spatialJump c))
        (u (translate (spatialJump c) ω))
      have hu0 := hbound ω
      linarith
    _ ≤ 1 + (B + B) := by
      rw [norm_euclideanEmbed_spatialJump]
      nlinarith [hbound (translate (spatialJump c) ω)]
    _ = 1 + 2 * B := by ring

lemma fullFieldFourthEnvelope_le_of_bounded
    {u : Environment → WithLp 2 (ℝ × ℝ)}
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B) (ω : Environment) :
    fullFieldFourthEnvelope u ω ≤ 4 * (1 + 2 * B) ^ 4 := by
  unfold fullFieldFourthEnvelope
  calc
    (∑ c : Choice, ‖fullFieldJump u ω c‖ ^ 4) ≤
        ∑ _c : Choice, (1 + 2 * B) ^ 4 := by
      apply Finset.sum_le_sum
      intro c _hc
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fullFieldJump_le hB hbound ω c) 4
    _ = 4 * (1 + 2 * B) ^ 4 := by simp

lemma environmentSeen_succ_eq_translate (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) (k : ℕ) :
    environmentSeen ω start C (k + 1) =
      translate (spatialJump (C k)) (environmentSeen ω start C k) := by
  simp only [environmentSeen, walkState_succ, translate_translate]
  congr 1
  abel

lemma correctedSkeletonJump_eq_fullFieldJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    correctedSkeletonJump u ω start C k =
      fullFieldJump u (environmentSeen ω start C k) (C k) := by
  unfold correctedSkeletonJump correctorSkeletonJump fullFieldJump
  rw [environmentSeen_succ_eq_translate]
  abel

lemma correctedSkeletonJump_norm_four_le_envelope
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    ‖correctedSkeletonJump u ω start C k‖ ^ 4 ≤
      fullFieldFourthEnvelope u (environmentSeen ω start C k) := by
  rw [correctedSkeletonJump_eq_fullFieldJump]
  unfold fullFieldFourthEnvelope
  exact Finset.single_le_sum
    (fun c _hc => (by positivity : 0 ≤ ‖fullFieldJump u (environmentSeen ω start C k) c‖ ^ 4))
    (Finset.mem_univ (C k))

lemma correctedFourthJumpEnergy_le_fullFieldEnvelope
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (N : ℕ) (C : ℕ → Choice) :
    correctedFourthJumpEnergy u ω start (N, C) ≤
      ∑ k ∈ Finset.range N, fullFieldFourthEnvelope u (environmentSeen ω start C k) := by
  unfold correctedFourthJumpEnergy
  apply Finset.sum_le_sum
  intro k _hk
  exact correctedSkeletonJump_norm_four_le_envelope u ω start C k

lemma annealed_environmentSeen_fullFieldFourthEnvelope
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (start : Lattice) (k : ℕ) :
    (∫ ω, (∫ C, fullFieldFourthEnvelope u (environmentSeen ω start C k)
      ∂skeletonLaw ω start) ∂D.π) = fullFieldFourthMoment D u := by
  have hf : Measurable (fun ω => ((fullFieldFourthEnvelope u ω : ℝ) : ℂ)) :=
    (measurable_fullFieldFourthEnvelope hu).complex_ofReal
  have hfb : ∀ η, ‖((fullFieldFourthEnvelope u η : ℝ) : ℂ)‖ ≤ 4 * (1 + 2 * B) ^ 4 := by
    intro η
    rw [Complex.norm_real, Real.norm_of_nonneg (fullFieldFourthEnvelope_nonneg u η)]
    exact fullFieldFourthEnvelope_le_of_bounded hB hbound η
  have h := annealed_fullPlaneEnvironment_stationarity D start k hf hfb
  exact_mod_cast h

lemma integrable_environmentSeen_fullFieldFourthEnvelope
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    Integrable (fun C => fullFieldFourthEnvelope u (environmentSeen ω start C k))
      (skeletonLaw ω start) := by
  apply Integrable.of_bound
    ((measurable_fullFieldFourthEnvelope hu).comp
      (measurable_environmentSeen ω start k)).aestronglyMeasurable
    (4 * (1 + 2 * B) ^ 4)
  filter_upwards with C
  change ‖fullFieldFourthEnvelope u (environmentSeen ω start C k)‖ ≤ 4 * (1 + 2 * B) ^ 4
  rw [Real.norm_of_nonneg (fullFieldFourthEnvelope_nonneg u _)]
  exact fullFieldFourthEnvelope_le_of_bounded hB hbound _

/-- Fixed-count quenched fourth-jump moment on the original skeleton. -/
noncomputable def quenchedSkeletonCorrectedFourthJumpMoment
    (u : Environment → WithLp 2 (ℝ × ℝ)) (ω : Environment)
    (start : Lattice) (N : ℕ) : ℝ :=
  ∫ C, correctedFourthJumpEnergy u ω start (N, C) ∂skeletonLaw ω start

/-- Its annealing against the supplied stationary environment law. -/
noncomputable def annealedSkeletonCorrectedFourthJumpMoment
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ))
    (start : Lattice) (N : ℕ) : ℝ :=
  ∫ ω, quenchedSkeletonCorrectedFourthJumpMoment u ω start N ∂D.π

lemma measurable_correctedSkeletonJump_joint
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (start : Lattice) (k : ℕ) :
    Measurable (fun z : Environment × (ℕ → Choice) =>
      correctedSkeletonJump u z.1 start z.2 k) := by
  apply Measurable.add
  · exact (measurable_of_countable
      (fun c : Choice => euclideanEmbed (spatialJump c))).comp
      ((measurable_pi_apply k).comp measurable_snd)
  · exact (hu.comp (measurable_environmentSeen_joint start (k + 1))).sub
      (hu.comp (measurable_environmentSeen_joint start k))

lemma measurable_quenchedSkeletonCorrectedFourthJumpMoment
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (start : Lattice) (N : ℕ) :
    Measurable (fun ω => quenchedSkeletonCorrectedFourthJumpMoment u ω start N) := by
  unfold quenchedSkeletonCorrectedFourthJumpMoment
  have hf : Measurable (Function.uncurry (fun (ω : Environment) (C : ℕ → Choice) =>
      correctedFourthJumpEnergy u ω start (N, C))) := by
    unfold correctedFourthJumpEnergy
    simp only
    apply Finset.measurable_sum
    intro k _hk
    exact (measurable_correctedSkeletonJump_joint hu start k).norm.pow_const 4
  exact hf.stronglyMeasurable.integral_kernel_prod_right
    (κ := skeletonKernel start) |>.measurable

lemma quenchedSkeletonCorrectedFourthJumpMoment_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ)) (ω : Environment)
    (start : Lattice) (N : ℕ) :
    0 ≤ quenchedSkeletonCorrectedFourthJumpMoment u ω start N := by
  exact integral_nonneg fun C => correctedFourthJumpEnergy_nonneg u ω start (N, C)

lemma quenchedSkeletonCorrectedFourthJumpMoment_le_of_bounded
    {u : Environment → WithLp 2 (ℝ × ℝ)} (_hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (start : Lattice) (N : ℕ) :
    quenchedSkeletonCorrectedFourthJumpMoment u ω start N ≤
      4 * (1 + 2 * B) ^ 4 * (N : ℝ) := by
  have hpoint (C : ℕ → Choice) :
      correctedFourthJumpEnergy u ω start (N, C) ≤ 4 * (1 + 2 * B) ^ 4 * (N : ℝ) := by
    calc
      correctedFourthJumpEnergy u ω start (N, C) ≤
          ∑ k ∈ Finset.range N, fullFieldFourthEnvelope u (environmentSeen ω start C k) :=
        correctedFourthJumpEnergy_le_fullFieldEnvelope u ω start N C
      _ ≤ ∑ _k ∈ Finset.range N, 4 * (1 + 2 * B) ^ 4 := by
        apply Finset.sum_le_sum
        intro k _hk
        exact fullFieldFourthEnvelope_le_of_bounded hB hbound _
      _ = 4 * (1 + 2 * B) ^ 4 * (N : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  unfold quenchedSkeletonCorrectedFourthJumpMoment
  calc
    (∫ C, correctedFourthJumpEnergy u ω start (N, C) ∂skeletonLaw ω start) ≤
        ∫ _C : ℕ → Choice, 4 * (1 + 2 * B) ^ 4 * (N : ℝ) ∂skeletonLaw ω start := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun C => correctedFourthJumpEnergy_nonneg u ω start (N, C)
      · exact integrable_const _
      · exact ae_of_all _ hpoint
    _ = 4 * (1 + 2 * B) ^ 4 * (N : ℝ) := by simp

lemma integrable_quenchedSkeletonCorrectedFourthJumpMoment
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (start : Lattice) (N : ℕ) :
    Integrable (fun ω => quenchedSkeletonCorrectedFourthJumpMoment u ω start N) D.π := by
  apply Integrable.of_bound
    (measurable_quenchedSkeletonCorrectedFourthJumpMoment hu start N).aestronglyMeasurable
    (4 * (1 + 2 * B) ^ 4 * (N : ℝ))
  filter_upwards with ω
  rw [Real.norm_of_nonneg (quenchedSkeletonCorrectedFourthJumpMoment_nonneg u ω start N)]
  exact quenchedSkeletonCorrectedFourthJumpMoment_le_of_bounded hu hB hbound ω start N

lemma integrable_correctedFourthJumpEnergy_of_bounded
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (start : Lattice) (t : ℝ) :
    Integrable (fun q : ℕ × (ℕ → Choice) => correctedFourthJumpEnergy u ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
        (TorusWalk.timeCut_nonneg t)) := by
  let μ := jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
    (TorusWalk.timeCut_nonneg t)
  have hN : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ)) μ := by
    rw [show μ = jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
      (TorusWalk.timeCut_nonneg t) from rfl, jointClockSkeletonLaw]
    exact (integrable_nat_clock (TorusWalk.timeCut t)
      (TorusWalk.timeCut_nonneg t)).comp_fst (skeletonLaw ω start)
  have hdom : Integrable (fun q : ℕ × (ℕ → Choice) =>
      4 * (1 + 2 * B) ^ 4 * (q.1 : ℝ)) μ := hN.const_mul _
  apply hdom.mono' (measurable_correctedFourthJumpEnergy hu ω start).aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_of_nonneg (correctedFourthJumpEnergy_nonneg u ω start q)]
  calc
    correctedFourthJumpEnergy u ω start q ≤
        ∑ k ∈ Finset.range q.1, fullFieldFourthEnvelope u (environmentSeen ω start q.2 k) :=
      correctedFourthJumpEnergy_le_fullFieldEnvelope u ω start q.1 q.2
    _ ≤ ∑ _k ∈ Finset.range q.1, 4 * (1 + 2 * B) ^ 4 := by
      apply Finset.sum_le_sum
      intro k _hk
      exact fullFieldFourthEnvelope_le_of_bounded hB hbound _
    _ = 4 * (1 + 2 * B) ^ 4 * (q.1 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- **Exact fixed-skeleton full-field estimate**, with no corrector-value
triangle splitting. -/
theorem annealedSkeletonCorrectedFourthJumpMoment_le_fullField
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (start : Lattice) (N : ℕ) :
    annealedSkeletonCorrectedFourthJumpMoment D u start N ≤
      (N : ℝ) * fullFieldFourthMoment D u := by
  let Q : ℕ → Environment → ℝ := fun k ω =>
    ∫ C, fullFieldFourthEnvelope u (environmentSeen ω start C k) ∂skeletonLaw ω start
  have hQ_meas (k : ℕ) : Measurable (Q k) := by
    have hf : StronglyMeasurable (Function.uncurry
        (fun (ω : Environment) (C : ℕ → Choice) =>
          fullFieldFourthEnvelope u (environmentSeen ω start C k))) :=
      ((measurable_fullFieldFourthEnvelope hu).comp
        (measurable_environmentSeen_joint start k)).stronglyMeasurable
    exact hf.integral_kernel_prod_right (κ := skeletonKernel start) |>.measurable
  have hQ_int (k : ℕ) : Integrable (Q k) D.π := by
    apply Integrable.of_bound (hQ_meas k).aestronglyMeasurable (4 * (1 + 2 * B) ^ 4)
    filter_upwards with ω
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => fullFieldFourthEnvelope_nonneg u _)]
    calc
      (∫ C, fullFieldFourthEnvelope u (environmentSeen ω start C k) ∂skeletonLaw ω start) ≤
          ∫ _C : ℕ → Choice, 4 * (1 + 2 * B) ^ 4 ∂skeletonLaw ω start := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ fun _ => fullFieldFourthEnvelope_nonneg u _
        · exact integrable_const _
        · exact ae_of_all _ fun _ => fullFieldFourthEnvelope_le_of_bounded hB hbound _
      _ = 4 * (1 + 2 * B) ^ 4 := by simp
  have hQ_value (k : ℕ) : (∫ ω, Q k ω ∂D.π) = fullFieldFourthMoment D u := by
    exact annealed_environmentSeen_fullFieldFourthEnvelope D hu hB hbound start k
  have hpoint (ω : Environment) :
      quenchedSkeletonCorrectedFourthJumpMoment u ω start N ≤
        ∑ k ∈ Finset.range N, Q k ω := by
    unfold quenchedSkeletonCorrectedFourthJumpMoment
    calc
      (∫ C, correctedFourthJumpEnergy u ω start (N, C) ∂skeletonLaw ω start) ≤
          ∫ C, ∑ k ∈ Finset.range N,
            fullFieldFourthEnvelope u (environmentSeen ω start C k) ∂skeletonLaw ω start := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ fun C => correctedFourthJumpEnergy_nonneg u ω start (N, C)
        · apply integrable_finsetSum
          intro k _hk
          exact integrable_environmentSeen_fullFieldFourthEnvelope hu hB hbound ω start k
        · exact ae_of_all _ fun C => correctedFourthJumpEnergy_le_fullFieldEnvelope u ω start N C
      _ = ∑ k ∈ Finset.range N, Q k ω := by
        rw [integral_finsetSum]
        intro k _hk
        exact integrable_environmentSeen_fullFieldFourthEnvelope hu hB hbound ω start k
  unfold annealedSkeletonCorrectedFourthJumpMoment
  calc
    (∫ ω, quenchedSkeletonCorrectedFourthJumpMoment u ω start N ∂D.π) ≤
        ∫ ω, ∑ k ∈ Finset.range N, Q k ω ∂D.π := by
      apply integral_mono
      · exact integrable_quenchedSkeletonCorrectedFourthJumpMoment D hu hB hbound start N
      · apply integrable_finsetSum
        intro k _hk
        exact hQ_int k
      · exact hpoint
    _ = ∑ k ∈ Finset.range N, ∫ ω, Q k ω ∂D.π := by
      rw [integral_finsetSum]
      intro k _hk
      exact hQ_int k
    _ = ∑ _k ∈ Finset.range N, fullFieldFourthMoment D u := by
      apply Finset.sum_congr rfl
      intro k _hk
      exact hQ_value k
    _ = (N : ℝ) * fullFieldFourthMoment D u := by simp

end
end SquareIce.FullPlaneWalk


namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

lemma measurable_clockIntegrand_correctedFourthJump
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (start : Lattice) :
    Measurable (fun z : Environment × ℕ =>
      quenchedSkeletonCorrectedFourthJumpMoment u z.1 start z.2) := by
  exact measurable_from_prod_countable_left fun N =>
    measurable_quenchedSkeletonCorrectedFourthJumpMoment hu start N

lemma integrable_clockIntegrand_correctedFourthJump
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (start : Lattice) (t : ℝ) :
    Integrable (fun z : Environment × ℕ =>
      quenchedSkeletonCorrectedFourthJumpMoment u z.1 start z.2)
      (D.π.prod (Po(clockRate (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)))) := by
  let τ := TorusWalk.timeCut t
  have hτ : 0 ≤ τ := TorusWalk.timeCut_nonneg t
  have hclock : Integrable (fun N : ℕ => 4 * (1 + 2 * B) ^ 4 * (N : ℝ))
      (Po(clockRate τ hτ)) :=
    (integrable_nat_clock τ hτ).const_mul (4 * (1 + 2 * B) ^ 4)
  apply (hclock.comp_snd D.π).mono'
    (measurable_clockIntegrand_correctedFourthJump hu start).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg
    (quenchedSkeletonCorrectedFourthJumpMoment_nonneg u z.1 start z.2)]
  exact quenchedSkeletonCorrectedFourthJumpMoment_le_of_bounded
    hu hB hbound z.1 start z.2

lemma fullPlaneQuenchedCorrectedFourthJumpMoment_eq_fixedClockIntegral
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (start : Lattice) (t : ℝ) :
    fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t =
      ∫ N, quenchedSkeletonCorrectedFourthJumpMoment u ω start N
        ∂Po(clockRate (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)) := by
  unfold fullPlaneQuenchedCorrectedFourthJumpMoment
  rw [jointClockSkeletonLaw, integral_prod _
    (integrable_correctedFourthJumpEnergy_of_bounded hu hB hbound ω start t)]
  rfl

lemma fullPlaneAnnealedCorrectedFourthJumpMoment_eq_fixedClockIntegral
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D u start t =
      ∫ N, annealedSkeletonCorrectedFourthJumpMoment D u start N
        ∂Po(clockRate (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)) := by
  let μ := Po(clockRate (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t))
  let E : Environment × ℕ → ℝ := fun z =>
    quenchedSkeletonCorrectedFourthJumpMoment u z.1 start z.2
  have hE : Integrable E (D.π.prod μ) :=
    integrable_clockIntegrand_correctedFourthJump D hu hB hbound start t
  calc
    fullPlaneAnnealedCorrectedFourthJumpMoment D u start t =
        ∫ ω, ∫ N, E (ω, N) ∂μ ∂D.π := by
      unfold fullPlaneAnnealedCorrectedFourthJumpMoment
      apply integral_congr_ae
      filter_upwards with ω
      exact fullPlaneQuenchedCorrectedFourthJumpMoment_eq_fixedClockIntegral
        hu hB hbound ω start t
    _ = ∫ N, ∫ ω, E (ω, N) ∂D.π ∂μ := integral_integral_swap hE
    _ = ∫ N, annealedSkeletonCorrectedFourthJumpMoment D u start N ∂μ := rfl

/-- **Full-field fourth jumps on the original rate-two Poisson clock.** The
constant `2` is exactly the Poisson rate. No extra position/corrector splitting
constant is introduced. -/
theorem fullPlaneAnnealedCorrectedFourthJumpMoment_le_fullField
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D u start t ≤
      2 * TorusWalk.timeCut t * fullFieldFourthMoment D u := by
  let τ := TorusWalk.timeCut t
  have hτ : 0 ≤ τ := TorusWalk.timeCut_nonneg t
  let μ := Po(clockRate τ hτ)
  have hE := integrable_clockIntegrand_correctedFourthJump D hu hB hbound start t
  have hAnn : Integrable (fun N => annealedSkeletonCorrectedFourthJumpMoment D u start N) μ :=
    hE.integral_prod_right
  have hmajor : Integrable (fun N : ℕ => (N : ℝ) * fullFieldFourthMoment D u) μ := by
    have h := (integrable_nat_clock τ hτ).const_mul (fullFieldFourthMoment D u)
    apply h.congr
    filter_upwards with N
    ring
  calc
    fullPlaneAnnealedCorrectedFourthJumpMoment D u start t =
        ∫ N, annealedSkeletonCorrectedFourthJumpMoment D u start N ∂μ :=
      fullPlaneAnnealedCorrectedFourthJumpMoment_eq_fixedClockIntegral
        D hu hB hbound start t
    _ ≤ ∫ N : ℕ, (N : ℝ) * fullFieldFourthMoment D u ∂μ := by
      exact integral_mono hAnn hmajor fun N =>
        annealedSkeletonCorrectedFourthJumpMoment_le_fullField D hu hB hbound start N
    _ = 2 * TorusWalk.timeCut t * fullFieldFourthMoment D u := by
      have hfun : (fun N : ℕ => (N : ℝ) * fullFieldFourthMoment D u) =
          (fun N : ℕ => fullFieldFourthMoment D u * (N : ℝ)) := by
        funext N
        ring
      rw [hfun, integral_const_mul, show μ = Po(clockRate τ hτ) from rfl,
        integral_nat_clock τ hτ]
      dsimp [τ]
      ring

/-- Paper normalization. If the still-missing cell estimate supplies
`fullFieldFourthMoment D u ≤ C*r²*s̄⁸`, this yields the exact normalized
`qjump` error `2m*C*r²*s̄⁸/(T*s²)`. The normalization scale `s` and the cell
scale `s̄` are intentionally not identified here. -/
theorem normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_le_fullField
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (start : Lattice) {T s m : ℝ} (hT : 0 < T) (hs : 0 < s) (hm : 0 ≤ m) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D u start (T * m) /
        qpaperNormalization T s ^ 4 ≤
      2 * m * fullFieldFourthMoment D u / (T * s ^ 2) := by
  calc
    fullPlaneAnnealedCorrectedFourthJumpMoment D u start (T * m) /
        qpaperNormalization T s ^ 4 ≤
        (2 * TorusWalk.timeCut (T * m) * fullFieldFourthMoment D u) /
          qpaperNormalization T s ^ 4 := by
      exact div_le_div_of_nonneg_right
        (fullPlaneAnnealedCorrectedFourthJumpMoment_le_fullField D hu hB hbound start _)
        (by positivity)
    _ = (2 * (T * m) * fullFieldFourthMoment D u) / (T * s) ^ 2 := by
      rw [TorusWalk.timeCut_of_nonneg (mul_nonneg hT.le hm),
        qpaperNormalization_pow_four hT.le hs.le]
    _ = 2 * m * fullFieldFourthMoment D u / (T * s ^ 2) := by
      field_simp [ne_of_gt hT, ne_of_gt hs]

/-- Dyadic summability at `a_T = √(T*s)`. This is the precise missing moment
series for the full-field `qjump` step; the separate old skeleton and
corrector-value series are not needed. -/
theorem summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadic_fullField
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (start : Lattice) (s : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hmoment : Summable (fun n =>
      fullFieldFourthMoment D (U n) / ((2 : ℝ) ^ n * s n ^ 2))) :
    Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start ((2 : ℝ) ^ n * m) /
        qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4) := by
  have hmajor : Summable (fun n => 2 * m *
      (fullFieldFourthMoment D (U n) / ((2 : ℝ) ^ n * s n ^ 2))) :=
    hmoment.mul_left (2 * m)
  apply hmajor.of_nonneg_of_le
  · intro n
    exact div_nonneg (fullPlaneAnnealedCorrectedFourthJumpMoment_nonneg D (U n) start _)
      (by positivity)
  · intro n
    have hT : 0 < (2 : ℝ) ^ n := by positivity
    calc
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start ((2 : ℝ) ^ n * m) /
          qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4 ≤
          2 * m * fullFieldFourthMoment D (U n) / ((2 : ℝ) ^ n * s n ^ 2) :=
        normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_le_fullField
          D (hu n) (hB n) (hbound n) start hT (hs n) hm
      _ = 2 * m *
          (fullFieldFourthMoment D (U n) / ((2 : ℝ) ^ n * s n ^ 2)) := by ring

/-- Explicit scale form of the remaining dependency. The hypothesis
`hsharp` is the full-field part of `(qmom)`, not a theorem proved by this
reduction. Keeping `s` distinct from `sCell` avoids an unsupported comparison
between `s̄_{√T}` and the cell-scale `s̄_n`. -/
theorem summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadic_of_sharp
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (start : Lattice) (r sCell s : ℕ → ℝ) {K m : ℝ} (_hK : 0 ≤ K) (hm : 0 ≤ m)
    (hs : ∀ n, 0 < s n)
    (hsharp : ∀ n, fullFieldFourthMoment D (U n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hscale : Summable (fun n => r n ^ 2 * sCell n ^ 8 / ((2 : ℝ) ^ n * s n ^ 2))) :
    Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start ((2 : ℝ) ^ n * m) /
        qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4) := by
  have hmoment : Summable (fun n =>
      fullFieldFourthMoment D (U n) / ((2 : ℝ) ^ n * s n ^ 2)) := by
    have hmajor : Summable (fun n => K *
        (r n ^ 2 * sCell n ^ 8 / ((2 : ℝ) ^ n * s n ^ 2))) := hscale.mul_left K
    apply hmajor.of_nonneg_of_le
    · intro n
      exact div_nonneg (fullFieldFourthMoment_nonneg D (U n)) (by positivity)
    · intro n
      have hden : 0 < (2 : ℝ) ^ n * s n ^ 2 :=
        mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) (pow_pos (hs n) 2)
      calc
        fullFieldFourthMoment D (U n) / ((2 : ℝ) ^ n * s n ^ 2) ≤
            (K * r n ^ 2 * sCell n ^ 8) / ((2 : ℝ) ^ n * s n ^ 2) :=
          div_le_div_of_nonneg_right (hsharp n) hden.le
        _ = K * (r n ^ 2 * sCell n ^ 8 / ((2 : ℝ) ^ n * s n ^ 2)) := by ring
  exact summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadic_fullField
    D U B hu hB hbound start s hm hs hmoment

end
end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial

/-- The new estimate specialized to the literal unbanded environment-marginal
`tiledTrialVector`. The right side is still the process full-field moment, not
the distinct joint-offset cell moment. -/
theorem fullPlaneAnnealedTiledTrialCorrectedFourthJumpMoment_le_fullField
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D
      (tiledTrialVector D G U ν hν P Q) start t ≤
      2 * TorusWalk.timeCut t *
        fullFieldFourthMoment D (tiledTrialVector D G U ν hν P Q) := by
  let _ : Nonempty Environment := nonempty_of_isProbabilityMeasure D.π
  let BP := tiledPotentialJointBound G U ν hν P
  let BQ := tiledPotentialJointBound G U ν hν Q
  have hP := norm_environmentMarginalTrialValue_le D G U ν hν P (Classical.choice inferInstance)
  have hQ := norm_environmentMarginalTrialValue_le D G U ν hν Q (Classical.choice inferInstance)
  have hBP : 0 ≤ BP := (norm_nonneg _).trans hP
  have hBQ : 0 ≤ BQ := (norm_nonneg _).trans hQ
  exact fullPlaneAnnealedCorrectedFourthJumpMoment_le_fullField D
    (measurable_tiledTrialVector D G U ν hν P Q) (add_nonneg hBP hBQ)
    (norm_tiledTrialVector_le D G U ν hν P Q) start t

end
end SquareIce.FullPlaneWalk


namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- Original `(qjump)` scale form. The comparison `sCell² ≤ A*s²` is the only
additional normalization input, and is kept explicit because this file does
not prove the paper's `s̄_n ≍ s̄_{√T_n}` asymptotics. -/
theorem summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadic_of_sharp_of_comparable
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (start : Lattice) (r sCell s : ℕ → ℝ) {K A m : ℝ}
    (hK : 0 ≤ K) (_hA : 0 ≤ A) (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hsharp : ∀ n, fullFieldFourthMoment D (U n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hcompare : ∀ n, sCell n ^ 2 ≤ A * s n ^ 2)
    (hsummable : Summable (fun n => r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n)) :
    Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start ((2 : ℝ) ^ n * m) /
        qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4) := by
  have hscale : Summable (fun n =>
      r n ^ 2 * sCell n ^ 8 / ((2 : ℝ) ^ n * s n ^ 2)) := by
    have hmajor : Summable (fun n =>
        A * (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n)) := hsummable.mul_left A
    apply hmajor.of_nonneg_of_le
    · intro n
      exact div_nonneg (by positivity) (by positivity)
    · intro n
      have hT : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num : (0 : ℝ) < 2) _
      have hs2 : 0 < s n ^ 2 := pow_pos (hs n) 2
      have hbase : 0 ≤ r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n := by positivity
      have hdiv : sCell n ^ 2 / s n ^ 2 ≤ A := by
        exact (div_le_iff₀ hs2).2 (hcompare n)
      calc
        r n ^ 2 * sCell n ^ 8 / ((2 : ℝ) ^ n * s n ^ 2) =
            (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) * (sCell n ^ 2 / s n ^ 2) := by
          field_simp [ne_of_gt hT, ne_of_gt (hs n)]
        _ ≤ (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) * A :=
          mul_le_mul_of_nonneg_left hdiv hbase
        _ = A * (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by ring
  exact summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadic_of_sharp
    D U B hu hB hbound start r sCell s hK hm hs hsharp hscale

end
end SquareIce.FullPlaneWalk
