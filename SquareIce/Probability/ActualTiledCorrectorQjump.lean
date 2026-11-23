/-
Paper-scale normalization of annealed fourth-jump moments for actual tiled
square-ice correctors.

The new probabilistic step is annealed stationarity at fixed skeleton count.
It replaces a uniform-band fourth power by the literal environment fourth
moment, then integrates the independent rate-two Poisson clock.  The actual
unbanded `tiledTrialVector` is a specialization.  No radial band is imposed.

The normalization `qpaperNormalization` is literally `a_T = sqrt (T*s)`.
Normalized decay and dyadic summability retain the actual fourth-moment input.
This is not the sharp `(qjump)` cell-edge `F` moment bound: the latter uses
`E<|F|^4>` rather than the corrector-value fourth moment below.  We do not
claim `qip`, a continuous-time corrected martingale, augmented-offset
quenched convergence, corrector removal, or the missing physical comparison.
The uniform bound is used only to justify real integrals and Fubini.
-/
import SquareIce.Probability.ActualTiledCorrectorDynkin
import SquareIce.Probability.FullPlaneIncrementStationarity

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

lemma annealed_environmentSeen_fourth
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ))
    (hu : Measurable u) {B : ℝ} (_hB : 0 ≤ B)
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (start : Lattice) (k : ℕ) :
    (∫ ω, (∫ C, ‖u (environmentSeen ω start C k)‖ ^ 4
      ∂skeletonLaw ω start) ∂D.π) = ∫ ω, ‖u ω‖ ^ 4 ∂D.π := by
  have hf : Measurable (fun ω => ((‖u ω‖ ^ 4 : ℝ) : ℂ)) :=
    (hu.norm.pow_const 4).complex_ofReal
  have hfb : ∀ η, ‖((‖u η‖ ^ 4 : ℝ) : ℂ)‖ ≤ B ^ 4 := by
    intro η
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound η) 4
  have h := annealed_fullPlaneEnvironment_stationarity D start k hf hfb
  exact_mod_cast h

end
end SquareIce.FullPlaneWalk


namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- Fourth moment of a real two-component environment observable. -/
noncomputable def environmentFourthMoment (D : StationaryModel)
    (u : Environment → WithLp 2 (ℝ × ℝ)) : ℝ :=
  ∫ ω, ‖u ω‖ ^ 4 ∂D.π

/-- Fixed-count quenched corrector fourth-jump moment on the actual skeleton. -/
noncomputable def quenchedSkeletonCorrectorFourthJumpMoment
    (u : Environment → WithLp 2 (ℝ × ℝ)) (ω : Environment)
    (start : Lattice) (N : ℕ) : ℝ :=
  ∫ C, correctorFourthJumpEnergy u ω start (N, C) ∂skeletonLaw ω start

/-- Its annealing against the supplied stationary environment law. -/
noncomputable def annealedSkeletonCorrectorFourthJumpMoment
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ))
    (start : Lattice) (N : ℕ) : ℝ :=
  ∫ ω, quenchedSkeletonCorrectorFourthJumpMoment u ω start N ∂D.π

lemma measurable_quenchedSkeletonCorrectorFourthJumpMoment
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (start : Lattice) (N : ℕ) :
    Measurable (fun ω => quenchedSkeletonCorrectorFourthJumpMoment u ω start N) := by
  unfold quenchedSkeletonCorrectorFourthJumpMoment
  have hf : Measurable (Function.uncurry (fun (ω : Environment) (C : ℕ → Choice) =>
      correctorFourthJumpEnergy u ω start (N, C))) := by
    unfold correctorFourthJumpEnergy
    simp only
    apply Finset.measurable_sum
    intro k _hk
    exact ((hu.comp (measurable_environmentSeen_joint start (k + 1))).sub
      (hu.comp (measurable_environmentSeen_joint start k))).norm.pow_const 4
  exact hf.stronglyMeasurable.integral_kernel_prod_right (κ := skeletonKernel start) |>.measurable

lemma quenchedSkeletonCorrectorFourthJumpMoment_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ)) (ω : Environment)
    (start : Lattice) (N : ℕ) :
    0 ≤ quenchedSkeletonCorrectorFourthJumpMoment u ω start N := by
  exact integral_nonneg fun C => correctorFourthJumpEnergy_nonneg u ω start (N, C)

lemma quenchedSkeletonCorrectorFourthJumpMoment_le_of_bounded
    {u : Environment → WithLp 2 (ℝ × ℝ)} (_hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (start : Lattice) (N : ℕ) :
    quenchedSkeletonCorrectorFourthJumpMoment u ω start N ≤
      16 * B ^ 4 * (N : ℝ) := by
  unfold quenchedSkeletonCorrectorFourthJumpMoment
  calc
    (∫ C, correctorFourthJumpEnergy u ω start (N, C) ∂skeletonLaw ω start) ≤
        ∫ _C : ℕ → Choice, 16 * B ^ 4 * (N : ℝ) ∂skeletonLaw ω start := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun C => correctorFourthJumpEnergy_nonneg u ω start (N, C)
      · exact integrable_const _
      · exact ae_of_all _ fun C =>
          correctorFourthJumpEnergy_le_of_bounded hB hbound ω start (N, C)
    _ = 16 * B ^ 4 * (N : ℝ) := by simp

lemma integrable_quenchedSkeletonCorrectorFourthJumpMoment
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (start : Lattice) (N : ℕ) :
    Integrable (fun ω => quenchedSkeletonCorrectorFourthJumpMoment u ω start N) D.π := by
  apply Integrable.of_bound
    (measurable_quenchedSkeletonCorrectorFourthJumpMoment hu start N).aestronglyMeasurable
    (16 * B ^ 4 * (N : ℝ))
  filter_upwards with ω
  rw [Real.norm_of_nonneg (quenchedSkeletonCorrectorFourthJumpMoment_nonneg u ω start N)]
  exact quenchedSkeletonCorrectorFourthJumpMoment_le_of_bounded hu hB hbound ω start N

lemma integrable_environmentSeen_fourth
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (_hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    Integrable (fun C => ‖u (environmentSeen ω start C k)‖ ^ 4)
      (skeletonLaw ω start) := by
  apply Integrable.of_bound
    ((hu.comp (measurable_environmentSeen ω start k)).norm.pow_const 4).aestronglyMeasurable
    (B ^ 4)
  filter_upwards with C
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hbound _) 4

lemma quenched_environmentSeen_fourth_norm_le
    {u : Environment → WithLp 2 (ℝ × ℝ)}
    {B : ℝ} (_hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    ‖∫ C, ‖u (environmentSeen ω start C k)‖ ^ 4 ∂skeletonLaw ω start‖ ≤ B ^ 4 := by
  have h := norm_integral_le_of_norm_le_const
    (μ := skeletonLaw ω start) (C := B ^ 4)
    (f := fun C => ‖u (environmentSeen ω start C k)‖ ^ 4)
    (ae_of_all _ fun C => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound _) 4)
  simpa [measureReal_def, measure_univ] using h

lemma measurable_quenched_environmentSeen_fourth
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (start : Lattice) (k : ℕ) :
    Measurable (fun ω => ∫ C, ‖u (environmentSeen ω start C k)‖ ^ 4
      ∂skeletonLaw ω start) := by
  have hf : StronglyMeasurable (Function.uncurry
      (fun (ω : Environment) (C : ℕ → Choice) =>
        ‖u (environmentSeen ω start C k)‖ ^ 4)) :=
    (hu.comp (measurable_environmentSeen_joint start k)).norm.pow_const 4 |>.stronglyMeasurable
  exact hf.integral_kernel_prod_right (κ := skeletonKernel start) |>.measurable

lemma integrable_quenched_environmentSeen_fourth
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (start : Lattice) (k : ℕ) :
    Integrable (fun ω => ∫ C, ‖u (environmentSeen ω start C k)‖ ^ 4
      ∂skeletonLaw ω start) D.π := by
  apply Integrable.of_bound
    (measurable_quenched_environmentSeen_fourth hu start k).aestronglyMeasurable (B ^ 4)
  filter_upwards with ω
  exact quenched_environmentSeen_fourth_norm_le hB hbound ω start k

lemma correctorFourthJumpEnergy_fixed_le
    (u : Environment → WithLp 2 (ℝ × ℝ)) (ω : Environment)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    correctorFourthJumpEnergy u ω start (N, C) ≤
      8 * ∑ k ∈ Finset.range N,
        (‖u (environmentSeen ω start C (k + 1))‖ ^ 4 +
          ‖u (environmentSeen ω start C k)‖ ^ 4) := by
  unfold correctorFourthJumpEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _hk
  simpa [correctorSkeletonJump, sub_eq_add_neg] using
    norm_add_pow_four_le_eight
      (u (environmentSeen ω start C (k + 1))) (-u (environmentSeen ω start C k))

/-- Exact annealed fixed-count estimate, using only the actual fourth moment,
not a pointwise upper bound in its right-hand side. -/
theorem annealedSkeletonCorrectorFourthJumpMoment_le
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (start : Lattice) (N : ℕ) :
    annealedSkeletonCorrectorFourthJumpMoment D u start N ≤
      16 * (N : ℝ) * environmentFourthMoment D u := by
  let Q : ℕ → Environment → ℝ := fun k ω =>
    ∫ C, ‖u (environmentSeen ω start C k)‖ ^ 4 ∂skeletonLaw ω start
  have hQ_int (k : ℕ) : Integrable (Q k) D.π :=
    integrable_quenched_environmentSeen_fourth D hu hB hbound start k
  have hQ_value (k : ℕ) : (∫ ω, Q k ω ∂D.π) = environmentFourthMoment D u := by
    exact annealed_environmentSeen_fourth D u hu hB hbound start k
  have hpoint (ω : Environment) :
      quenchedSkeletonCorrectorFourthJumpMoment u ω start N ≤
        8 * ∑ k ∈ Finset.range N, (Q (k + 1) ω + Q k ω) := by
    unfold quenchedSkeletonCorrectorFourthJumpMoment
    calc
      (∫ C, correctorFourthJumpEnergy u ω start (N, C) ∂skeletonLaw ω start) ≤
          ∫ C, 8 * ∑ k ∈ Finset.range N,
            (‖u (environmentSeen ω start C (k + 1))‖ ^ 4 +
              ‖u (environmentSeen ω start C k)‖ ^ 4) ∂skeletonLaw ω start := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ fun C => correctorFourthJumpEnergy_nonneg u ω start (N, C)
        · apply Integrable.const_mul
          apply integrable_finsetSum
          intro k _hk
          exact (integrable_environmentSeen_fourth hu hB hbound ω start (k + 1)).add
            (integrable_environmentSeen_fourth hu hB hbound ω start k)
        · exact ae_of_all _ fun C => correctorFourthJumpEnergy_fixed_le u ω start C N
      _ = 8 * ∑ k ∈ Finset.range N, (Q (k + 1) ω + Q k ω) := by
        rw [integral_const_mul, integral_finsetSum]
        · congr 1
          apply Finset.sum_congr rfl
          intro k _hk
          rw [integral_add]
          · exact (integrable_environmentSeen_fourth hu hB hbound ω start (k + 1))
          · exact (integrable_environmentSeen_fourth hu hB hbound ω start k)
        · intro k _hk
          exact (integrable_environmentSeen_fourth hu hB hbound ω start (k + 1)).add
            (integrable_environmentSeen_fourth hu hB hbound ω start k)
  unfold annealedSkeletonCorrectorFourthJumpMoment
  calc
    (∫ ω, quenchedSkeletonCorrectorFourthJumpMoment u ω start N ∂D.π) ≤
        ∫ ω, 8 * ∑ k ∈ Finset.range N, (Q (k + 1) ω + Q k ω) ∂D.π := by
      apply integral_mono
      · exact integrable_quenchedSkeletonCorrectorFourthJumpMoment D hu hB hbound start N
      · apply Integrable.const_mul
        apply integrable_finsetSum
        intro k _hk
        exact (hQ_int (k + 1)).add (hQ_int k)
      · exact hpoint
    _ = 8 * ∑ k ∈ Finset.range N,
        ((∫ ω, Q (k + 1) ω ∂D.π) + (∫ ω, Q k ω ∂D.π)) := by
      rw [integral_const_mul, integral_finsetSum]
      · congr 1
        apply Finset.sum_congr rfl
        intro k _hk
        rw [integral_add (hQ_int (k + 1)) (hQ_int k)]
      · intro k _hk
        exact (hQ_int (k + 1)).add (hQ_int k)
    _ = 8 * ∑ k ∈ Finset.range N,
        (environmentFourthMoment D u + environmentFourthMoment D u) := by
      congr 1
      apply Finset.sum_congr rfl
      intro k _hk
      rw [hQ_value (k + 1), hQ_value k]
    _ = 16 * (N : ℝ) * environmentFourthMoment D u := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end
end SquareIce.FullPlaneWalk


namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- Annealed corrector-only fourth-jump moment under the independent rate-two
Poisson clock, after integrating the literal quenched moment over `D.π`. -/
noncomputable def fullPlaneAnnealedCorrectorFourthJumpMoment
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ))
    (start : Lattice) (t : ℝ) : ℝ :=
  ∫ ω, fullPlaneQuenchedCorrectorFourthJumpMoment u ω start t ∂D.π

/-- Annealed fourth-jump moment of the actual corrected displacement. -/
noncomputable def fullPlaneAnnealedCorrectedFourthJumpMoment
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ))
    (start : Lattice) (t : ℝ) : ℝ :=
  ∫ ω, fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t ∂D.π

lemma environmentFourthMoment_nonneg (D : StationaryModel)
    (u : Environment → WithLp 2 (ℝ × ℝ)) : 0 ≤ environmentFourthMoment D u := by
  exact integral_nonneg fun _ => by positivity

lemma measurable_clockIntegrand_correctorFourthJump
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (start : Lattice) :
    Measurable (fun z : Environment × ℕ =>
      quenchedSkeletonCorrectorFourthJumpMoment u z.1 start z.2) := by
  exact measurable_from_prod_countable_left fun N =>
    measurable_quenchedSkeletonCorrectorFourthJumpMoment hu start N

lemma integrable_clockIntegrand_correctorFourthJump
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (start : Lattice) (t : ℝ) :
    Integrable (fun z : Environment × ℕ =>
      quenchedSkeletonCorrectorFourthJumpMoment u z.1 start z.2)
      (D.π.prod (Po(clockRate (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)))) := by
  let τ := TorusWalk.timeCut t
  have hτ : 0 ≤ τ := TorusWalk.timeCut_nonneg t
  have hclock : Integrable (fun N : ℕ => 16 * B ^ 4 * (N : ℝ))
      (Po(clockRate τ hτ)) :=
    (integrable_nat_clock τ hτ).const_mul (16 * B ^ 4)
  apply (hclock.comp_snd D.π).mono'
    (measurable_clockIntegrand_correctorFourthJump hu start).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (quenchedSkeletonCorrectorFourthJumpMoment_nonneg u z.1 start z.2)]
  exact quenchedSkeletonCorrectorFourthJumpMoment_le_of_bounded hu hB hbound z.1 start z.2

lemma fullPlaneQuenchedCorrectorFourthJumpMoment_eq_clockIntegral
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (start : Lattice) (t : ℝ) :
    fullPlaneQuenchedCorrectorFourthJumpMoment u ω start t =
      ∫ N, quenchedSkeletonCorrectorFourthJumpMoment u ω start N
        ∂Po(clockRate (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)) := by
  unfold fullPlaneQuenchedCorrectorFourthJumpMoment
  rw [jointClockSkeletonLaw, integral_prod _
    (integrable_correctorFourthJumpEnergy_of_bounded hu hB hbound ω start t)]
  rfl

lemma fullPlaneAnnealedCorrectorFourthJumpMoment_eq_clockIntegral
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedCorrectorFourthJumpMoment D u start t =
      ∫ N, annealedSkeletonCorrectorFourthJumpMoment D u start N
        ∂Po(clockRate (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)) := by
  let μ := Po(clockRate (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t))
  let E : Environment × ℕ → ℝ := fun z =>
    quenchedSkeletonCorrectorFourthJumpMoment u z.1 start z.2
  have hE : Integrable E (D.π.prod μ) :=
    integrable_clockIntegrand_correctorFourthJump D hu hB hbound start t
  calc
    fullPlaneAnnealedCorrectorFourthJumpMoment D u start t =
        ∫ ω, ∫ N, E (ω, N) ∂μ ∂D.π := by
      unfold fullPlaneAnnealedCorrectorFourthJumpMoment
      apply integral_congr_ae
      filter_upwards with ω
      exact fullPlaneQuenchedCorrectorFourthJumpMoment_eq_clockIntegral hu hB hbound ω start t
    _ = ∫ N, ∫ ω, E (ω, N) ∂D.π ∂μ := integral_integral_swap hE
    _ = ∫ N, annealedSkeletonCorrectorFourthJumpMoment D u start N ∂μ := rfl

lemma measurable_fullPlaneQuenchedCorrectorFourthJumpMoment
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (start : Lattice) (t : ℝ) :
    Measurable (fun ω => fullPlaneQuenchedCorrectorFourthJumpMoment u ω start t) := by
  let μ := Po(clockRate (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t))
  have hE := measurable_clockIntegrand_correctorFourthJump hu start
  rw [show (fun ω => fullPlaneQuenchedCorrectorFourthJumpMoment u ω start t) =
      (fun ω => ∫ N, quenchedSkeletonCorrectorFourthJumpMoment u ω start N ∂μ) from by
    funext ω
    exact fullPlaneQuenchedCorrectorFourthJumpMoment_eq_clockIntegral hu hB hbound ω start t]
  exact hE.stronglyMeasurable.integral_prod_right'.measurable

lemma fullPlaneQuenchedCorrectorFourthJumpMoment_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ)) (ω : Environment)
    (start : Lattice) (t : ℝ) :
    0 ≤ fullPlaneQuenchedCorrectorFourthJumpMoment u ω start t := by
  exact integral_nonneg fun q => correctorFourthJumpEnergy_nonneg u ω start q

lemma integrable_fullPlaneQuenchedCorrectorFourthJumpMoment
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (start : Lattice) (t : ℝ) :
    Integrable (fun ω => fullPlaneQuenchedCorrectorFourthJumpMoment u ω start t) D.π := by
  apply Integrable.of_bound
    (measurable_fullPlaneQuenchedCorrectorFourthJumpMoment hu hB hbound start t).aestronglyMeasurable
    (32 * B ^ 4 * TorusWalk.timeCut t)
  filter_upwards with ω
  rw [Real.norm_of_nonneg (fullPlaneQuenchedCorrectorFourthJumpMoment_nonneg u ω start t)]
  exact fullPlaneQuenchedCorrectorFourthJumpMoment_le_of_bounded hu hB hbound ω start t

/-- **Annealed fourth-moment bound on the original clock and skeleton.**
The final right side contains the actual environment fourth moment. The uniform
bound is used only to justify the real integrals and Fubini step. -/
theorem fullPlaneAnnealedCorrectorFourthJumpMoment_le
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedCorrectorFourthJumpMoment D u start t ≤
      32 * TorusWalk.timeCut t * environmentFourthMoment D u := by
  let τ := TorusWalk.timeCut t
  have hτ : 0 ≤ τ := TorusWalk.timeCut_nonneg t
  let μ := Po(clockRate τ hτ)
  have hE := integrable_clockIntegrand_correctorFourthJump D hu hB hbound start t
  have hAnn : Integrable (fun N => annealedSkeletonCorrectorFourthJumpMoment D u start N) μ :=
    hE.integral_prod_right
  have hmajor : Integrable (fun N : ℕ => 16 * (N : ℝ) * environmentFourthMoment D u) μ := by
    have h := (integrable_nat_clock τ hτ).const_mul (16 * environmentFourthMoment D u)
    apply h.congr
    filter_upwards with N
    ring
  calc
    fullPlaneAnnealedCorrectorFourthJumpMoment D u start t =
        ∫ N, annealedSkeletonCorrectorFourthJumpMoment D u start N ∂μ :=
      fullPlaneAnnealedCorrectorFourthJumpMoment_eq_clockIntegral D hu hB hbound start t
    _ ≤ ∫ N : ℕ, 16 * (N : ℝ) * environmentFourthMoment D u ∂μ := by
      exact integral_mono hAnn hmajor fun N =>
        annealedSkeletonCorrectorFourthJumpMoment_le D hu hB hbound start N
    _ = 32 * TorusWalk.timeCut t * environmentFourthMoment D u := by
      have hfun : (fun N : ℕ => 16 * (N : ℝ) * environmentFourthMoment D u) =
          (fun N : ℕ => (16 * environmentFourthMoment D u) * (N : ℝ)) := by
        funext N
        ring
      rw [hfun, integral_const_mul, show μ = Po(clockRate τ hτ) from rfl,
        integral_nat_clock τ hτ]
      dsimp [τ]
      ring

lemma fullPlaneAnnealedCorrectorFourthJumpMoment_nonneg
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ))
    (start : Lattice) (t : ℝ) :
    0 ≤ fullPlaneAnnealedCorrectorFourthJumpMoment D u start t := by
  exact integral_nonneg fun ω => fullPlaneQuenchedCorrectorFourthJumpMoment_nonneg u ω start t

/-- Actual corrected jumps: the `16` term is the unit-step skeleton and the
`256` term is eight times the annealed corrector estimate. -/
theorem fullPlaneAnnealedCorrectedFourthJumpMoment_le
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D u start t ≤
      16 * TorusWalk.timeCut t +
        256 * TorusWalk.timeCut t * environmentFourthMoment D u := by
  let Q : Environment → ℝ := fun ω => fullPlaneQuenchedCorrectorFourthJumpMoment u ω start t
  have hQint : Integrable Q D.π :=
    integrable_fullPlaneQuenchedCorrectorFourthJumpMoment D hu hB hbound start t
  have hmajor : Integrable (fun ω => 8 * (2 * TorusWalk.timeCut t + Q ω)) D.π :=
    ((integrable_const _).add hQint).const_mul 8
  unfold fullPlaneAnnealedCorrectedFourthJumpMoment
  calc
    (∫ ω, fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t ∂D.π) ≤
        ∫ ω, 8 * (2 * TorusWalk.timeCut t + Q ω) ∂D.π := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun ω => integral_nonneg fun q =>
          correctedFourthJumpEnergy_nonneg u ω start q
      · exact hmajor
      · filter_upwards with ω
        exact fullPlaneQuenchedCorrectedFourthJumpMoment_le hu ω start t
          (integrable_correctorFourthJumpEnergy_of_bounded hu hB hbound ω start t)
    _ = 8 * (2 * TorusWalk.timeCut t +
        fullPlaneAnnealedCorrectorFourthJumpMoment D u start t) := by
      rw [integral_const_mul, integral_add (integrable_const _) hQint]
      simp [fullPlaneAnnealedCorrectorFourthJumpMoment, Q]
    _ ≤ 8 * (2 * TorusWalk.timeCut t +
        32 * TorusWalk.timeCut t * environmentFourthMoment D u) := by
      gcongr
      exact fullPlaneAnnealedCorrectorFourthJumpMoment_le D hu hB hbound start t
    _ = 16 * TorusWalk.timeCut t +
        256 * TorusWalk.timeCut t * environmentFourthMoment D u := by ring

lemma fullPlaneAnnealedCorrectedFourthJumpMoment_nonneg
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ))
    (start : Lattice) (t : ℝ) :
    0 ≤ fullPlaneAnnealedCorrectedFourthJumpMoment D u start t := by
  exact integral_nonneg fun ω => integral_nonneg fun q =>
    correctedFourthJumpEnergy_nonneg u ω start q

end
end SquareIce.FullPlaneWalk


namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial

/-- The annealed estimate specialized to the literal unbanded environment-
marginal tiled-cell corrector, with no radial cutoff. -/
theorem fullPlaneAnnealedTiledTrialCorrectedFourthJumpMoment_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D
      (tiledTrialVector D G U ν hν P Q) start t ≤
      16 * TorusWalk.timeCut t + 256 * TorusWalk.timeCut t *
        environmentFourthMoment D (tiledTrialVector D G U ν hν P Q) := by
  let _ : Nonempty Environment := nonempty_of_isProbabilityMeasure D.π
  let BP := tiledPotentialJointBound G U ν hν P
  let BQ := tiledPotentialJointBound G U ν hν Q
  have hP := norm_environmentMarginalTrialValue_le D G U ν hν P (Classical.choice inferInstance)
  have hQ := norm_environmentMarginalTrialValue_le D G U ν hν Q (Classical.choice inferInstance)
  have hBP : 0 ≤ BP := (norm_nonneg _).trans hP
  have hBQ : 0 ≤ BQ := (norm_nonneg _).trans hQ
  exact fullPlaneAnnealedCorrectedFourthJumpMoment_le D
    (measurable_tiledTrialVector D G U ν hν P Q) (add_nonneg hBP hBQ)
    (norm_tiledTrialVector_le D G U ν hν P Q) start t

theorem tendsto_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (start : Lattice) (T a : ℕ → ℝ) {s : ℝ}
    (hT : ∀ n, 0 ≤ T n) (hs : 0 ≤ s)
    (hscale : Tendsto (fun n => T n / a n ^ 4) atTop (𝓝 0))
    (hmoment : Tendsto (fun n =>
      T n * environmentFourthMoment D (U n) / a n ^ 4) atTop (𝓝 0)) :
    Tendsto (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start (T n * s) / a n ^ 4)
      atTop (𝓝 0) := by
  have hmajor : Tendsto (fun n => 16 * s * (T n / a n ^ 4) +
      256 * s * (T n * environmentFourthMoment D (U n) / a n ^ 4))
      atTop (𝓝 0) := by
    simpa using (hscale.const_mul (16 * s)).add (hmoment.const_mul (256 * s))
  apply squeeze_zero (fun n => ?_) (fun n => ?_) hmajor
  · exact div_nonneg (fullPlaneAnnealedCorrectedFourthJumpMoment_nonneg D (U n) start _)
      (by positivity)
  · calc
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start (T n * s) / a n ^ 4 ≤
          (16 * TorusWalk.timeCut (T n * s) + 256 * TorusWalk.timeCut (T n * s) *
            environmentFourthMoment D (U n)) / a n ^ 4 := by
        exact div_le_div_of_nonneg_right
          (fullPlaneAnnealedCorrectedFourthJumpMoment_le D (hu n) (hB n) (hbound n) start _)
          (by positivity)
      _ = 16 * s * (T n / a n ^ 4) +
          256 * s * (T n * environmentFourthMoment D (U n) / a n ^ 4) := by
        rw [TorusWalk.timeCut_of_nonneg (mul_nonneg (hT n) hs)]
        ring

theorem summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (start : Lattice) (T a : ℕ → ℝ) {s : ℝ}
    (hT : ∀ n, 0 ≤ T n) (hs : 0 ≤ s)
    (hscale : Summable (fun n => T n / a n ^ 4))
    (hmoment : Summable (fun n => T n * environmentFourthMoment D (U n) / a n ^ 4)) :
    Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start (T n * s) / a n ^ 4) := by
  have hmajor : Summable (fun n => 16 * s * (T n / a n ^ 4) +
      256 * s * (T n * environmentFourthMoment D (U n) / a n ^ 4)) :=
    (hscale.mul_left (16 * s)).add (hmoment.mul_left (256 * s))
  apply hmajor.of_nonneg_of_le
  · intro n
    exact div_nonneg (fullPlaneAnnealedCorrectedFourthJumpMoment_nonneg D (U n) start _)
      (by positivity)
  · intro n
    calc
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start (T n * s) / a n ^ 4 ≤
          (16 * TorusWalk.timeCut (T n * s) + 256 * TorusWalk.timeCut (T n * s) *
            environmentFourthMoment D (U n)) / a n ^ 4 := by
        exact div_le_div_of_nonneg_right
          (fullPlaneAnnealedCorrectedFourthJumpMoment_le D (hu n) (hB n) (hbound n) start _)
          (by positivity)
      _ = 16 * s * (T n / a n ^ 4) +
          256 * s * (T n * environmentFourthMoment D (U n) / a n ^ 4) := by
        rw [TorusWalk.timeCut_of_nonneg (mul_nonneg (hT n) hs)]
        ring

/-- Literal spatial normalization `a_T` from `(qscale)`, with `s` denoting
`bar{s}_{sqrt T}`. -/
noncomputable def qpaperNormalization (T s : ℝ) : ℝ := Real.sqrt (T * s)

lemma qpaperNormalization_sq {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) :
    qpaperNormalization T s ^ 2 = T * s := by
  exact Real.sq_sqrt (mul_nonneg hT hs)

lemma qpaperNormalization_pow_four {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) :
    qpaperNormalization T s ^ 4 = (T * s) ^ 2 := by
  calc
    qpaperNormalization T s ^ 4 = (qpaperNormalization T s ^ 2) ^ 2 := by ring
    _ = (T * s) ^ 2 := by rw [qpaperNormalization_sq hT hs]

/-- Paper normalization, with the remaining actual environment fourth moment
explicit. This is not a substituted `F`-moment bound. -/
theorem normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_le
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (start : Lattice)
    {T s m : ℝ} (hT : 0 < T) (hs : 0 < s) (hm : 0 ≤ m) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D u start (T * m) /
        qpaperNormalization T s ^ 4 ≤
      16 * m / (T * s ^ 2) +
        256 * m * environmentFourthMoment D u / (T * s ^ 2) := by
  calc
    fullPlaneAnnealedCorrectedFourthJumpMoment D u start (T * m) /
        qpaperNormalization T s ^ 4 ≤
        (16 * TorusWalk.timeCut (T * m) + 256 * TorusWalk.timeCut (T * m) *
          environmentFourthMoment D u) / qpaperNormalization T s ^ 4 := by
      exact div_le_div_of_nonneg_right
        (fullPlaneAnnealedCorrectedFourthJumpMoment_le D hu hB hbound start _) (by positivity)
    _ = (16 * (T * m) + 256 * (T * m) * environmentFourthMoment D u) / (T * s) ^ 2 := by
      rw [TorusWalk.timeCut_of_nonneg (mul_nonneg hT.le hm),
        qpaperNormalization_pow_four hT.le hs.le]
    _ = 16 * m / (T * s ^ 2) +
        256 * m * environmentFourthMoment D u / (T * s ^ 2) := by
      field_simp [ne_of_gt hT, ne_of_gt hs]

/-- Dyadic `T_n = 2^n` summability at the literal paper normalization.
The two supplied sequences are precisely the original skeleton term and the
actual-corrector moment term; neither is identified with the unproved sharp
cell-edge estimate in `(qjump)`. -/
theorem summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadic
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (start : Lattice) (s : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hscale : Summable (fun n => 1 / ((2 : ℝ) ^ n * s n ^ 2)))
    (hmoment : Summable (fun n =>
      environmentFourthMoment D (U n) / ((2 : ℝ) ^ n * s n ^ 2))) :
    Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start ((2 : ℝ) ^ n * m) /
        qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4) := by
  have hmajor : Summable (fun n => 16 * m * (1 / ((2 : ℝ) ^ n * s n ^ 2)) +
      256 * m * (environmentFourthMoment D (U n) / ((2 : ℝ) ^ n * s n ^ 2))) :=
    (hscale.mul_left (16 * m)).add (hmoment.mul_left (256 * m))
  apply hmajor.of_nonneg_of_le
  · intro n
    exact div_nonneg (fullPlaneAnnealedCorrectedFourthJumpMoment_nonneg D (U n) start _)
      (by positivity)
  · intro n
    have hT : 0 < (2 : ℝ) ^ n := by positivity
    calc
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start ((2 : ℝ) ^ n * m) /
          qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4 ≤
          16 * m / ((2 : ℝ) ^ n * s n ^ 2) +
            256 * m * environmentFourthMoment D (U n) / ((2 : ℝ) ^ n * s n ^ 2) :=
        normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_le
          D (hu n) (hB n) (hbound n) start hT (hs n) hm
      _ = 16 * m * (1 / ((2 : ℝ) ^ n * s n ^ 2)) +
            256 * m * (environmentFourthMoment D (U n) / ((2 : ℝ) ^ n * s n ^ 2)) := by
        ring

end
end SquareIce.FullPlaneWalk
