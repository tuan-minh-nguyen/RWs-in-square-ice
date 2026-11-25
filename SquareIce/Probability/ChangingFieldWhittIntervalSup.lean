/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldWhittBoundedHorizon

/-!
# Expected interval suprema of squared Whitt path jumps

Wave 89 controls bounded positive horizons pathwise.  This module instead
integrates the literal interval supremum of the *squared* strict-left path
jumps.  The supremum is taken over all positive accelerated horizons up to
`q`, before either the quenched or the annealed integral is taken.  Since a
terminal arrival is included, monotonicity identifies it exactly with the
squared endpoint maximum.  The existing fourth-jump budget consequently gives
an integrable expected-supremum bound, including an annealed square-root
budget and a convergence theorem.

The proof supplies joint coordinate measurability and both levels of
integrability.  It does not interchange a supremum with an integral, and it
asserts no tightness, Aldous estimate, corrector removal or FCLT.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

set_option maxHeartbeats 1000000

namespace SquareIce.FullPlaneWalk.ChangingFieldWhittIntervalSup

open InfiniteVolume
open InfiniteVolume.StationaryModel
open RealizedTrajectory RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open SquareIce.FullPlaneWalk.WhittCoordinateJump
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
open SquareIce.FullPlaneWalk.ChangingFieldMaximalJump
open SquareIce.FullPlaneWalk.ChangingFieldRealPathMaxJump
open SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- The squared literal path-jump maximum, supremized over every positive
horizon in `(0,q]`.  The `sSup` is evaluated pathwise, inside any subsequent
expectation.  For the corrected paths below it is exactly the endpoint value. -/
noncomputable def realPathSquaredJumpIntervalSup (X : ℝ≥0 → ℝ) (q : ℝ≥0) : ℝ :=
  sSup (Set.range fun s : Set.Ioc (0 : ℝ≥0) q =>
    (realPathMaxJump X s.1) ^ 2)

private lemma continuousMaxSquaredCoordinateJump_mono_interval
    (u : Environment → WithLp 2 (ℝ × ℝ)) (clock : JumpClock)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (i : Axis)
    {s t : ℝ} (hst : s ≤ t) :
    continuousMaxSquaredCoordinateJump u clock ω start C s i ≤
      continuousMaxSquaredCoordinateJump u clock ω start C t i := by
  unfold continuousMaxSquaredCoordinateJump
  norm_cast
  apply Finset.sup_le
  intro k hk
  exact Finset.le_sup
    (f := fun k => ‖planarCoordinate i (continuousCorrectedVectorJump u ω start C k)‖₊ ^ 2)
    (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (clock.monotone_count hst)))

private lemma squaredRealPathMaxJump_mono_interval
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis)
    {s q : ℝ≥0} (hs : 0 < s) (hq : 0 < q) (hsq : s ≤ q) :
    (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
      u H T a ω start z i) s) ^ 2 ≤
    (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
      u H T a ω start z i) q) ^ 2 := by
  rw [realPathMaxJump_normalizedAcceleratedCorrectedRealPath_sq
      u hH hT a ω start z i hs,
    realPathMaxJump_normalizedAcceleratedCorrectedRealPath_sq
      u hH hT a ω start z i hq]
  unfold canonicalNormalizedContinuousMaxSquaredCoordinateJump
  exact div_le_div_of_nonneg_right
    (continuousMaxSquaredCoordinateJump_mono_interval u (realizedJumpClock z.1)
      ω start z.2 i (mul_le_mul_of_nonneg_left (by exact_mod_cast hsq) hT.le))
    (sq_nonneg a)

/-- **The bounded-positive-horizon path supremum is the endpoint maximum.**
The proof uses the actual strict-left arrival dictionary at every horizon and
includes a terminal arrival at `q`.  No finite grid or expectation appears in
this exact pointwise identity. -/
theorem realPathSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_eq
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis) {q : ℝ≥0} (hq : 0 < q) :
    realPathSquaredJumpIntervalSup
      (normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q =
    canonicalNormalizedContinuousMaxSquaredCoordinateJump
      u ω start (T * (q : ℝ)) a z i := by
  let qmem : Set.Ioc (0 : ℝ≥0) q := ⟨q, hq, le_rfl⟩
  let : Nonempty (Set.Ioc (0 : ℝ≥0) q) := ⟨qmem⟩
  rw [← realPathMaxJump_normalizedAcceleratedCorrectedRealPath_sq
    u hH hT a ω start z i hq]
  have hbound : ∀ y ∈ Set.range (fun s : Set.Ioc (0 : ℝ≥0) q =>
      (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        u H T a ω start z i) s.1) ^ 2),
      y ≤ (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        u H T a ω start z i) q) ^ 2 := by
    rintro y ⟨s, rfl⟩
    exact squaredRealPathMaxJump_mono_interval u hH hT a ω start z i
      s.2.1 hq s.2.2
  have hbdd : BddAbove (Set.range (fun s : Set.Ioc (0 : ℝ≥0) q =>
      (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        u H T a ω start z i) s.1) ^ 2)) := ⟨_, hbound⟩
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) hbound
  · exact le_csSup hbdd (Set.mem_range_self qmem)

private lemma measurable_planarCoordinate_interval (i : Axis) :
    Measurable (planarCoordinate i) := by
  fin_cases i
  · change Measurable (fun x : WithLp 2 (ℝ × ℝ) => x.fst)
    exact (WithLp.continuous_fst (p := (2 : ℝ≥0∞)) (α := ℝ) (β := ℝ)).measurable
  · change Measurable (fun x : WithLp 2 (ℝ × ℝ) => x.snd)
    exact (WithLp.continuous_snd (p := (2 : ℝ≥0∞)) (α := ℝ) (β := ℝ)).measurable

private lemma measurable_maxSquaredCoordinateJump_joint_interval
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (start : Lattice) (i : Axis) :
    Measurable (fun z : Environment × (ℕ × (ℕ → Choice)) =>
      maxSquaredCoordinateJump u z.1 start z.2 i) := by
  let F : (Environment × (ℕ → Choice)) → ℕ → ℝ≥0 := fun z n =>
    (Finset.range n).sup fun k =>
      ‖planarCoordinate i (correctedSkeletonJump u z.1 start z.2 k)‖₊ ^ 2
  have hF : Measurable F := measurable_pi_lambda _ (fun n => by
    apply measurable_finset_sup_nnreal
    intro k _hk
    exact ((measurable_planarCoordinate_interval i).comp
      (measurable_correctedSkeletonJump_joint hu start k)).nnnorm.pow_const 2)
  change Measurable (fun z : Environment × (ℕ × (ℕ → Choice)) =>
    (F (z.1, z.2.2) z.2.1 : ℝ))
  exact measurable_subtype_coe.comp (measurable_nat_eval.comp
    ((measurable_fst.comp measurable_snd).prodMk
      (hF.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))

private lemma measurable_canonicalNormalizedMaxSquaredCoordinateJump_joint_interval
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (start : Lattice) (t a : ℝ) (i : Axis) :
    Measurable (fun z : Environment × (RateTwoClockSpace × (ℕ → Choice)) =>
      canonicalNormalizedMaxSquaredCoordinateJump u z.1 start t a z.2 i) := by
  exact ((measurable_maxSquaredCoordinateJump_joint_interval hu start i).comp
    (measurable_fst.prodMk
      ((measurable_countSkeletonAt realCount t (measurable_realCount t)).comp
        measurable_snd))).div_const _

/-- **Quenched expected interval-supremum control.**  The statistic integrated
on the left is the pathwise `sSup` over `(0,q]`, not the supremum of a family
of integrals.  Both its integrability and its domination by the actual vector
skeleton budget are proved. -/
theorem integrable_and_integral_realPathSquaredJumpIntervalSup_le
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H)
    {T : ℝ} (hT : 0 < T) (a : ℝ) (ω : Environment) (start : Lattice)
    (i : Axis) {q : ℝ≥0} (hq : 0 < q) :
    Integrable (fun z => realPathSquaredJumpIntervalSup
      (normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q)
      (independentQuenchedLaw ω start) ∧
    (∫ z, realPathSquaredJumpIntervalSup
      (normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q
      ∂independentQuenchedLaw ω start) ≤
    ∫ z, canonicalNormalizedMaxSquaredJump u ω start (T * (q : ℝ)) a z
      ∂independentQuenchedLaw ω start := by
  have hsup (z : RateTwoClockSpace × (ℕ → Choice)) :=
    realPathSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_eq
      u hH hT a ω start z i hq
  simp_rw [hsup]
  obtain ⟨hint, hle⟩ :=
    integrable_and_integral_canonicalNormalizedContinuousMaxSquaredCoordinateJump_le
      hu ω start (T * (q : ℝ)) a (mul_nonneg hT.le q.2)
      (integrable_correctorFourthJumpEnergy_of_bounded
        hu hB hbound ω start (T * (q : ℝ))) i
  refine ⟨hint, hle.trans_eq ?_⟩
  exact integral_congr_ae
    (ae_canonicalNormalizedContinuousMaxSquaredJump_eq_skeleton
      u ω start (T * (q : ℝ)) a)

/-- The annealed expectation of the pathwise bounded-interval squared-jump
supremum.  The order of operations is supremum, quenched integral, environment
integral. -/
noncomputable def annealedRealPathSquaredJumpIntervalSup
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ))
    (H : ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℝ) (start : Lattice)
    (q : ℝ≥0) (i : Axis) : ℝ :=
  ∫ ω, ∫ z, realPathSquaredJumpIntervalSup
    (normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q
    ∂independentQuenchedLaw ω start ∂D.π

/-- **Annealed expected interval-supremum control.**  Besides the displayed
comparison, the environment integral is proved to exist.  Joint coordinate
measurability is supplied above, so no nonintegrable-integral convention is
used to obtain the estimate. -/
theorem integrable_and_annealedRealPathSquaredJumpIntervalSup_le
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H)
    {T : ℝ} (hT : 0 < T) (a : ℝ) (start : Lattice)
    {q : ℝ≥0} (hq : 0 < q) (i : Axis) :
    Integrable (fun ω => ∫ z, realPathSquaredJumpIntervalSup
      (normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q
      ∂independentQuenchedLaw ω start) D.π ∧
    annealedRealPathSquaredJumpIntervalSup D u H T a start q i ≤
      annealedNormalizedMaxSquaredJump D u start (T * (q : ℝ)) a := by
  let M : Environment → ℝ := fun ω => ∫ z, realPathSquaredJumpIntervalSup
    (normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q
    ∂independentQuenchedLaw ω start
  let S : Environment → ℝ := fun ω => ∫ z,
    canonicalNormalizedMaxSquaredCoordinateJump u ω start (T * (q : ℝ)) a z i
    ∂independentQuenchedLaw ω start
  let V : Environment → ℝ := fun ω => ∫ z,
    canonicalNormalizedMaxSquaredJump u ω start (T * (q : ℝ)) a z
    ∂independentQuenchedLaw ω start
  have hMS (ω : Environment) : M ω = S ω := by
    apply integral_congr_ae
    filter_upwards [ae_canonicalNormalizedContinuousMaxSquaredCoordinateJump_eq_skeleton
      u ω start (T * (q : ℝ)) a i] with z hz
    rw [realPathSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_eq
      u hH hT a ω start z i hq]
    exact hz
  have hSmeas : Measurable S := by
    have h := (measurable_canonicalNormalizedMaxSquaredCoordinateJump_joint_interval
      hu start (T * (q : ℝ)) a i).stronglyMeasurable
      |>.integral_kernel_prod_right' (κ := quenchedClockSkeletonKernel start)
    simpa only [S, quenchedClockSkeletonKernel_apply] using h.measurable
  have hMmeas : Measurable M := by
    rw [show M = S from funext hMS]
    exact hSmeas
  have hVint : Integrable V D.π := by
    exact (integrable_and_annealedNormalizedMaxSquaredJump_le_sqrt
      D hu hB hbound start (T * (q : ℝ)) a (mul_nonneg hT.le q.2)).1
  have hMV (ω : Environment) : M ω ≤ V ω := by
    exact (integrable_and_integral_realPathSquaredJumpIntervalSup_le
      hu hB hbound hH hT a ω start i hq).2
  have hMnonneg (ω : Environment) : 0 ≤ M ω := by
    exact integral_nonneg fun z => by
      rw [realPathSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_eq
        u hH hT a ω start z i hq]
      exact canonicalNormalizedContinuousMaxSquaredCoordinateJump_nonneg
        u ω start (T * (q : ℝ)) a z i
  have hMint : Integrable M D.π := hVint.mono' hMmeas.aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hMnonneg ω)]
      exact hMV ω)
  refine ⟨hMint, ?_⟩
  change (∫ ω, M ω ∂D.π) ≤ ∫ ω, V ω ∂D.π
  exact integral_mono hMint hVint hMV

/-- The existing two-stage Cauchy--Schwarz estimate therefore bounds the
expected squared-jump interval supremum by the same fourth-moment square root. -/
theorem annealedRealPathSquaredJumpIntervalSup_le_sqrt
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H)
    {T : ℝ} (hT : 0 < T) (a : ℝ) (start : Lattice)
    {q : ℝ≥0} (hq : 0 < q) (i : Axis) :
    annealedRealPathSquaredJumpIntervalSup D u H T a start q i ≤
      Real.sqrt (fullPlaneAnnealedCorrectedFourthJumpMoment
        D u start (T * (q : ℝ)) / a ^ 4) := by
  exact (integrable_and_annealedRealPathSquaredJumpIntervalSup_le
    D hu hB hbound hH hT a start hq i).2.trans
    (integrable_and_annealedNormalizedMaxSquaredJump_le_sqrt
      D hu hB hbound start (T * (q : ℝ)) a (mul_nonneg hT.le q.2)).2

/-- **Expected-supremum convergence at a fixed positive bounded horizon.**  The
only new limiting input is the already established endpoint annealed budget;
the conclusion concerns the larger statistic obtained by taking the interval
supremum before both integrals. -/
theorem tendsto_annealedRealPathSquaredJumpIntervalSup_of_tendsto
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (H : ℕ → ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (hT : ∀ n, 0 < T n) (hH : ∀ n, Continuous (H n)) (start : Lattice)
    {q : ℝ≥0} (hq : 0 < q) (i : Axis)
    (hmajor : Tendsto (fun n => annealedNormalizedMaxSquaredJump
      D (U n) start (T n * (q : ℝ)) (a n)) atTop (𝓝 0)) :
    Tendsto (fun n => annealedRealPathSquaredJumpIntervalSup
      D (U n) (H n) (T n) (a n) start q i) atTop (𝓝 0) := by
  apply squeeze_zero
  · intro n
    exact integral_nonneg fun ω => integral_nonneg fun z => by
      rw [realPathSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_eq
        (U n) (hH n) (hT n) (a n) ω start z i hq]
      exact canonicalNormalizedContinuousMaxSquaredCoordinateJump_nonneg
        (U n) ω start (T n * (q : ℝ)) (a n) z i
  · intro n
    exact (integrable_and_annealedRealPathSquaredJumpIntervalSup_le
      D (hu n) (hB n) (hbound n) (hH n) (hT n) (a n) start hq i).2
  · exact hmajor

end

end SquareIce.FullPlaneWalk.ChangingFieldWhittIntervalSup
