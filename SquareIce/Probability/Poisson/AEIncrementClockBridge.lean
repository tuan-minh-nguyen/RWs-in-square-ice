import SquareIce.Probability.Trajectories.CanonicalRealizedTrajectoryFidelity
import SquareIce.Probability.Poisson.ClockBridge
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

open Filter Function MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- Finite independent families pull back through a measure-preserving map. -/
lemma iIndepFun_comp_measurePreserving
    {ι Ω Ω' : Type*} {β : ι → Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {mβ : ∀ i, MeasurableSpace (β i)}
    {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω' → Ω} {X : ∀ i, Ω → β i}
    (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hφ : MeasurePreserving φ ν μ) :
    iIndepFun (fun i ω' => X i (φ ω')) ν := by
  let : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hνmap : IsProbabilityMeasure (ν.map φ) := hφ.map_eq ▸ inferInstance
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hφ.measurable.aemeasurable).1 hνmap
  have hvec : ν.map (fun ω' i => X i (φ ω')) = μ.map (fun ω i => X i ω) := by
    let F : Ω → (∀ i, β i) := fun ω i => X i ω
    have hF : Measurable F := measurable_pi_lambda F hXm
    change ν.map (F ∘ φ) = μ.map F
    rw [← Measure.map_map hF hφ.measurable, hφ.map_eq]
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((hXm i).comp hφ.measurable).aemeasurable)).2 ?_
  calc
    ν.map (fun ω' i => X i (φ ω')) = μ.map (fun ω i => X i ω) := hvec
    _ = Measure.pi (fun i => μ.map (X i)) :=
      hX.map_fun_eq_pi_map (fun i => (hXm i).aemeasurable)
    _ = Measure.pi (fun i => ν.map (fun ω' => X i (φ ω'))) := by
      apply congrArg Measure.pi
      funext i
      change μ.map (X i) = ν.map ((X i) ∘ φ)
      rw [← Measure.map_map (hXm i) hφ.measurable, hφ.map_eq]

/-- Independent increments are invariant under separate AE modification at all times. -/
lemma hasIndepIncrements_congr
    {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Preorder T] [MeasurableSpace E] [Sub E] {X Y : T → Ω → E}
    (hXY : ∀ t, X t =ᵐ[P] Y t) :
    HasIndepIncrements X P ↔ HasIndepIncrements Y P := by
  constructor <;> intro h n t ht
  · refine (h n t ht).congr (fun i => ?_)
    filter_upwards [hXY (t i.succ), hXY (t i.castSucc)] with ω h₁ h₂
    rw [h₁, h₂]
  · refine (h n t ht).congr (fun i => ?_)
    filter_upwards [hXY (t i.succ), hXY (t i.castSucc)] with ω h₁ h₂
    rw [h₁, h₂]

/-- Independent increments pull back through a measure-preserving map. -/
protected lemma HasIndepIncrements.comp_measurePreserving
    {T Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} [Preorder T] [MeasurableSpace E]
    [Sub E] [MeasurableSub₂ E] {X : T → Ω → E} {φ : Ω' → Ω}
    (hX : HasIndepIncrements X μ) (hXm : ∀ t, Measurable (X t))
    (hφ : MeasurePreserving φ ν μ) :
    HasIndepIncrements (fun t ω' => X t (φ ω')) ν := by
  intro n t ht
  exact iIndepFun_comp_measurePreserving (hX n t ht)
    (fun i => (hXm (t i.succ)).sub (hXm (t i.castSucc))) hφ

end ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ClockBridge

open InfiniteVolume
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealizedTrajectory.Canonical

theorem canonicalGapMeasure_eq_rateTwoGapLaw :
    canonicalGapMeasure = rateTwoGapLaw := rfl

theorem canonicalGap_eq_eval (i : ℕ) (g : RateTwoClockSpace) :
    canonicalGap i g = g i := rfl

noncomputable def realizedCount (g : RateTwoClockSpace) (t : ℝ≥0) : ℕ :=
  (realizedJumpClock g).count (t : ℝ)

noncomputable def realizedRealCount (g : RateTwoClockSpace) (t : ℝ) : ℕ :=
  (realizedJumpClock g).count t

theorem canonicalCount_eq_realizedCount_of_good (g : RateTwoClockSpace)
    (hg : GoodRateTwoGaps g) (t : ℝ≥0) :
    count canonicalGap t g = realizedCount g t := by
  rw [canonical_count_eq_goodJumpClock_count g hg t]
  simp only [realizedCount, realizedJumpClock_of_good g hg]

theorem ae_canonicalCount_eq_realizedCount :
    ∀ᵐ g ∂rateTwoGapLaw, ∀ t : ℝ≥0,
      count canonicalGap t g = realizedCount g t := by
  filter_upwards [ae_goodRateTwoGaps] with g hg
  exact canonicalCount_eq_realizedCount_of_good g hg

/-- Global measurability of the untruncated canonical trajectory. -/
theorem measurable_canonicalCountProcess :
    Measurable (fun g (t : ℝ≥0) => count canonicalGap t g) :=
  measurable_pi_lambda _ (fun t => RealizedTrajectory.Canonical.measurable_count t)

/-- The canonical and realized count trajectories are AE equal as whole
functions, with no finite time cutoff. -/
theorem ae_canonicalCountProcess_eq_realizedCountProcess :
    (fun g (t : ℝ≥0) => count canonicalGap t g) =ᵐ[rateTwoGapLaw]
      (fun g (t : ℝ≥0) => realizedCount g t) := by
  filter_upwards [ae_canonicalCount_eq_realizedCount] with g hg
  exact funext hg

/-- Explicit law and AE measurability of the whole realized count trajectory. -/
theorem hasLaw_realizedCountProcess :
    HasLaw (fun g (t : ℝ≥0) => realizedCount g t)
      (rateTwoGapLaw.map (fun g (t : ℝ≥0) => count canonicalGap t g)) rateTwoGapLaw := by
  have hc : HasLaw (fun g (t : ℝ≥0) => count canonicalGap t g)
      (rateTwoGapLaw.map (fun g (t : ℝ≥0) => count canonicalGap t g)) rateTwoGapLaw :=
    ⟨measurable_canonicalCountProcess.aemeasurable, rfl⟩
  exact hc.congr ae_canonicalCountProcess_eq_realizedCountProcess.symm

/-- Exact rate-two Poisson increment-law transport, before imposing `s ≤ t`.
The hypothesis of the central target can therefore be used without changing
its Nat subtraction or endpoint convention. -/
theorem hasLaw_realizedIncrement_rateTwo_iff (s t : ℝ≥0) :
    HasLaw (fun g => realizedCount g t - realizedCount g s)
        (poissonMeasure ((2 : ℝ≥0) * (t - s))) rateTwoGapLaw ↔
      HasLaw (fun g => count canonicalGap t g - count canonicalGap s g)
        (poissonMeasure ((2 : ℝ≥0) * (t - s))) rateTwoGapLaw := by
  apply hasLaw_congr
  filter_upwards [ae_canonicalCount_eq_realizedCount] with g hg
  rw [hg t, hg s]

theorem hasLaw_realizedCount (t : ℝ≥0) :
    HasLaw (fun g => realizedCount g t) (poissonMeasure ((2 : ℝ≥0) * t))
      rateTwoGapLaw := by
  have h := hasLaw_canonicalCount t
  change HasLaw (count canonicalGap t) (poissonMeasure ((2 : ℝ≥0) * t))
    rateTwoGapLaw at h
  refine h.congr ?_
  filter_upwards [ae_canonicalCount_eq_realizedCount] with g hg
  exact (hg t).symm

theorem hasLaw_realizedIncrement_iff {μ : Measure ℕ} (s t : ℝ≥0) :
    HasLaw (fun g => realizedCount g t - realizedCount g s) μ rateTwoGapLaw ↔
      HasLaw (fun g => count canonicalGap t g - count canonicalGap s g) μ
        rateTwoGapLaw := by
  apply hasLaw_congr
  filter_upwards [ae_canonicalCount_eq_realizedCount] with g hg
  rw [hg t, hg s]

theorem hasIndepIncrements_realizedCount_iff :
    HasIndepIncrements (fun t (g : RateTwoClockSpace) => realizedCount g t)
        rateTwoGapLaw ↔
      HasIndepIncrements
        (fun t (g : RateTwoClockSpace) => count canonicalGap t g) rateTwoGapLaw := by
  apply hasIndepIncrements_congr
  intro t
  filter_upwards [ae_canonicalCount_eq_realizedCount] with g hg
  exact (hg t).symm

theorem monotone_realizedCount (g : RateTwoClockSpace) :
    Monotone (fun t : ℝ≥0 => realizedCount g t) := by
  intro s t hst
  exact (realizedJumpClock g).monotone_count (NNReal.coe_le_coe.mpr hst)

theorem ae_monotone_canonicalCount :
    ∀ᵐ g ∂rateTwoGapLaw, Monotone (fun t : ℝ≥0 => count canonicalGap t g) := by
  filter_upwards [ae_canonicalCount_eq_realizedCount] with g hg
  intro s t hst
  change count canonicalGap s g ≤ count canonicalGap t g
  rw [hg s, hg t]
  exact monotone_realizedCount g hst

/-- Unit-step paths have increments bounded by their index increments. -/
theorem norm_euclideanEmbed_path_sub_le_of_le {Y : ℕ → Lattice}
    (hY : IsUnitStepPath Y) {m n : ℕ} (hmn : m ≤ n) :
    ‖euclideanEmbed (Y n) - euclideanEmbed (Y m)‖ ≤ (n - m : ℕ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep := unitStep_increment_norm hY (m + d)
      calc
        ‖euclideanEmbed (Y (m + (d + 1))) - euclideanEmbed (Y m)‖ =
            ‖(euclideanEmbed (Y (m + d + 1)) - euclideanEmbed (Y (m + d))) +
              (euclideanEmbed (Y (m + d)) - euclideanEmbed (Y m))‖ := by
                congr 1
                abel
        _ ≤ ‖euclideanEmbed (Y (m + d + 1)) - euclideanEmbed (Y (m + d))‖ +
              ‖euclideanEmbed (Y (m + d)) - euclideanEmbed (Y m)‖ := norm_add_le _ _
        _ ≤ 1 + (m + d - m : ℕ) :=
          add_le_add hstep.le (ih (Nat.le_add_right m d))
        _ = (m + (d + 1) - m : ℕ) := by simp [Nat.cast_add, add_comm]

/-- The continuous-time Euclidean displacement is bounded by the exact
realized count increment on every sample point, including fallback points. -/
theorem norm_quenchedContinuousPath_sub_le_realized (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) {s t : ℝ≥0} (hst : s ≤ t) :
    ‖euclideanEmbed (quenchedContinuousPath start z (t : ℝ) -
      quenchedContinuousPath start z (s : ℝ))‖ ≤
        (realizedCount z.1 t - realizedCount z.1 s : ℕ) := by
  have hc : realizedCount z.1 s ≤ realizedCount z.1 t :=
    monotone_realizedCount z.1 hst
  have h := norm_euclideanEmbed_path_sub_le_of_le
    (isUnitStepPath_displacement start z.2) hc
  have hstate : quenchedContinuousPath start z (t : ℝ) -
      quenchedContinuousPath start z (s : ℝ) =
      displacement start z.2 (realizedCount z.1 t) -
        displacement start z.2 (realizedCount z.1 s) := by
    change walkState start z.2 (realizedCount z.1 t) -
      walkState start z.2 (realizedCount z.1 s) = _
    simp only [displacement]
    abel
  rw [hstate]
  simpa only [euclideanEmbed_sub] using h

/-- On the good fibre the same pathwise bound uses the literal canonical
count increment; no monotonicity of spatial displacement itself is asserted. -/
theorem norm_quenchedContinuousPath_sub_le_canonical_of_good
    (start : Lattice) (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g)
    (C : ℕ → Choice) {s t : ℝ≥0} (hst : s ≤ t) :
    ‖euclideanEmbed (quenchedContinuousPath start (g, C) (t : ℝ) -
      quenchedContinuousPath start (g, C) (s : ℝ))‖ ≤
        (count canonicalGap t g - count canonicalGap s g : ℕ) := by
  rw [canonicalCount_eq_realizedCount_of_good g hg t,
    canonicalCount_eq_realizedCount_of_good g hg s]
  exact norm_quenchedContinuousPath_sub_le_realized start (g, C) hst

theorem realizedRealCount_eq_toNNReal (g : RateTwoClockSpace) (t : ℝ) :
    realizedRealCount g t = realizedCount g (Real.toNNReal t) := by
  by_cases ht : 0 ≤ t
  · simp only [realizedRealCount, realizedCount, Real.coe_toNNReal t ht]
  · have htneg : t < 0 := lt_of_not_ge ht
    have hzero : realizedRealCount g t = 0 :=
      ((realizedJumpClock g).count_eq_zero_iff t).2
        (htneg.trans (realizedJumpClock g).first_pos)
    have hzero' : realizedCount g (Real.toNNReal t) = 0 := by
      rw [Real.toNNReal_of_nonpos htneg.le]
      exact ((realizedJumpClock g).count_eq_zero_iff 0).2
        (realizedJumpClock g).first_pos
    rw [hzero, hzero']

theorem ae_realCount_eq_realizedRealCount :
    ∀ᵐ g ∂rateTwoGapLaw, ∀ t : ℝ,
      realCount g t = realizedRealCount g t := by
  filter_upwards [ae_canonicalCount_eq_realizedCount] with g hg
  intro t
  rw [realCount, realizedRealCount_eq_toNNReal, hg]

theorem isCadlagPath_realizedRealCount (g : RateTwoClockSpace) :
    JumpClock.IsCadlagPath (realizedRealCount g) := by
  exact (realizedJumpClock g).isCadlagPath_subordinate id

theorem ae_isCadlagPath_realCount :
    ∀ᵐ g ∂rateTwoGapLaw, JumpClock.IsCadlagPath (realCount g) := by
  filter_upwards [ae_realCount_eq_realizedRealCount] with g hg
  have hfun : realCount g = realizedRealCount g := funext hg
  rw [hfun]
  exact isCadlagPath_realizedRealCount g

theorem hasLaw_quenchedRealizedIncrement_of_canonical
    (ω : Environment) (start : Lattice) {μ : Measure ℕ} (s t : ℝ≥0)
    (h : HasLaw (fun g => count canonicalGap t g - count canonicalGap s g) μ
      rateTwoGapLaw) :
    HasLaw (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      realizedCount z.1 t - realizedCount z.1 s) μ (independentQuenchedLaw ω start) := by
  have hc : HasLaw (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      count canonicalGap t z.1 - count canonicalGap s z.1) μ
      (independentQuenchedLaw ω start) := by
    simpa only [Function.comp_def] using
      h.fun_comp (hasLaw_independentQuenched_clock ω start)
  refine hc.congr ?_
  have hgood : ∀ᵐ z ∂independentQuenchedLaw ω start, GoodRateTwoGaps z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_goodRateTwoGaps
  filter_upwards [hgood] with z hz
  rw [← canonicalCount_eq_realizedCount_of_good z.1 hz t,
    ← canonicalCount_eq_realizedCount_of_good z.1 hz s]

theorem hasLaw_annealedRealizedIncrement_of_canonical
    (D : StationaryModel) (start : Lattice) {μ : Measure ℕ} (s t : ℝ≥0)
    (h : HasLaw (fun g => count canonicalGap t g - count canonicalGap s g) μ
      rateTwoGapLaw) :
    HasLaw (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      realizedCount z.1 t - realizedCount z.1 s) μ (independentAnnealedLaw D start) := by
  have hc : HasLaw (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      count canonicalGap t z.1 - count canonicalGap s z.1) μ
      (independentAnnealedLaw D start) := by
    simpa only [Function.comp_def] using
      h.fun_comp (show HasLaw (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) => z.1)
        rateTwoGapLaw (independentAnnealedLaw D start) from
        ⟨measurable_fst.aemeasurable, fst_independentAnnealedLaw D start⟩)
  refine hc.congr ?_
  have hgood : ∀ᵐ z ∂independentAnnealedLaw D start, GoodRateTwoGaps z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_goodRateTwoGaps
  filter_upwards [hgood] with z hz
  rw [← canonicalCount_eq_realizedCount_of_good z.1 hz t,
    ← canonicalCount_eq_realizedCount_of_good z.1 hz s]

/-- The realized trajectory has the same untruncated law on the quenched
product, hence is AE measurable there as a function into `ℝ≥0 → ℕ`. -/
theorem hasLaw_quenchedRealizedCountProcess
    (ω : Environment) (start : Lattice) :
    HasLaw (fun (z : RateTwoClockSpace × (ℕ → Choice)) (t : ℝ≥0) =>
      realizedCount z.1 t)
      (rateTwoGapLaw.map (fun g (t : ℝ≥0) => count canonicalGap t g))
      (independentQuenchedLaw ω start) := by
  have hb : HasLaw (fun g (t : ℝ≥0) => count canonicalGap t g)
      (rateTwoGapLaw.map (fun g (t : ℝ≥0) => count canonicalGap t g)) rateTwoGapLaw :=
    ⟨measurable_canonicalCountProcess.aemeasurable, rfl⟩
  have hc : HasLaw (fun (z : RateTwoClockSpace × (ℕ → Choice)) (t : ℝ≥0) =>
      count canonicalGap t z.1)
      (rateTwoGapLaw.map (fun g (t : ℝ≥0) => count canonicalGap t g))
      (independentQuenchedLaw ω start) := by
    simpa only [Function.comp_def] using
      hb.fun_comp (hasLaw_independentQuenched_clock ω start)
  refine hc.congr ?_
  have hgood : ∀ᵐ z ∂independentQuenchedLaw ω start, GoodRateTwoGaps z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_goodRateTwoGaps
  filter_upwards [hgood] with z hz
  exact (funext (canonicalCount_eq_realizedCount_of_good z.1 hz)).symm

/-- The whole realized trajectory is independent of the quenched skeleton.
This is process-versus-skeleton independence, not independence between times. -/
theorem indepFun_quenched_realizedCountProcess_skeleton
    (ω : Environment) (start : Lattice) :
    IndepFun (fun (z : RateTwoClockSpace × (ℕ → Choice)) (t : ℝ≥0) =>
      realizedCount z.1 t) (fun z => z.2) (independentQuenchedLaw ω start) := by
  have hc : IndepFun (fun (z : RateTwoClockSpace × (ℕ → Choice)) (t : ℝ≥0) =>
      count canonicalGap t z.1) (fun z => z.2) (independentQuenchedLaw ω start) := by
    simpa only [Function.comp_def, id_eq] using
      (indepFun_independentQuenched ω start).comp
        measurable_canonicalCountProcess measurable_id
  refine hc.congr ?_ Filter.EventuallyEq.rfl
  have hgood : ∀ᵐ z ∂independentQuenchedLaw ω start, GoodRateTwoGaps z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_goodRateTwoGaps
  filter_upwards [hgood] with z hz
  exact funext (canonicalCount_eq_realizedCount_of_good z.1 hz)

/-- Annealed untruncated trajectory law; the second tensor factor remains the
original `(environment, skeleton)` pair. -/
theorem hasLaw_annealedRealizedCountProcess
    (D : StationaryModel) (start : Lattice) :
    HasLaw (fun (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) (t : ℝ≥0) =>
      realizedCount z.1 t)
      (rateTwoGapLaw.map (fun g (t : ℝ≥0) => count canonicalGap t g))
      (independentAnnealedLaw D start) := by
  have hb : HasLaw (fun g (t : ℝ≥0) => count canonicalGap t g)
      (rateTwoGapLaw.map (fun g (t : ℝ≥0) => count canonicalGap t g)) rateTwoGapLaw :=
    ⟨measurable_canonicalCountProcess.aemeasurable, rfl⟩
  have hc : HasLaw (fun (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) (t : ℝ≥0) =>
      count canonicalGap t z.1)
      (rateTwoGapLaw.map (fun g (t : ℝ≥0) => count canonicalGap t g))
      (independentAnnealedLaw D start) := by
    simpa only [Function.comp_def] using
      hb.fun_comp (show HasLaw (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) => z.1)
        rateTwoGapLaw (independentAnnealedLaw D start) from
        ⟨measurable_fst.aemeasurable, fst_independentAnnealedLaw D start⟩)
  refine hc.congr ?_
  have hgood : ∀ᵐ z ∂independentAnnealedLaw D start, GoodRateTwoGaps z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_goodRateTwoGaps
  filter_upwards [hgood] with z hz
  exact (funext (canonicalCount_eq_realizedCount_of_good z.1 hz)).symm

/-- The realized trajectory is independent of the joint annealed
environment/skeleton coordinate, again as one random process. -/
theorem indepFun_annealed_realizedCountProcess_joint
    (D : StationaryModel) (start : Lattice) :
    IndepFun (fun (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) (t : ℝ≥0) =>
      realizedCount z.1 t) (fun z => z.2) (independentAnnealedLaw D start) := by
  have hc : IndepFun
      (fun (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) (t : ℝ≥0) =>
        count canonicalGap t z.1) (fun z => z.2) (independentAnnealedLaw D start) := by
    simpa only [Function.comp_def, id_eq] using
      (indepFun_independentAnnealed_clock_joint D start).comp
        measurable_canonicalCountProcess measurable_id
  refine hc.congr ?_ Filter.EventuallyEq.rfl
  have hgood : ∀ᵐ z ∂independentAnnealedLaw D start, GoodRateTwoGaps z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_goodRateTwoGaps
  filter_upwards [hgood] with z hz
  exact funext (canonicalCount_eq_realizedCount_of_good z.1 hz)

/-- The annealed trajectory/skeleton independence law separately. -/
theorem indepFun_annealed_realizedCountProcess_skeleton
    (D : StationaryModel) (start : Lattice) :
    IndepFun (fun (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) (t : ℝ≥0) =>
      realizedCount z.1 t) (fun z => z.2.2) (independentAnnealedLaw D start) := by
  have hc : IndepFun
      (fun (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) (t : ℝ≥0) =>
        count canonicalGap t z.1) (fun z => z.2.2) (independentAnnealedLaw D start) := by
    simpa only [Function.comp_def, id_eq] using
      (indepFun_independentAnnealed_clock_skeleton D start).comp
        measurable_canonicalCountProcess measurable_id
  refine hc.congr ?_ Filter.EventuallyEq.rfl
  have hgood : ∀ᵐ z ∂independentAnnealedLaw D start, GoodRateTwoGaps z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_goodRateTwoGaps
  filter_upwards [hgood] with z hz
  exact funext (canonicalCount_eq_realizedCount_of_good z.1 hz)

theorem hasIndepIncrements_quenchedRealizedCount_of_canonical
    (ω : Environment) (start : Lattice)
    (h : HasIndepIncrements
      (fun t (g : RateTwoClockSpace) => count canonicalGap t g) rateTwoGapLaw) :
    HasIndepIncrements (fun t (z : RateTwoClockSpace × (ℕ → Choice)) =>
      realizedCount z.1 t) (independentQuenchedLaw ω start) := by
  have hc : HasIndepIncrements (fun t (z : RateTwoClockSpace × (ℕ → Choice)) =>
      count canonicalGap t z.1) (independentQuenchedLaw ω start) :=
    h.comp_measurePreserving
      (fun t => RealizedTrajectory.Canonical.measurable_count t)
      (measurePreserving_fst : MeasurePreserving Prod.fst
        (independentQuenchedLaw ω start) rateTwoGapLaw)
  refine (hasIndepIncrements_congr (fun t => ?_)).1 hc
  have hgood : ∀ᵐ z ∂independentQuenchedLaw ω start, GoodRateTwoGaps z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_goodRateTwoGaps
  filter_upwards [hgood] with z hz
  exact canonicalCount_eq_realizedCount_of_good z.1 hz t

theorem hasIndepIncrements_annealedRealizedCount_of_canonical
    (D : StationaryModel) (start : Lattice)
    (h : HasIndepIncrements
      (fun t (g : RateTwoClockSpace) => count canonicalGap t g) rateTwoGapLaw) :
    HasIndepIncrements (fun t (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) =>
      realizedCount z.1 t) (independentAnnealedLaw D start) := by
  have hc : HasIndepIncrements
      (fun t (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) =>
        count canonicalGap t z.1) (independentAnnealedLaw D start) :=
    h.comp_measurePreserving
      (fun t => RealizedTrajectory.Canonical.measurable_count t)
      (measurePreserving_fst : MeasurePreserving Prod.fst
        (independentAnnealedLaw D start) rateTwoGapLaw)
  refine (hasIndepIncrements_congr (fun t => ?_)).1 hc
  have hgood : ∀ᵐ z ∂independentAnnealedLaw D start, GoodRateTwoGaps z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_goodRateTwoGaps
  filter_upwards [hgood] with z hz
  exact canonicalCount_eq_realizedCount_of_good z.1 hz t

end SquareIce.FullPlaneWalk.ClockBridge
