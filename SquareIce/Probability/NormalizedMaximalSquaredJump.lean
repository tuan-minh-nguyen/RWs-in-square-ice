import SquareIce.Probability.ActualTiledCorrectorJumpCondition
import SquareIce.Probability.TiledCorrectorQbrsumResidualOccupation

/-!
# Expected maximal squared corrected jumps

The fourth-jump sum controls the *expectation* of the largest normalized
squared jump, not only its almost-sure eventual size.  This is the
Cauchy--Schwarz step used between `(qjump)` and the martingale FCLT in the
square-ice paper.  All maxima are evaluated on the common canonical
exponential-gap/skeleton trajectory, at its literal realized clock count.

The result does not prove tightness, corrector removal, a normalized bracket,
or `qip`.  The changing-cell growing-corrector estimates still have to supply
the corresponding quenched fourth-moment limit and integrability.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open SquareIce.FullPlaneWalk
open RealizedTrajectory
open RealizedTrajectory.Canonical
open SquareIce.FixedTimePoisson

/-- The largest squared Euclidean norm of a corrected jump before the realized
clock count.  The `NNReal` supremum has bottom zero, so the empty count is
handled literally. -/
noncomputable def maxSquaredJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (q : ℕ × (ℕ → Choice)) : ℝ :=
  ↑((Finset.range q.1).sup fun k =>
    ‖correctedSkeletonJump u ω start q.2 k‖₊ ^ 2)

lemma maxSquaredJump_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (q : ℕ × (ℕ → Choice)) :
    0 ≤ maxSquaredJump u ω start q := by
  exact NNReal.coe_nonneg _

/-- Measurability of a finite supremum of nonnegative real-valued
functions, including the empty supremum. -/
lemma measurable_finset_sup_nnreal
    {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → α → ℝ≥0) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => s.sup fun i => f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sup_insert]
      exact (hf i (Finset.mem_insert_self i s)).sup
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma measurable_maxSquaredJump
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) :
    Measurable (maxSquaredJump u ω start) := by
  let F : (ℕ → Choice) → ℕ → ℝ≥0 := fun C n =>
    (Finset.range n).sup fun k => ‖correctedSkeletonJump u ω start C k‖₊ ^ 2
  have hF : Measurable F := measurable_pi_lambda _ (fun n => by
    apply measurable_finset_sup_nnreal
    intro k _hk
    exact (measurable_correctedSkeletonJump hu ω start k).nnnorm.pow_const 2)
  change Measurable (fun q : ℕ × (ℕ → Choice) => (F q.2 q.1 : ℝ))
  exact measurable_subtype_coe.comp (measurable_nat_eval.comp
    (measurable_fst.prodMk (hF.comp measurable_snd)))

/-- Squaring the largest squared jump leaves one summand of the fourth-jump
energy.  No inequality direction is lost for jumps of norm below one. -/
lemma maxSquaredJump_sq_le_correctedFourthJumpEnergy
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (q : ℕ × (ℕ → Choice)) :
    (maxSquaredJump u ω start q) ^ 2 ≤ correctedFourthJumpEnergy u ω start q := by
  by_cases hN : q.1 = 0
  · simp [maxSquaredJump, correctedFourthJumpEnergy, hN]
  have hne : (Finset.range q.1).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN)⟩
  obtain ⟨k, hk, hsup⟩ := (Finset.range q.1).exists_mem_eq_sup hne
    (fun k => ‖correctedSkeletonJump u ω start q.2 k‖₊ ^ 2)
  rw [maxSquaredJump, hsup]
  simp only [NNReal.coe_pow, coe_nnnorm]
  have hsingle : ‖correctedSkeletonJump u ω start q.2 k‖ ^ 4 ≤
      correctedFourthJumpEnergy u ω start q := by
    unfold correctedFourthJumpEnergy
    exact Finset.single_le_sum
      (fun j _ => pow_nonneg (norm_nonneg _) 4) hk
  convert hsingle using 1
  ring

/-- General fourth-jump integrability, extracted with the same clock
majorant used by the corrected fourth-moment estimate. -/
lemma integrable_correctedFourthJumpEnergy_of_corrector
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (t : ℝ)
    (hcorr : Integrable (fun q : ℕ × (ℕ → Choice) =>
      correctorFourthJumpEnergy u ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
        (TorusWalk.timeCut_nonneg t))) :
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
      8 * ((q.1 : ℝ) + correctorFourthJumpEnergy u ω start q)) μ :=
    (hN.add hcorr).const_mul 8
  apply hdom.mono' (measurable_correctedFourthJumpEnergy hu ω start).aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_of_nonneg (correctedFourthJumpEnergy_nonneg u ω start q)]
  exact correctedFourthJumpEnergy_le u ω start q

/-- Cauchy--Schwarz for a nonnegative random variable whose square is
controlled by an integrable energy.  The conclusion includes genuine `L¹`
integrability, rather than relying on Bochner's zero convention. -/
theorem integrable_and_integral_le_sqrt_of_sq_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M E : Ω → ℝ} (hM : Measurable M) (hM0 : ∀ x, 0 ≤ M x)
    (hInt : Integrable E μ) (hbound : ∀ x, M x ^ 2 ≤ E x) :
    Integrable M μ ∧ (∫ x, M x ∂μ) ≤ Real.sqrt (∫ x, E x ∂μ) := by
  have hM2 : Integrable (fun x => M x ^ 2) μ := by
    apply hInt.mono' (hM.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg (M x))]
    exact hbound x
  have hMem : MemLp M 2 μ :=
    (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).2 hM2
  have hMint : Integrable M μ := hMem.integrable (by norm_num)
  have hcs := InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
    (μ := μ) (e := M) (A := fun x => M x ^ 2) (B := fun _ => (1 : ℝ))
    hM2 (integrable_const 1) (ae_of_all _ (fun x => sq_nonneg (M x)))
    (ae_of_all _ (fun _ => zero_le_one)) (ae_of_all _ (fun x => by
      rw [Real.sqrt_one, mul_one, Real.sqrt_sq_eq_abs]))
  have hMintegral0 : 0 ≤ ∫ x, M x ∂μ := integral_nonneg (fun x => hM0 x)
  rw [abs_of_nonneg hMintegral0] at hcs
  refine ⟨hMint, ?_⟩
  have hfirst : (∫ x, M x ∂μ) ≤ Real.sqrt (∫ x, M x ^ 2 ∂μ) := by
    simpa only [integral_const, probReal_univ, one_smul, Real.sqrt_one, mul_one] using hcs
  exact hfirst.trans (Real.sqrt_le_sqrt (integral_mono hM2 hInt hbound))

/-- The maximum normalized squared jump on the original canonical path. -/
noncomputable def canonicalNormalizedMaxSquaredJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice)) : ℝ :=
  maxSquaredJump u ω start (countSkeletonAt realCount t z) / a ^ 2

lemma measurable_canonicalNormalizedMaxSquaredJump
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (t a : ℝ) :
    Measurable (canonicalNormalizedMaxSquaredJump u ω start t a) := by
  exact ((measurable_maxSquaredJump hu ω start).comp
    (measurable_countSkeletonAt realCount t (measurable_realCount t))).div_const _

lemma canonicalNormalizedMaxSquaredJump_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    0 ≤ canonicalNormalizedMaxSquaredJump u ω start t a z := by
  exact div_nonneg (maxSquaredJump_nonneg u ω start _) (sq_nonneg a)

lemma canonicalNormalizedMaxSquaredJump_sq_le_energy
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    (canonicalNormalizedMaxSquaredJump u ω start t a z) ^ 2 ≤
      canonicalNormalizedCorrectedFourthJumpEnergy u ω start t a z := by
  unfold canonicalNormalizedMaxSquaredJump canonicalNormalizedCorrectedFourthJumpEnergy
  rw [div_pow, show (a ^ 2) ^ 2 = a ^ 4 by ring]
  exact div_le_div_of_nonneg_right
    (maxSquaredJump_sq_le_correctedFourthJumpEnergy u ω start _) (by positivity)

/-- General canonical fourth-jump integrability transported from the fixed-time
law; the corrector premise is the only probabilistic input. -/
lemma integrable_canonicalNormalizedCorrectedFourthJumpEnergy_of_corrector
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (t a : ℝ) (ht : 0 ≤ t)
    (hcorr : Integrable (fun q : ℕ × (ℕ → Choice) =>
      correctorFourthJumpEnergy u ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
        (TorusWalk.timeCut_nonneg t))) :
    Integrable (canonicalNormalizedCorrectedFourthJumpEnergy u ω start t a)
      (independentQuenchedLaw ω start) := by
  let pm := countSkeletonAt realCount t
  have hpm : Measurable pm := measurable_countSkeletonAt realCount t (measurable_realCount t)
  have hraw : Integrable (fun z => correctedFourthJumpEnergy u ω start (pm z))
      (independentQuenchedLaw ω start) := by
    apply (integrable_map_measure
      (measurable_correctedFourthJumpEnergy hu ω start).aestronglyMeasurable
      hpm.aemeasurable).1
    rw [map_independentQuenchedLaw_realCountSkeletonAt ω start t ht]
    simpa only [TorusWalk.timeCut_of_nonneg ht] using
      integrable_correctedFourthJumpEnergy_of_corrector hu ω start t hcorr
  exact hraw.div_const _

/-- **The paper's maximal-square/fourth-jump Cauchy--Schwarz bridge.** -/
theorem integral_canonicalNormalizedMaxSquaredJump_le_sqrt
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (t a : ℝ) (ht : 0 ≤ t)
    (hcorr : Integrable (fun q : ℕ × (ℕ → Choice) =>
      correctorFourthJumpEnergy u ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
        (TorusWalk.timeCut_nonneg t))) :
    Integrable (canonicalNormalizedMaxSquaredJump u ω start t a)
      (independentQuenchedLaw ω start) ∧
    (∫ z, canonicalNormalizedMaxSquaredJump u ω start t a z
      ∂independentQuenchedLaw ω start) ≤
      Real.sqrt (fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t / a ^ 4) := by
  have hE := integrable_canonicalNormalizedCorrectedFourthJumpEnergy_of_corrector
    hu ω start t a ht hcorr
  obtain ⟨hMint, hmain⟩ := integrable_and_integral_le_sqrt_of_sq_le
    (independentQuenchedLaw ω start)
    (measurable_canonicalNormalizedMaxSquaredJump hu ω start t a)
    (canonicalNormalizedMaxSquaredJump_nonneg u ω start t a)
    hE (canonicalNormalizedMaxSquaredJump_sq_le_energy u ω start t a)
  refine ⟨hMint, hmain.trans_eq ?_⟩
  congr 1
  exact integral_canonicalNormalizedCorrectedFourthJumpEnergy hu ω start t a ht

/-- Zero normalized fourth-jump mean forces the expected largest normalized
squared jump to zero on the *same* canonical probability space. -/
theorem tendsto_integral_canonicalNormalizedMaxSquaredJump
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ))
    (hu : ∀ n, Measurable (U n)) (ω : Environment) (start : Lattice)
    (t a : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
    (hcorr : ∀ n, Integrable (fun q : ℕ × (ℕ → Choice) =>
      correctorFourthJumpEnergy (U n) ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut (t n))
        (TorusWalk.timeCut_nonneg (t n))))
    (hmoment : Tendsto (fun n =>
      fullPlaneQuenchedCorrectedFourthJumpMoment (U n) ω start (t n) / a n ^ 4)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, canonicalNormalizedMaxSquaredJump
      (U n) ω start (t n) (a n) z ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n => Real.sqrt
      (fullPlaneQuenchedCorrectedFourthJumpMoment (U n) ω start (t n) / a n ^ 4))
      atTop (𝓝 0) := by
    simpa using hmoment.sqrt
  apply squeeze_zero (fun n => ?_) (fun n => ?_) hupper
  · exact integral_nonneg (canonicalNormalizedMaxSquaredJump_nonneg
      (U n) ω start (t n) (a n))
  · exact (integral_canonicalNormalizedMaxSquaredJump_le_sqrt
      (hu n) ω start (t n) (a n) (ht n) (hcorr n)).2

/-- The bounded-family scale hypotheses already proved for `qjump` therefore
control the expected maximal square as well. -/
theorem tendsto_integral_canonicalNormalizedMaxSquaredJump_of_bounded
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (ω : Environment) (start : Lattice) (T a : ℕ → ℝ) {s : ℝ}
    (hT : ∀ n, 0 ≤ T n) (hs : 0 ≤ s)
    (hscale : Tendsto (fun n => T n / a n ^ 4) atTop (𝓝 0))
    (hband : Tendsto (fun n => B n ^ 4 * T n / a n ^ 4) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, canonicalNormalizedMaxSquaredJump
      (U n) ω start (T n * s) (a n) z ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
  apply tendsto_integral_canonicalNormalizedMaxSquaredJump
    U hu ω start (fun n => T n * s) a (fun n => mul_nonneg (hT n) hs)
  · exact fun n => integrable_correctorFourthJumpEnergy_of_bounded
      (hu n) (hB n) (hbound n) ω start (T n * s)
  · exact tendsto_normalized_fullPlaneQuenchedCorrectedFourthJumpMoment_of_bounded
      U B hu hB hbound ω start T a hT hs hscale hband

/-- Actual fixed tiled-cell specialization at the faithful dyadic paper scale.
Its normalized fourth-moment sequence is summable by the existing literal
cell-potential bound; no radial stop or new scale hypothesis is added. -/
theorem tendsto_integral_canonicalNormalizedMaxSquaredJump_tiledTrial_dyadic
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (ω : Environment) (start : Lattice) {s : ℝ} (hs : 0 < s) {m : ℝ}
    (hm : 0 ≤ m) :
    Tendsto (fun n => ∫ z, canonicalNormalizedMaxSquaredJump
      (tiledTrialVector D G U ν hν P Q) ω start ((2 : ℝ) ^ n * m)
      (qpaperNormalization ((2 : ℝ) ^ n) s) z ∂independentQuenchedLaw ω start)
      atTop (𝓝 0) := by
  let u := tiledTrialVector D G U ν hν P Q
  let B := tiledTrialVectorBand G U ν hν P Q
  have hB : 0 ≤ B := tiledTrialVectorBand_nonneg D G U ν hν P Q ω
  have hbound : ∀ ξ, ‖u ξ‖ ≤ B := fun ξ =>
    norm_tiledTrialVector_le_tiledTrialVectorBand D G U ν hν P Q ξ
  apply tendsto_integral_canonicalNormalizedMaxSquaredJump
    (fun _ => u) (fun _ => measurable_tiledTrialVector D G U ν hν P Q)
    ω start (fun n => (2 : ℝ) ^ n * m)
    (fun n => qpaperNormalization ((2 : ℝ) ^ n) s)
    (fun n => mul_nonneg (pow_nonneg (by norm_num) n) hm)
  · exact fun n => integrable_correctorFourthJumpEnergy_of_bounded
      (measurable_tiledTrialVector D G U ν hν P Q) hB hbound ω start ((2 : ℝ) ^ n * m)
  · exact (summable_tiledTrialDyadicFourthJumpMoment
      D G U ν hν P Q ω start hs hm).tendsto_atTop_zero

end

end SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
