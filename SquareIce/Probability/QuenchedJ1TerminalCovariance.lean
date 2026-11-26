import SquareIce.Probability.QuenchedJ1AnnealedEndpointFourth

/-!
# Terminal-product fourth moments and the literal normalized covariance

This module separates two estimates which must not be confused.  The raw
Poisson-count upper bound from `QuenchedJ1AnnealedEndpointFourth` diverges at
logarithmic paper scaling.  A uniform bound on the actual terminal-product
squares is a genuinely different, and sufficient, hypothesis.

At horizon one, the annealed terminal product is identified with the literal
uncentred covariance entry.  Thus path convergence plus the actual fourth
moment bound gives `NormalizedIdentityCovariance`; no raw-count bound or
unproved product-UI assertion is used.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk.ClockBridge

noncomputable section

set_option maxHeartbeats 800000

/-- A smooth nonnegative representative of the paper's logarithmic order.
At radius `√T`, its square is exactly `log (1 + T)`.  This is an obstruction
client for the raw-count estimate, not an identification of the physical
cutoff energy. -/
def logarithmicPaperSbar (r : ℝ) : ℝ := Real.sqrt (Real.log (1 + r ^ 2))

/-- The exact raw-count majorant appearing on the right of
`integral_annealedTerminalCross_norm_sq_le`. -/
def terminalRawCountFourthBound (sbar : ℝ → ℝ) (U T : ℝ≥0) : ℝ :=
  (paperSpatialScale sbar T)⁻¹ ^ 4 *
    ((2 * ((T * U : ℝ≥0) : ℝ)) ^ 4 + 6 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 3 +
      7 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 2 + 2 * ((T * U : ℝ≥0) : ℝ))

/-- Exact normalization of the logarithmic obstruction client. -/
theorem logarithmicPaperSbar_sqrt_sq (T : ℝ≥0) :
    logarithmicPaperSbar (Real.sqrt (T : ℝ)) ^ 2 = Real.log (1 + (T : ℝ)) := by
  have hs : 0 ≤ Real.log (1 + Real.sqrt (T : ℝ) ^ 2) := by
    apply Real.log_nonneg
    have := Real.sq_sqrt T.2
    nlinarith
  rw [logarithmicPaperSbar, Real.sq_sqrt hs]
  congr 2
  exact Real.sq_sqrt T.2

private lemma terminalRawCountFourthBound_logarithmic_eq
    (U : ℝ≥0) {T : ℝ≥0} (hT : 0 < T) :
    terminalRawCountFourthBound logarithmicPaperSbar U T =
      ((2 * ((T * U : ℝ≥0) : ℝ)) ^ 4 + 6 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 3 +
        7 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 2 + 2 * ((T * U : ℝ≥0) : ℝ)) /
        ((T : ℝ) ^ 2 * Real.log (1 + (T : ℝ))) := by
  have hs : 0 ≤ logarithmicPaperSbar (Real.sqrt (T : ℝ)) := Real.sqrt_nonneg _
  have hnorm : (paperSpatialScale logarithmicPaperSbar T) ^ 4 =
      (T : ℝ) ^ 2 * Real.log (1 + (T : ℝ)) := by
    rw [paperSpatialScale]
    rw [qpaperNormalization_pow_four (T := (T : ℝ))
      (s := logarithmicPaperSbar (Real.sqrt (T : ℝ))) hT.le hs]
    calc
      (((T : ℝ) * logarithmicPaperSbar (Real.sqrt (T : ℝ))) ^ 2) =
          (T : ℝ) ^ 2 * logarithmicPaperSbar (Real.sqrt (T : ℝ)) ^ 2 := by ring
      _ = _ := by rw [logarithmicPaperSbar_sqrt_sq]
  calc
    terminalRawCountFourthBound logarithmicPaperSbar U T =
        ((2 * ((T * U : ℝ≥0) : ℝ)) ^ 4 + 6 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 3 +
          7 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 2 + 2 * ((T * U : ℝ≥0) : ℝ)) /
          (paperSpatialScale logarithmicPaperSbar T) ^ 4 := by
      simp only [terminalRawCountFourthBound, div_eq_mul_inv, ← inv_pow]
      ring
    _ = _ := by rw [hnorm]

/-- At fixed positive horizon and `T ≥ 1`, even the leading term of the raw
count bound dominates both `16*U^4*T^2/log(1+T)` and `16*U^4*T`.
Consequently it cannot be uniformly bounded. -/
theorem terminalRawCountFourthBound_logarithmic_lower
    {U : ℝ≥0} (hU : 0 < U) {T : ℝ≥0} (hT : 1 ≤ T) :
    16 * (U : ℝ) ^ 4 * (T : ℝ) ≤
      16 * (U : ℝ) ^ 4 * (T : ℝ) ^ 2 / Real.log (1 + (T : ℝ)) ∧
    16 * (U : ℝ) ^ 4 * (T : ℝ) ^ 2 / Real.log (1 + (T : ℝ)) ≤
      terminalRawCountFourthBound logarithmicPaperSbar U T := by
  have hTr : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
  have hlog : 0 < Real.log (1 + (T : ℝ)) := Real.log_pos (by linarith)
  have hlog_le : Real.log (1 + (T : ℝ)) ≤ (T : ℝ) := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + (T : ℝ) by linarith)
  have hbase : (T : ℝ) ≤ (T : ℝ) ^ 2 / Real.log (1 + (T : ℝ)) := by
    rw [le_div_iff₀ hlog]
    nlinarith
  have hc : 0 < 16 * (U : ℝ) ^ 4 := by positivity
  refine ⟨?_, ?_⟩
  · simpa only [mul_div_assoc] using (mul_le_mul_of_nonneg_left hbase hc.le)
  · rw [terminalRawCountFourthBound_logarithmic_eq U (NNReal.coe_pos.mp hTpos)]
    have heq : 16 * (U : ℝ) ^ 4 * (T : ℝ) ^ 2 / Real.log (1 + (T : ℝ)) =
        (2 * ((T * U : ℝ≥0) : ℝ)) ^ 4 /
          ((T : ℝ) ^ 2 * Real.log (1 + (T : ℝ))) := by
      simp only [NNReal.coe_mul]
      field_simp
      ring
    rw [heq]
    apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (T : ℝ) ^ 2 * Real.log (1 + (T : ℝ)))
    have h3 : 0 ≤ 6 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 3 := by positivity
    have h2 : 0 ≤ 7 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 2 := by positivity
    have h1 : 0 ≤ 2 * ((T * U : ℝ≥0) : ℝ) := by positivity
    linarith

/-- The raw-count majorant tends to infinity for every fixed positive horizon
at the logarithmic obstruction scale. -/
theorem terminalRawCountFourthBound_logarithmic_tendsto_atTop
    {U : ℝ≥0} (hU : 0 < U) :
    Tendsto (terminalRawCountFourthBound logarithmicPaperSbar U) atTop atTop := by
  have hc : 0 < 16 * (U : ℝ) ^ 4 := by positivity
  have hlin : Tendsto (fun T : ℝ≥0 => 16 * (U : ℝ) ^ 4 * (T : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  apply tendsto_atTop_mono' _ _ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with T hT
  exact (terminalRawCountFourthBound_logarithmic_lower hU hT).1.trans
    (terminalRawCountFourthBound_logarithmic_lower hU hT).2

/-- Therefore the old uniform-count premise is impossible at this paper-order
logarithmic normalization for any nonzero terminal horizon. -/
theorem not_uniform_terminalRawCountFourthBound_logarithmic
    {U : ℝ≥0} (hU : 0 < U) :
    ¬ ∃ S : ℝ, ∀ T : ℝ≥0,
      terminalRawCountFourthBound logarithmicPaperSbar U T ≤ S := by
  rintro ⟨S, hS⟩
  obtain ⟨T, hT⟩ :=
    ((terminalRawCountFourthBound_logarithmic_tendsto_atTop hU).eventually_gt_atTop S).exists
  exact (not_le_of_gt hT) (hS T)

/-- The terminal product before recording the environment in the annealed
sample.  Keeping this quenched form makes the subsequent mixture identity
literally an integral over the same observable. -/
private def quenchedTerminalCross (sbar : ℝ → ℝ) (U T : ℝ≥0) (i j : Axis)
    (z : RateTwoClockSpace × (ℕ → Choice)) : ℝ :=
  planarCoordinate i (scaledSquareIceEvaluation U T (startEndTime U)
    (paperSpatialScale sbar T) 0 z true) *
  planarCoordinate j (scaledSquareIceEvaluation U T (startEndTime U)
    (paperSpatialScale sbar T) 0 z true)

private lemma annealedTerminalCross_eq_quenchedTerminalCross
    (sbar : ℝ → ℝ) (U T : ℝ≥0) (i j : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) :
    annealedTerminalCross sbar U T i j z =
      quenchedTerminalCross sbar U T i j (dropAnnealedEnvironment z) := rfl

private lemma continuous_planarCoordinate_cov (i : Axis) :
    Continuous (planarCoordinate i) := by
  change Continuous (fun x : WithLp 2 (ℝ × ℝ) => if i = 0 then x.fst else x.snd)
  by_cases hi : i = 0
  · simp only [hi, if_true]
    exact WithLp.continuous_fst _ _ _
  · simp only [hi, if_false]
    exact WithLp.continuous_snd _ _ _

private lemma stronglyMeasurable_quenchedTerminalCross
    (sbar : ℝ → ℝ) (U T : ℝ≥0) (i j : Axis) :
    StronglyMeasurable (quenchedTerminalCross sbar U T i j) := by
  have hv : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      scaledSquareIceEvaluation U T (startEndTime U)
        (paperSpatialScale sbar T) 0 z) :=
    measurable_scaledSquareIceEvaluation U T (startEndTime U)
      (paperSpatialScale sbar T) 0
  exact (((continuous_planarCoordinate_cov i).stronglyMeasurable.comp_measurable
    ((measurable_pi_apply true).comp hv)).mul
    ((continuous_planarCoordinate_cov j).stronglyMeasurable.comp_measurable
      ((measurable_pi_apply true).comp hv)))

private lemma integrable_annealedTerminalCross_cov
    (D : StationaryModel) (sbar : ℝ → ℝ) (U T : ℝ≥0) (i j : Axis) :
    Integrable (annealedTerminalCross sbar U T i j) (independentAnnealedLaw D 0) := by
  have hm : StronglyMeasurable (annealedTerminalCross sbar U T i j) := by
    change StronglyMeasurable (fun z =>
      quenchedTerminalCross sbar U T i j (dropAnnealedEnvironment z))
    exact (stronglyMeasurable_quenchedTerminalCross sbar U T i j).comp_measurable
      measurable_dropAnnealedEnvironment
  exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    (integrable_annealedTerminalCross_norm_sq D sbar U T i j)).integrable (by norm_num)

private lemma planarCoordinate_quenchedTerminal_end
    (sbar : ℝ → ℝ) {U T : ℝ≥0} (hT : T ≠ 0) (i : Axis)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    planarCoordinate i (scaledSquareIceEvaluation U T (startEndTime U)
      (paperSpatialScale sbar T) 0 z true) =
      (paperSpatialScale sbar T)⁻¹ *
        (Environment.Torus.displacementCoordinate i
          (displacement 0 z.2 (realizedCount z.1 (T * U))) : ℝ) := by
  have hs : 0 ≤ (T : ℝ) * (U : ℝ) := mul_nonneg T.2 U.2
  have hreal : Real.toNNReal ((T : ℝ) * (U : ℝ)) = T * U := by
    apply Subtype.ext
    exact Real.coe_toNNReal _ hs
  simp only [scaledSquareIceEvaluation_apply, startEndTime_true]
  rw [scaledSquareIcePath_end_of_ne_zero hT]
  change planarCoordinate i ((paperSpatialScale sbar T)⁻¹ •
    SquareIce.euclideanEmbed (quenchedContinuousPath 0 z ((T : ℝ) * (U : ℝ)))) = _
  rw [quenchedContinuousPath_eq_walkState_realizedCount_of_nonneg 0 z hs, hreal]
  fin_cases i <;>
    simp [planarCoordinate, SquareIce.euclideanEmbed, displacement,
      Environment.Torus.displacementCoordinate]

private lemma quenchedTerminalCross_one_eq
    (sbar : ℝ → ℝ) {T : ℝ≥0} (hT : T ≠ 0) (i j : Axis)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    quenchedTerminalCross sbar 1 T i j z =
      (paperSpatialScale sbar T)⁻¹ ^ 2 *
        displacementSecondMomentEntry i j
          (displacement 0 z.2 (realizedCount z.1 T)) := by
  rw [quenchedTerminalCross, planarCoordinate_quenchedTerminal_end sbar hT i z,
    planarCoordinate_quenchedTerminal_end sbar hT j z]
  simp only [mul_one, displacementSecondMomentEntry]
  ring

private lemma realizedCount_law_clockRate_cov (t : ℝ≥0) :
    rateTwoGapLaw.map (fun g => realizedCount g t) =
      Po(clockRate (t : ℝ) t.2) := by
  rw [(hasLaw_realizedCount t).map_eq]
  congr 1

private lemma map_quenchedClockPair
    (ω : Environment) (start : Lattice) (t : ℝ≥0) :
    (independentQuenchedLaw ω start).map
        (fun z => (realizedCount z.1 t, z.2)) =
      jointClockSkeletonLaw ω start (t : ℝ) t.2 := by
  unfold independentQuenchedLaw jointClockSkeletonLaw
  rw [← realizedCount_law_clockRate_cov]
  calc
    (rateTwoGapLaw.prod (skeletonLaw ω start)).map
        (fun z => (realizedCount z.1 t, z.2)) =
        (rateTwoGapLaw.prod (skeletonLaw ω start)).map
          (Prod.map (fun g => realizedCount g t) id) := rfl
    _ = (rateTwoGapLaw.map (fun g => realizedCount g t)).prod
        ((skeletonLaw ω start).map id) :=
      (Measure.map_prod_map rateTwoGapLaw (skeletonLaw ω start)
        (ContinuousNaturalFiltration.measurable_realizedCount t) measurable_id).symm
    _ = _ := by rw [Measure.map_id]

private lemma map_quenchedSubordinatedDisplacement
    (ω : Environment) (start : Lattice) (t : ℝ≥0) :
    (independentQuenchedLaw ω start).map
        (fun z => displacement start z.2 (realizedCount z.1 t)) =
      timeDisplacementLaw ω start (t : ℝ) t.2 := by
  unfold timeDisplacementLaw
  rw [← map_quenchedClockPair]
  have hp : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      (realizedCount z.1 t, z.2)) :=
    ((ContinuousNaturalFiltration.measurable_realizedCount t).comp
      measurable_fst).prodMk measurable_snd
  rw [Measure.map_map (measurable_subordinatedDisplacement start) hp]
  rfl


private lemma integral_quenchedTerminalCross_one
    (sbar : ℝ → ℝ) {T : ℝ≥0} (hT : T ≠ 0) (i j : Axis)
    (ω : Environment) :
    (∫ z, quenchedTerminalCross sbar 1 T i j z ∂independentQuenchedLaw ω 0) =
      (paperSpatialScale sbar T)⁻¹ ^ 2 *
        fullPlaneQuenchedSecondMomentEntry ω 0 (T : ℝ) i j := by
  calc
    (∫ z, quenchedTerminalCross sbar 1 T i j z ∂independentQuenchedLaw ω 0) =
        ∫ z, (paperSpatialScale sbar T)⁻¹ ^ 2 *
          displacementSecondMomentEntry i j
            (displacement 0 z.2 (realizedCount z.1 T)) ∂independentQuenchedLaw ω 0 := by
      apply integral_congr_ae
      filter_upwards with z
      exact quenchedTerminalCross_one_eq sbar hT i j z
    _ = (paperSpatialScale sbar T)⁻¹ ^ 2 *
        ∫ z, displacementSecondMomentEntry i j
          (displacement 0 z.2 (realizedCount z.1 T)) ∂independentQuenchedLaw ω 0 := by
      rw [integral_const_mul]
    _ = _ := by
      unfold fullPlaneQuenchedSecondMomentEntry
      simp only [TorusWalk.timeCut,
        max_eq_left (by positivity : (0 : ℝ) ≤ (T : ℝ))]
      rw [← map_quenchedSubordinatedDisplacement]
      have hp : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
          (realizedCount z.1 T, z.2)) :=
        ((ContinuousNaturalFiltration.measurable_realizedCount T).comp
          measurable_fst).prodMk measurable_snd
      have hf : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
          displacement 0 z.2 (realizedCount z.1 T)) := by
        simpa only [Function.comp_def] using (measurable_subordinatedDisplacement 0).comp hp
      rw [integral_map hf.aemeasurable
        (measurable_displacementSecondMomentEntry i j).aestronglyMeasurable]

private lemma integral_annealed_quenchedTerminalCross_one
    (D : StationaryModel) (sbar : ℝ → ℝ) (T : ℝ≥0) (i j : Axis) :
    (∫ z, annealedTerminalCross sbar 1 T i j z ∂independentAnnealedLaw D 0) =
      ∫ ω, ∫ z, quenchedTerminalCross sbar 1 T i j z
        ∂independentQuenchedLaw ω 0 ∂D.π := by
  let Φ := quenchedTerminalCross sbar 1 T i j
  have hΦ : StronglyMeasurable Φ := stronglyMeasurable_quenchedTerminalCross sbar 1 T i j
  have hInt : Integrable (fun z => Φ (dropAnnealedEnvironment z))
      (independentAnnealedLaw D 0) := by
    change Integrable (annealedTerminalCross sbar 1 T i j)
      (independentAnnealedLaw D 0)
    exact integrable_annealedTerminalCross_cov D sbar 1 T i j
  change (∫ z, Φ (dropAnnealedEnvironment z) ∂independentAnnealedLaw D 0) = _
  rw [← integral_map measurable_dropAnnealedEnvironment.aemeasurable
    hΦ.aestronglyMeasurable]
  rw [map_dropAnnealedEnvironment_independentAnnealedLaw]
  rw [Measure.comp_eq_comp_const_apply]
  have hcomp : Integrable Φ
      (((quenchedClockSkeletonKernel 0) ∘ₖ Kernel.const Unit D.π) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    rw [← map_dropAnnealedEnvironment_independentAnnealedLaw]
    exact (integrable_map_measure hΦ.aestronglyMeasurable
      measurable_dropAnnealedEnvironment.aemeasurable).2 hInt
  rw [Kernel.integral_comp hcomp]
  simp only [Kernel.const_apply, quenchedClockSkeletonKernel_apply]
  rfl

/-- Exact horizon-one identification of the transported terminal-product
expectation with the literal normalized uncentred covariance entry.  It holds
on every fibre, including the regular-clock fallback; no AE reconstruction is
used. -/
theorem integral_annealedTerminalCross_one_eq_normalized
    (D : StationaryModel) (sbar : ℝ → ℝ) {T : ℝ≥0} (hT : T ≠ 0) (i j : Axis) :
    (∫ z, annealedTerminalCross sbar 1 T i j z ∂independentAnnealedLaw D 0) =
      normalizedFullPlaneAnnealedSecondMomentEntry D 0
        (paperSpatialScale sbar T) (T : ℝ) i j := by
  rw [integral_annealed_quenchedTerminalCross_one]
  simp_rw [integral_quenchedTerminalCross_one sbar hT]
  rw [integral_const_mul]
  rfl

/-- Quenched path convergence plus a uniform bound on the **actual** terminal
product-square moments gives the literal `NormalizedIdentityCovariance`.
This is the paper's direct endpoint-to-`qcov` definition, not a restatement of
that definition and not a deduction from the divergent raw-count majorant. -/
theorem normalizedIdentityCovariance_of_terminal_product_sq_bounds
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (hquenched : ∀ᵐ ω ∂D.π, QuenchedLocalJ1Convergence D sbar M ω 0)
    {S : ℝ} (hS : 0 ≤ S)
    (hbound : ∀ (i j : Axis) (T : ℝ≥0),
      (∫ z, ‖annealedTerminalCross sbar 1 T i j z‖ ^ 2
        ∂independentAnnealedLaw D 0) ≤ S) :
    NormalizedIdentityCovariance D sbar 0 := by
  intro i j
  have hterm := tendsto_integral_annealedTerminalCross_of_integral_norm_sq_le
    D sbar M hquenched 1 i j hS
    (fun T => integrable_annealedTerminalCross_norm_sq D sbar 1 T i j)
    (hbound i j)
  have heq : (fun T : ℝ≥0 =>
      normalizedFullPlaneAnnealedSecondMomentEntry D 0
        (paperSpatialScale sbar T) (T : ℝ) i j) =ᶠ[atTop]
      (fun T => ∫ z, annealedTerminalCross sbar 1 T i j z
        ∂independentAnnealedLaw D 0) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
    exact (integral_annealedTerminalCross_one_eq_normalized D sbar
      (pos_iff_ne_zero.mp hT) i j).symm
  simpa using hterm.congr' heq.symm

end
end SquareIce.FullPlaneWalk.QuenchedJ1
