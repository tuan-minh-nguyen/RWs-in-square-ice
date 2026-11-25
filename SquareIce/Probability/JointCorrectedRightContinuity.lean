/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.NormalizedContinuousRealObservationMaximal
import Mathlib.MeasureTheory.Integral.Indicator

set_option maxHeartbeats 800000

/-!
# Right-continuity of the actual corrected observation

Pathwise right-continuity gives convergence in measure for the joint corrected
vector.  For a real continuous-linear observation of a corrected increment,
the already proved finite-horizon Doob L2 bound also supplies a dominating
running maximum.  Dominated convergence therefore gives right-continuity in
L2.  No right-continuity of the natural filtration is assumed or proved.
-/

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk.ContinuousCorrectedRightContinuity

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.ContinuousTimeMaximal
open SquareIce.FullPlaneWalk.ContinuousRealObservationMaximal
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

/-- A finite-measure version of almost-every convergence implies convergence
in measure, along an arbitrary countably generated filter.  This helper is
kept private; the exported results concern the actual corrected process. -/
private lemma tendstoInMeasure_of_ae_tendsto_filter
    {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω → E} {Y : Ω → E}
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (hlim : ∀ᵐ z ∂μ, Tendsto (fun i => X i z) l (𝓝 (Y z))) :
    TendstoInMeasure μ X l Y := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hmeas (i : ι) : MeasurableSet {z | ε ≤ dist (X i z) (Y z)} :=
    measurableSet_le measurable_const ((hX i).dist hY)
  have hevent : ∀ᵐ z ∂μ, ∀ᶠ i in l,
      (z ∈ {z | ε ≤ dist (X i z) (Y z)}) ↔ z ∈ (∅ : Set Ω) := by
    filter_upwards [hlim] with z hz
    have hd : Tendsto (fun i => dist (X i z) (Y z)) l (𝓝 0) := by
      have hc : Tendsto (fun _ : ι => Y z) l (𝓝 (Y z)) := tendsto_const_nhds
      simpa using hz.dist hc
    filter_upwards [hd (Iio_mem_nhds hε)] with i hi
    simp only [mem_empty_iff_false, iff_false]
    exact not_le.mpr hi
  simpa only [measure_empty] using
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
      (μ := μ) (A := (∅ : Set Ω)) l MeasurableSet.empty hmeas hevent)

/-- The real observation used below; it is the literal Wave 77 shifted
normalized observation, not a new stochastic process or modification. -/
private noncomputable def realObservation
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s t : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  a⁻¹ • L (realizedCorrectedVectorIncrement F ω start s (s + t) z i)

private lemma measurable_realObservation
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s t : ℝ≥0) :
    Measurable (realObservation a L i F ω start s t) := by
  let E : EuclideanSpace ℂ Axis →L[ℝ] ℝ :=
    L.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i)
  have hD : Measurable (realizedCorrectedVectorIncrement F ω start s (s + t)) :=
    (measurable_realizedCorrectedVectorProcess F ω start (s + t)).sub
      (measurable_realizedCorrectedVectorProcess F ω start s)
  exact (E.continuous.measurable.comp hD).const_smul a⁻¹

private lemma continuousWithinAt_realObservation_Ioi
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ≥0)
    (z : QuenchedSpace) (t : ℝ≥0) :
    ContinuousWithinAt (fun u => realObservation a L i F ω start s u z)
      (Set.Ioi t) t := by
  have hp := continuousWithinAt_realizedCorrectedVectorProcess_Ioi F ω start z (s + t)
  have hshift : ContinuousWithinAt
      (fun u : ℝ≥0 => realizedCorrectedVectorProcess F ω start (s + u) z)
      (Set.Ioi t) t := by
    exact hp.comp (continuousWithinAt_const.add continuousWithinAt_id)
      (fun u hu => add_lt_add_right hu s)
  have hD : ContinuousWithinAt (fun u : ℝ≥0 =>
      realizedCorrectedVectorIncrement F ω start s (s + u) z) (Set.Ioi t) t := by
    exact hshift.sub continuousWithinAt_const
  have hcoord := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i).continuous.continuousAt.comp_continuousWithinAt hD
  have hreal := L.continuous.continuousAt.comp_continuousWithinAt hcoord
  exact hreal.const_smul a⁻¹

/-- **Actual joint corrected vector: right-continuity in measure.**  Every
sample path is right-continuous, and every fixed-time vector is measurable.
This is not an assertion that the joint natural filtration is right-continuous. -/
theorem tendstoInMeasure_realizedCorrectedVectorProcess_right
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (t : ℝ≥0) :
    TendstoInMeasure (independentQuenchedLaw ω start)
      (realizedCorrectedVectorProcess F ω start) (𝓝[>] t)
      (realizedCorrectedVectorProcess F ω start t) := by
  apply tendstoInMeasure_of_ae_tendsto_filter
    (fun r => measurable_realizedCorrectedVectorProcess F ω start r)
    (measurable_realizedCorrectedVectorProcess F ω start t)
  exact .of_forall fun z => continuousWithinAt_realizedCorrectedVectorProcess_Ioi
    F ω start z t

/-- **L2 right-continuity of an actual real corrected observation.**  The
running-maximum bound on `[0,t+1]` is the dominating variable.  Thus no extra
moment, cutoff, domination or filtration hypothesis is retained. -/
theorem tendsto_eLpNorm_two_realObservation_right
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s t : ℝ≥0) :
    Tendsto (fun r => eLpNorm
      ((fun z => a⁻¹ • L (realizedCorrectedVectorIncrement
          F ω start s (s + r) z i)) -
       (fun z => a⁻¹ • L (realizedCorrectedVectorIncrement
          F ω start s (s + t) z i)))
      2 (independentQuenchedLaw ω start)) (𝓝[>] t) (𝓝 0) := by
  change Tendsto (fun r => eLpNorm
    (realObservation a L i F ω start s r - realObservation a L i F ω start s t)
    2 (independentQuenchedLaw ω start)) (𝓝[>] t) (𝓝 0)
  let P := independentQuenchedLaw ω start
  let Y : ℝ≥0 → QuenchedSpace → ℝ := realObservation a L i F ω start s
  let M : QuenchedSpace → ℝ≥0∞ := fun z =>
    ⨆ u ≤ t + 1, ENNReal.ofReal ‖Y u z‖ ^ 2
  let G : ℝ≥0 → QuenchedSpace → ℝ≥0∞ := fun r z => ‖Y r z - Y t z‖ₑ ^ 2
  have hmax := lintegral_iSup_ofReal_norm_sq_normalizedCorrectedRealObservation_le
    a L i F ω start s (t + 1)
  change (∫⁻ z, M z ∂P) ≤
    4 * ENNReal.ofReal (∫ z, (Y (t + 1) z) ^ 2 ∂P) at hmax
  have hMfin : (∫⁻ z, M z ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) hmax
  have hboundfin : (∫⁻ z, 4 * M z ∂P) ≠ ∞ := by
    rw [lintegral_const_mul' 4 M (by norm_num)]
    exact ENNReal.mul_ne_top (by norm_num) hMfin
  have hsmall : ∀ᶠ r in 𝓝[>] t, r ≤ t + 1 := by
    apply mem_of_superset (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t)))
    intro r hr
    change r < t + 1 at hr
    exact hr.le
  have hGmeas : ∀ᶠ r in 𝓝[>] t, Measurable (G r) := by
    exact .of_forall fun r => (((measurable_realObservation a L i F ω start s r).sub
      (measurable_realObservation a L i F ω start s t)).enorm.pow_const 2)
  have hGbound : ∀ᶠ r in 𝓝[>] t, ∀ᵐ z ∂P, G r z ≤ 4 * M z := by
    filter_upwards [hsmall] with r hr
    filter_upwards with z
    have hMr : ENNReal.ofReal ‖Y r z‖ ^ 2 ≤ M z :=
      le_iSup₂_of_le r hr le_rfl
    have hMt : ENNReal.ofReal ‖Y t z‖ ^ 2 ≤ M z :=
      le_iSup₂_of_le t (by simp) le_rfl
    have htri : ‖Y r z - Y t z‖ ^ 2 ≤
        2 * ‖Y r z‖ ^ 2 + 2 * ‖Y t z‖ ^ 2 := by
      have hsq : ‖Y r z - Y t z‖ ^ 2 ≤ (‖Y r z‖ + ‖Y t z‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
          (norm_sub_le _ _)
      nlinarith [sq_nonneg (‖Y r z‖ - ‖Y t z‖)]
    change ‖Y r z - Y t z‖ₑ ^ 2 ≤ 4 * M z
    rw [← ofReal_norm]
    calc
      ENNReal.ofReal ‖Y r z - Y t z‖ ^ 2 =
          ENNReal.ofReal (‖Y r z - Y t z‖ ^ 2) :=
        (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
      _ ≤ ENNReal.ofReal (2 * ‖Y r z‖ ^ 2 + 2 * ‖Y t z‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal htri
      _ = 2 * ENNReal.ofReal ‖Y r z‖ ^ 2 + 2 * ENNReal.ofReal ‖Y t z‖ ^ 2 := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
        norm_num
      _ ≤ 2 * M z + 2 * M z := add_le_add
        (mul_le_mul_of_nonneg_left hMr (by norm_num))
        (mul_le_mul_of_nonneg_left hMt (by norm_num))
      _ = 4 * M z := by rw [← add_mul]; norm_num
  have hGlim : ∀ᵐ z ∂P, Tendsto (fun r => G r z) (𝓝[>] t) (𝓝 0) := by
    filter_upwards with z
    have hp := continuousWithinAt_realObservation_Ioi a L i F ω start s z t
    have hD : ContinuousWithinAt (fun r => Y r z - Y t z) (Set.Ioi t) t := by
      exact hp.sub continuousWithinAt_const
    have hc := ENNReal.Tendsto.pow (n := 2) hD.enorm
    simpa [G, Y, Pi.sub_apply] using hc
  have hDCT : Tendsto (fun r => ∫⁻ z, G r z ∂P) (𝓝[>] t) (𝓝 0) := by
    simpa using tendsto_lintegral_filter_of_dominated_convergence
      (4 * M) hGmeas hGbound hboundfin hGlim
  have hrpow := Tendsto.ennrpow_const (1 / 2 : ℝ) hDCT
  change Tendsto (fun r => eLpNorm (Y r - Y t) 2 P) (𝓝[>] t) (𝓝 0)
  simpa only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞), ENNReal.toReal_ofNat,
    one_div, G, Pi.sub_apply, ← ofReal_norm, ENNReal.rpow_two,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] using hrpow

/-- In-measure right-continuity is the corresponding necessary condition in
the LevyStochCalc modified-martingale port.  Here it follows from the proved
L2 statement, rather than from an assumed filtration instance. -/
theorem tendstoInMeasure_realObservation_right
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s t : ℝ≥0) :
    TendstoInMeasure (independentQuenchedLaw ω start)
      (fun r z => a⁻¹ • L (realizedCorrectedVectorIncrement
        F ω start s (s + r) z i)) (𝓝[>] t)
      (fun z => a⁻¹ • L (realizedCorrectedVectorIncrement
        F ω start s (s + t) z i)) := by
  change TendstoInMeasure (independentQuenchedLaw ω start)
    (realObservation a L i F ω start s) (𝓝[>] t)
    (realObservation a L i F ω start s t)
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (fun r => (measurable_realObservation a L i F ω start s r).aestronglyMeasurable)
    (measurable_realObservation a L i F ω start s t).aestronglyMeasurable
  exact tendsto_eLpNorm_two_realObservation_right a L i F ω start s t

end

end SquareIce.FullPlaneWalk.ContinuousCorrectedRightContinuity
