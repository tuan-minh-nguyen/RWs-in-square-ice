/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.NormalizedContinuousRealObservationMaximal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Deterministic-cutoff approximation of a corrected real observation

The actual real observation stopped at a later deterministic time differs from
an earlier stopped version only through the genuine corrected increment over
the intervening window. Wave 77's continuous-time maximal estimate therefore
controls the uniform error of the two stopped paths by the terminal second
moment. Along any bounded sequence of cutoffs decreasing to a fixed time,
pathwise right continuity and an integrable countable maximal dominator make
that terminal second moment tend to zero. Consequently the stopped paths
converge in mean-square uniform path error on every fixed horizon.

This is an `L²`-supremum approximation theorem, not pathwise uniform or `J₁`
convergence. It supplies no simple-step path construction, predictable
bracket, oscillation modulus, tightness theorem or FCLT.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

set_option maxHeartbeats 1000000

namespace SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.ContinuousTimeMaximal
open SquareIce.FullPlaneWalk.ContinuousRealObservationMaximal
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.FiniteGridMaximal

/-- A real continuous-linear observation of the actual normalized corrected
coordinate at a nonnegative real time. -/
noncomputable def normalizedContinuousRealObservation
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (t : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  a⁻¹ • L (realizedCorrectedVectorProcess F ω start t z i)

/-- The same observation stopped at the deterministic cutoff `r`. -/
noncomputable def stoppedNormalizedContinuousRealObservation
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (r t : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  normalizedContinuousRealObservation a L i F ω start (min r t) z

private lemma normalizedContinuousRealObservation_sub
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s t : ℝ≥0) (z : QuenchedSpace) :
    normalizedContinuousRealObservation a L i F ω start t z -
        normalizedContinuousRealObservation a L i F ω start s z =
      a⁻¹ • L (realizedCorrectedVectorIncrement F ω start s t z i) := by
  simp [normalizedContinuousRealObservation, realizedCorrectedVectorIncrement,
    map_sub]
  ring

private lemma continuousWithinAt_normalizedContinuousRealObservation_Ioi
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : QuenchedSpace) (t : ℝ≥0) :
    ContinuousWithinAt (fun u => normalizedContinuousRealObservation a L i F ω start u z)
      (Set.Ioi t) t := by
  have hp := continuousWithinAt_realizedCorrectedVectorProcess_Ioi F ω start z t
  have hcoord := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i).continuous.continuousAt.comp_continuousWithinAt hp
  have hreal := L.continuous.continuousAt.comp_continuousWithinAt hcoord
  change ContinuousWithinAt (fun u => a⁻¹ • L
    (realizedCorrectedVectorProcess F ω start u z i)) (Set.Ioi t) t
  exact hreal.const_smul a⁻¹

/-- Every deterministic stopping of the observation remains right-continuous.
No claim is made here about left limits or uniformity in the cutoff. -/
theorem continuousWithinAt_stoppedNormalizedContinuousRealObservation_Ioi
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : QuenchedSpace) (r t : ℝ≥0) :
    ContinuousWithinAt
      (fun u => stoppedNormalizedContinuousRealObservation a L i F ω start r u z)
      (Set.Ioi t) t := by
  rcases lt_or_ge t r with htr | hrt
  · have heq : (fun u => stoppedNormalizedContinuousRealObservation a L i F ω start r u z) =ᶠ[𝓝[>] t]
        fun u => normalizedContinuousRealObservation a L i F ω start u z := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htr)] with u hu
      simp [stoppedNormalizedContinuousRealObservation, min_eq_right (Set.mem_Iio.mp hu).le]
    exact (continuousWithinAt_normalizedContinuousRealObservation_Ioi
      a L i F ω start z t).congr_of_eventuallyEq heq (by
        simp [stoppedNormalizedContinuousRealObservation, min_eq_right htr.le])
  · have heq : (fun u => stoppedNormalizedContinuousRealObservation a L i F ω start r u z) =ᶠ[𝓝[>] t]
        fun _ => normalizedContinuousRealObservation a L i F ω start r z := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp [stoppedNormalizedContinuousRealObservation, min_eq_left (hrt.trans hu.le)]
    exact continuousWithinAt_const.congr_of_eventuallyEq heq (by
      simp [stoppedNormalizedContinuousRealObservation, min_eq_left hrt])

private lemma iSup_stopped_sub_le_iSup_increment
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {t r : ℝ≥0} (htr : t ≤ r)
    (T : ℝ≥0) (z : QuenchedSpace) :
    (⨆ u ≤ T, ENNReal.ofReal ‖stoppedNormalizedContinuousRealObservation
          a L i F ω start r u z - stoppedNormalizedContinuousRealObservation
          a L i F ω start t u z‖ ^ 2) ≤
      ⨆ v ≤ r - t, ENNReal.ofReal ‖a⁻¹ • L
        (realizedCorrectedVectorIncrement F ω start t (t + v) z i)‖ ^ 2 := by
  refine iSup₂_le fun u _hu => ?_
  simp only [stoppedNormalizedContinuousRealObservation]
  rcases le_total u t with hut | htu
  · simp [min_eq_right (hut.trans htr), min_eq_right hut]
  · rw [show min t u = t from min_eq_left htu]
    rcases le_total u r with hur | hru
    · rw [show min r u = u from min_eq_right hur]
      rw [normalizedContinuousRealObservation_sub]
      exact le_iSup₂_of_le (u - t) (tsub_le_tsub_right hur t) (by
        rw [add_tsub_cancel_of_le htu])
    · rw [show min r u = r from min_eq_left hru]
      rw [normalizedContinuousRealObservation_sub]
      exact le_iSup₂_of_le (r - t) le_rfl (by
        rw [add_tsub_cancel_of_le htr])

/-- The mean-square uniform error between two deterministic stopped paths is
bounded by four times the terminal second moment on the intervening window. -/
theorem lintegral_iSup_stoppedNormalizedContinuousRealObservation_sub_le
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {t r : ℝ≥0} (htr : t ≤ r) (T : ℝ≥0) :
    (∫⁻ z, ⨆ u ≤ T, ENNReal.ofReal ‖stoppedNormalizedContinuousRealObservation
          a L i F ω start r u z - stoppedNormalizedContinuousRealObservation
          a L i F ω start t u z‖ ^ 2 ∂independentQuenchedLaw ω start) ≤
      4 * ENNReal.ofReal (∫ z, (a⁻¹ • L
        (realizedCorrectedVectorIncrement F ω start t r z i)) ^ 2
        ∂independentQuenchedLaw ω start) := by
  calc
    _ ≤ ∫⁻ z, ⨆ v ≤ r - t, ENNReal.ofReal ‖a⁻¹ • L
        (realizedCorrectedVectorIncrement F ω start t (t + v) z i)‖ ^ 2
        ∂independentQuenchedLaw ω start := by
      exact lintegral_mono (iSup_stopped_sub_le_iSup_increment
        a L i F ω start htr T)
    _ ≤ _ := by
      simpa only [add_tsub_cancel_of_le htr] using
        (lintegral_iSup_ofReal_norm_sq_normalizedCorrectedRealObservation_le
          a L i F ω start t (r - t))

private lemma tendsto_integral_sq_normalizedContinuousRealObservation_sub_of_sequence
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (t : ℝ≥0) (r : ℕ → ℝ≥0)
    (htr : ∀ n, t < r n) (hrone : ∀ n, r n ≤ t + 1)
    (hr : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => ∫ z, (normalizedContinuousRealObservation a L i F ω start (r n) z -
        normalizedContinuousRealObservation a L i F ω start t z) ^ 2
      ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
  let P := independentQuenchedLaw ω start
  let Y : ℝ≥0 → QuenchedSpace → ℝ := normalizedContinuousRealObservation a L i F ω start
  let G : ℕ → QuenchedSpace → ℝ := fun n z => (Y (r n) z - Y t z) ^ 2
  let M : QuenchedSpace → ℝ≥0∞ := fun z =>
    ⨆ n, ENNReal.ofReal ‖Y (r n) z - Y t z‖ ^ 2
  have hYmeas (u : ℝ≥0) : Measurable (Y u) := by
    have hm : Measurable (fun z => realizedCorrectedVectorProcess F ω start u z i) :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i).measurable.comp
        (measurable_realizedCorrectedVectorProcess F ω start u)
    change Measurable (fun z => a⁻¹ • L (realizedCorrectedVectorProcess F ω start u z i))
    exact (L.measurable.comp hm).const_smul a⁻¹
  have hMmeas : Measurable M := by
    apply Measurable.iSup
    intro n
    exact ((hYmeas (r n)).sub (hYmeas t)).norm.ennreal_ofReal.pow_const 2
  have hM_le : (∫⁻ z, M z ∂P) ≤ 4 * ENNReal.ofReal (∫ z, (a⁻¹ • L
      (realizedCorrectedVectorIncrement F ω start t (t + 1) z i)) ^ 2 ∂P) := by
    calc
      _ ≤ ∫⁻ z, ⨆ v ≤ 1, ENNReal.ofReal ‖a⁻¹ • L
          (realizedCorrectedVectorIncrement F ω start t (t + v) z i)‖ ^ 2 ∂P := by
        apply lintegral_mono
        intro z
        refine iSup_le fun n => ?_
        have hdiff : Y (r n) z - Y t z = a⁻¹ • L
            (realizedCorrectedVectorIncrement F ω start t (r n) z i) :=
          normalizedContinuousRealObservation_sub a L i F ω start t (r n) z
        rw [hdiff]
        refine le_iSup₂_of_le (r n - t) (by
          simpa using tsub_le_tsub_right (hrone n) t) ?_
        rw [add_tsub_cancel_of_le (htr n).le]
      _ ≤ _ := lintegral_iSup_ofReal_norm_sq_normalizedCorrectedRealObservation_le
        a L i F ω start t 1
  have hMfin : (∫⁻ z, M z ∂P) ≠ ∞ := by
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hM_le
  have hMint : Integrable (fun z => (M z).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hMmeas.aemeasurable hMfin
  have hGmeas (n : ℕ) : AEStronglyMeasurable (G n) P := by
    exact (((hYmeas (r n)).sub (hYmeas t)).pow_const 2).aestronglyMeasurable
  have hGbound (n : ℕ) : ∀ᵐ z ∂P, ‖G n z‖ ≤ (M z).toReal := by
    filter_upwards [ae_lt_top hMmeas hMfin] with z hz
    have hle : ENNReal.ofReal ‖Y (r n) z - Y t z‖ ^ 2 ≤ M z :=
      le_iSup (fun k => ENNReal.ofReal ‖Y (r k) z - Y t z‖ ^ 2) n
    have hreal := ENNReal.toReal_mono hz.ne hle
    change |(Y (r n) z - Y t z) ^ 2| ≤ (M z).toReal
    rw [abs_of_nonneg (sq_nonneg _)]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.norm_eq_abs, sq_abs] at hreal
    exact hreal
  have hrt : Tendsto r atTop (𝓝[>] t) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hr, .of_forall htr⟩
  have hGlim : ∀ᵐ z ∂P, Tendsto (fun n => G n z) atTop (𝓝 0) := by
    filter_upwards with z
    have hc : Tendsto (fun n => Y (r n) z) atTop (𝓝 (Y t z)) := by
      exact (continuousWithinAt_normalizedContinuousRealObservation_Ioi
        a L i F ω start z t).tendsto.comp hrt
    have hconst : Tendsto (fun _ : ℕ => Y t z) atTop (𝓝 (Y t z)) := tendsto_const_nhds
    have hsq := (hc.sub hconst).pow 2
    simpa only [G, sub_self, zero_pow (by norm_num : 2 ≠ 0)] using hsq
  have hmain := tendsto_integral_of_dominated_convergence (fun z => (M z).toReal)
    hGmeas hMint hGbound hGlim
  simpa only [G, Y, integral_zero] using hmain

/-- Along bounded deterministic cutoffs decreasing to `t`, the stopped paths
converge to the `t`-stopped path in mean-square uniform error on any common
horizon. The bound on `r` by `t+1` supplies the integrable dominator. -/
theorem tendsto_lintegral_iSup_stoppedNormalizedContinuousRealObservation_sub
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (t T : ℝ≥0) (r : ℕ → ℝ≥0)
    (htr : ∀ n, t < r n) (hrone : ∀ n, r n ≤ t + 1)
    (hr : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => ∫⁻ z, ⨆ u ≤ T, ENNReal.ofReal ‖
        stoppedNormalizedContinuousRealObservation a L i F ω start (r n) u z -
        stoppedNormalizedContinuousRealObservation a L i F ω start t u z‖ ^ 2
      ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
  let P := independentQuenchedLaw ω start
  have hterm := tendsto_integral_sq_normalizedContinuousRealObservation_sub_of_sequence
    a L i F ω start t r htr hrone hr
  have hupper : Tendsto (fun n => 4 * ENNReal.ofReal (∫ z, (a⁻¹ • L
      (realizedCorrectedVectorIncrement F ω start t (r n) z i)) ^ 2 ∂P)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => ∫ z, (a⁻¹ • L
        (realizedCorrectedVectorIncrement F ω start t (r n) z i)) ^ 2 ∂P) atTop (𝓝 0) := by
      simpa only [← normalizedContinuousRealObservation_sub] using hterm
    have hof := ENNReal.tendsto_ofReal ht
    have hmul := ENNReal.Tendsto.const_mul hof (Or.inr (by norm_num : (4 : ℝ≥0∞) ≠ ∞))
    simpa using hmul
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro n
    exact bot_le
  · intro n
    exact lintegral_iSup_stoppedNormalizedContinuousRealObservation_sub_le
      a L i F ω start (htr n).le T

end

end SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff
