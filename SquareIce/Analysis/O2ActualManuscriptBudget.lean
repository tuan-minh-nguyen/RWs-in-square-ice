import SquareIce.Analysis.O2ActualJointOccupation

/-!
# Finite `L⁸` budgets for the actual low-frequency occupation estimate

The common measurable representative is fixed in `O2ActualPhaseCurrent`.
This module identifies its real-part and incident-current eighth moments
with the corresponding `L⁸` norms.  The backward incident terms are
transported by the existing measure-preserving augmented translations.
No budget comparison is assumed.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.Analysis.O2ActualManuscriptBudget

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.Analysis.O2ActualPhaseCurrent
open SquareIce.Analysis.O2ActualScalarOccupation
open SquareIce.Analysis.O2ActualJointOccupation
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2DiscreteEighthMoment
open SquareIce.Analysis.O2QLowEight
open SquareIce.Analysis.CumulativePhysicalOrthogonality

noncomputable section

/-- The eighth power of an `L⁸` norm is its real eighth moment. -/
theorem norm_toLp_pow_eight {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (hf : MemLp f 8 μ) :
    ‖hf.toLp f‖ ^ 8 = ∫ x, f x ^ 8 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm
    (by norm_num : (8 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  let I : ℝ := ∫ x, ‖f x‖ ^ 8 ∂μ
  have hI : 0 ≤ I := integral_nonneg fun x => by positivity
  have hr : 0 ≤ I ^ (8 : ℝ)⁻¹ := Real.rpow_nonneg hI _
  change (ENNReal.ofReal (I ^ (8 : ℝ)⁻¹)).toReal ^ 8 = ∫ x, f x ^ 8 ∂μ
  rw [ENNReal.toReal_ofReal hr, ← Real.rpow_natCast, ← Real.rpow_mul hI]
  norm_num
  apply integral_congr_ae
  filter_upwards [] with x
  rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]

private theorem ae_potentialRep (D : StationaryModel) (w : Lp ℂ 8 (law D)) :
    (w : Ω → ℂ) =ᵐ[law D] potentialRep D w :=
  (Lp.aestronglyMeasurable w).aemeasurable.ae_eq_mk

private theorem measurable_potentialRep (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) : Measurable (potentialRep D w) :=
  (Lp.aestronglyMeasurable w).aemeasurable.measurable_mk

private theorem memLp_potentialRep (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) : MemLp (potentialRep D w) 8 (law D) :=
  (memLp_congr_ae (ae_potentialRep D w)).mp (Lp.memLp w)

/-- The real-part scalar budget is bounded by the eighth power of the
original complex `L⁸` norm. -/
theorem integral_phaseScalarRep_pow_eight_le
    (D : StationaryModel) (w : Lp ℂ 8 (law D)) :
    (∫ x, phaseScalarRep D w x ^ 8 ∂law D) ≤ ‖w‖ ^ 8 := by
  let f := phaseScalarRep D w
  have hf : MemLp f 8 (law D) := (memLp_potentialRep D w).re
  rw [← norm_toLp_pow_eight f hf]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 8
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hf.coeFn_toLp, ae_potentialRep D w] with x hfx hx
  rw [hfx, hx]
  simpa only [f, phaseScalarRep, RCLike.re_to_complex] using
    RCLike.norm_re_le_norm (potentialRep D w x)

/-- The real forward increment of the same measurable representative.
This is definitionally the private current used by `phaseCurrentBudget`. -/
private def realIncrement (D : StationaryModel) (w : Lp ℂ 8 (law D))
    (i : Axis) (x : Ω) : ℝ :=
  (potentialRep D w (augTranslate (step i) x) - potentialRep D w x).re

private theorem measurable_realIncrement (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (i : Axis) : Measurable (realIncrement D w i) :=
  Complex.measurable_re.comp
    (((measurable_potentialRep D w).comp (measurable_augTranslate (step i))).sub
      (measurable_potentialRep D w))

private theorem memLp_realIncrement (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (i : Axis) : MemLp (realIncrement D w i) 8 (law D) :=
  ((memLp_potentialRep D w).comp_measurePreserving
    (measurePreserving_augTranslate D (step i)) |>.sub
      (memLp_potentialRep D w)).re

private theorem ae_realIncrement (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (i : Axis) :
    realIncrement D w i =ᵐ[law D]
      fun x => ((translateLp D 8 (step i) w - w) x).re := by
  have hcomp := (measurePreserving_augTranslate D
    (step i)).quasiMeasurePreserving.ae_eq_comp (ae_potentialRep D w)
  filter_upwards [Lp.coeFn_sub (translateLp D 8 (step i) w) w,
    coeFn_translateLp D 8 (step i) w, ae_potentialRep D w, hcomp]
    with x hsub htrans hw hwcomp
  rw [hsub]
  change (potentialRep D w (augTranslate (step i) x) - potentialRep D w x).re =
    ((translateLp D 8 (step i) w) x - w x).re
  rw [htrans]
  simp only [Function.comp_apply] at hwcomp
  rw [hw, hwcomp]

private theorem norm_realIncrement_toLp_le (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (i : Axis) :
    ‖(memLp_realIncrement D w i).toLp (realIncrement D w i)‖ ≤
      ‖translateLp D 8 (step i) w - w‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(memLp_realIncrement D w i).coeFn_toLp,
    ae_realIncrement D w i] with x hfx hx
  rw [hfx, hx]
  simpa only [RCLike.re_to_complex] using
    RCLike.norm_re_le_norm ((translateLp D 8 (step i) w - w) x)

private theorem integral_realIncrement_pow_eight_le (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (i : Axis) :
    (∫ x, realIncrement D w i x ^ 8 ∂law D) ≤
      ‖translateLp D 8 (step i) w - w‖ ^ 8 := by
  rw [← norm_toLp_pow_eight _ (memLp_realIncrement D w i)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_realIncrement_toLp_le D w i) 8

private theorem integral_realIncrement_backward (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (i : Axis) :
    (∫ x, realIncrement D w i (augTranslate (-step i) x) ^ 8 ∂law D) =
      ∫ x, realIncrement D w i x ^ 8 ∂law D := by
  have hm := integral_map (μ := law D)
    (measurePreserving_augTranslate D (-step i)).measurable.aemeasurable
    (f := fun x => realIncrement D w i x ^ 8)
    (((measurable_realIncrement D w i).pow_const 8).aestronglyMeasurable)
  rw [(measurePreserving_augTranslate D (-step i)).map_eq] at hm
  exact hm.symm

private theorem real_norm_pow_eight (x : ℝ) : ‖x‖ ^ 8 = x ^ 8 := by
  rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]

private theorem integral_phaseCurrentBudget_pow_eight_le_incident
    (D : StationaryModel) (w : Lp ℂ 8 (law D)) :
    (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) ≤
      (4 : ℝ) ^ 7 * ∑ i : Axis,
        ((∫ x, realIncrement D w i x ^ 8 ∂law D) +
          ∫ x, realIncrement D w i (augTranslate (-step i) x) ^ 8 ∂law D) := by
  let A : Axis → Ω → ℝ := fun i x => ‖realIncrement D w i x‖ +
    ‖realIncrement D w i (augTranslate (-step i) x)‖
  let F : Axis → Ω → ℝ := fun i x => realIncrement D w i x ^ 8 +
    realIncrement D w i (augTranslate (-step i) x) ^ 8
  have hFint (i : Axis) : Integrable (F i) (law D) := by
    apply Integrable.add
    · exact integrable_eighth_power (memLp_realIncrement D w i)
    · exact integrable_eighth_power
        ((memLp_realIncrement D w i).comp_measurePreserving
          (measurePreserving_augTranslate D (-step i)))
  have hpoint (x : Ω) : (∑ i, A i x) ^ 8 ≤ (4 : ℝ) ^ 7 * ∑ i, F i x := by
    have houter := pow_sum_le_card_mul_sum_pow
      (s := (Finset.univ : Finset Axis)) (f := fun i => A i x)
      (fun i _hi => add_nonneg (norm_nonneg _) (norm_nonneg _)) 7
    calc
      (∑ i, A i x) ^ 8 ≤ (2 : ℝ) ^ 7 * ∑ i, A i x ^ 8 := by
        simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
          Nat.reduceAdd] using houter
      _ ≤ (2 : ℝ) ^ 7 * ∑ i, (2 : ℝ) ^ 7 * F i x := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro i hi
        calc
          A i x ^ 8 ≤ (2 : ℝ) ^ (8 - 1) *
              (‖realIncrement D w i x‖ ^ 8 +
                ‖realIncrement D w i (augTranslate (-step i) x)‖ ^ 8) :=
            (show Even 8 by norm_num).add_pow_le
          _ = (2 : ℝ) ^ 7 * F i x := by
            simp only [F, real_norm_pow_eight]
      _ = (4 : ℝ) ^ 7 * ∑ i, F i x := by
        rw [← Finset.mul_sum]
        ring
  have hRint : Integrable (fun x => (4 : ℝ) ^ 7 * ∑ i, F i x) (law D) :=
    (integrable_finsetSum Finset.univ (fun i _hi => hFint i)).const_mul _
  change (∫ x, (∑ i, A i x) ^ 8 ∂law D) ≤ _
  calc
    _ ≤ ∫ x, (4 : ℝ) ^ 7 * ∑ i, F i x ∂law D := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun x => by positivity
      · exact hRint
      · exact ae_of_all _ hpoint
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ
        (fun i _hi => hFint i)]
      apply congrArg ((4 : ℝ) ^ 7 * ·)
      apply Finset.sum_congr rfl
      intro i hi
      exact integral_add (integrable_eighth_power (memLp_realIncrement D w i))
        (integrable_eighth_power
          ((memLp_realIncrement D w i).comp_measurePreserving
            (measurePreserving_augTranslate D (-step i))))

/-- The whole incident-current budget has a finite two-axis `L⁸` bound.
The coefficient `2 * 4^7` comes from the four nonnegative incident terms;
real-part contraction costs no additional constant. -/
theorem integral_phaseCurrentBudget_pow_eight_le
    (D : StationaryModel) (w : Lp ℂ 8 (law D)) :
    (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) ≤
      (2 * (4 : ℝ) ^ 7) * ∑ i : Axis,
        ‖translateLp D 8 (step i) w - w‖ ^ 8 := by
  calc
    _ ≤ (4 : ℝ) ^ 7 * ∑ i : Axis,
        ((∫ x, realIncrement D w i x ^ 8 ∂law D) +
          ∫ x, realIncrement D w i (augTranslate (-step i) x) ^ 8 ∂law D) :=
      integral_phaseCurrentBudget_pow_eight_le_incident D w
    _ = (2 * (4 : ℝ) ^ 7) * ∑ i : Axis,
        ∫ x, realIncrement D w i x ^ 8 ∂law D := by
      simp_rw [integral_realIncrement_backward]
      simp_rw [← two_mul]
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i hi
      exact integral_realIncrement_pow_eight_le D w i

/-- The actual summed low-frequency whole-horizon estimate with the
manuscript logarithm to the eighth power.  All source, right-inverse and
norm conclusions of the accepted joint estimate are retained. -/
theorem exists_actual_summed_lowFrequency_manuscript_joint_occupation_bounds
    (D : StationaryModel) (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a : ℕ) :
    ∃ N₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ N₀, ∀ i : Fin 2,
      ∀ T : ℝ, 1 ≤ T →
      (((a + 3 : ℕ) / Real.log 2 + 2 : ℝ) ^ a ≤ (1 + Real.log T)^2) →
      ∀ start : Lattice,
      let f := fun k : ℕ => nativeForcing D i
        (regularizedNativeBandLp D hfinite a (N+k) 8)
      let v := ∑' k, f k
      let w := (2 : ℂ) • walkResolvent D 8 (2 / T) v
      Summable f ∧
        ((T⁻¹ : ℝ) : ℂ) • w + (1 / 2 : ℂ) • phaseDirichlet D 8 w = v ∧
        ‖w‖ ≤ K * Real.sqrt T * manuscriptEll N T ∧
        (∀ k : Fin 2, ‖translateLp D 8 (step k) w-w‖ ≤ K * manuscriptEll N T) ∧
        (fun x => (v x).re) =ᵐ[law D] massiveDirichletPhaseRep D w T ∧
        (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
          ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
            (qfbCurrentOccupation phaseRect (massiveDirichletPhaseObservable D w T)
              q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
        ENNReal.ofReal (C * (T ^ 4 * manuscriptEll N T ^ 8)) := by
  obtain ⟨N₀, K, hK, C, hC, hbound⟩ :=
    exists_actual_summed_lowFrequency_joint_occupation_bounds
      D hrev S E hcross hfinite a
  refine ⟨N₀, K, hK, C * ((4 : ℝ)^8 + 1) * K^8, by positivity, ?_⟩
  intro N hN i T hT hlarge start
  dsimp only
  let w := (2 : ℂ) • walkResolvent D 8 (2 / T)
    (∑' k, nativeForcing D i (regularizedNativeBandLp D hfinite a (N+k) 8))
  obtain ⟨hs, he, hw, hg, hreal, hocc⟩ := hbound N hN i T hT hlarge start
  dsimp only at hs he hw hg hreal hocc
  refine ⟨hs, he, hw, hg, hreal, hocc.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hroot : (Real.sqrt T) ^ 8 = T ^ 4 := by
    calc
      _ = ((Real.sqrt T)^2)^4 := by rw [← pow_mul]
      _ = _ := by rw [Real.sq_sqrt (by linarith)]
  have hscalar : (∫ x, phaseScalarRep D w x ^ 8 ∂law D) ≤
      K^8 * T^4 * manuscriptEll N T^8 := by
    calc
      _ ≤ ‖w‖^8 := integral_phaseScalarRep_pow_eight_le D w
      _ ≤ (K * Real.sqrt T * manuscriptEll N T)^8 :=
        pow_le_pow_left₀ (norm_nonneg _) hw 8
      _ = K^8 * (Real.sqrt T)^8 * manuscriptEll N T^8 := by ring
      _ = _ := by rw [hroot]
  have hcurrent : (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) ≤
      (4 : ℝ)^8 * K^8 * manuscriptEll N T^8 := by
    calc
      _ ≤ (2 * (4 : ℝ)^7) * ∑ k : Axis,
          ‖translateLp D 8 (step k) w - w‖^8 :=
        integral_phaseCurrentBudget_pow_eight_le D w
      _ ≤ (2 * (4 : ℝ)^7) * ∑ _k : Axis, (K * manuscriptEll N T)^8 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro k hk
        exact pow_le_pow_left₀ (norm_nonneg _) (hg k) 8
      _ = _ := by
        simp only [Fin.sum_univ_two]
        ring
  calc
    C * (T^4 * (∫ x, phaseCurrentBudget D w x^8 ∂law D) +
        ∫ x, phaseScalarRep D w x^8 ∂law D) ≤
      C * (T^4 * ((4 : ℝ)^8 * K^8 * manuscriptEll N T^8) +
        K^8 * T^4 * manuscriptEll N T^8) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add
        (mul_le_mul_of_nonneg_left hcurrent (by positivity)) hscalar
    _ = (C * ((4 : ℝ)^8 + 1) * K^8) * (T^4 * manuscriptEll N T^8) := by ring

end

end SquareIce.Analysis.O2ActualManuscriptBudget
