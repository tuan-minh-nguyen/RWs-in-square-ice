import SquareIce.Analysis.O2ActualManuscriptBudget

/-!
# Fixed-horizon `qlow8` on the actual low-frequency path

The accepted joint occupation theorem uses one real parameter both as the
reciprocal mass and as the length of the path horizon. The manuscript instead
fixes the resolvent mass at `T⁻¹` and takes the supremum on `[0,m*T]` for an
arbitrary positive `m`. This module separates the two parameters and then
instantiates the actual infinite regularized-band corrector. Small horizons
are handled by the deterministic majorant on `max 1 (m*T)`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.Analysis.O2ActualQLowEight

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
open SquareIce.Analysis.O2DiscreteEighthMoment
open SquareIce.Analysis.O2ActualPhaseCurrent
open SquareIce.Analysis.O2ActualScalarOccupation
open SquareIce.Analysis.O2ActualJointOccupation
open SquareIce.Analysis.O2ActualManuscriptBudget
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2QLowEight
open SquareIce.Analysis.CumulativePhysicalOrthogonality

noncomputable section

private theorem qfbCurrentOccupation_add {U : Rect}
    (Φ Ψ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ)
    (z : QuenchedSpace) :
    qfbCurrentOccupation U (fun a => Φ a + Ψ a) a start T z =
      qfbCurrentOccupation U Φ a start T z +
        qfbCurrentOccupation U Ψ a start T z := by
  unfold qfbCurrentOccupation
  exact integral_add (integrableOn_qfbCurrentOccupand U Φ a start z)
    (integrableOn_qfbCurrentOccupand U Ψ a start z)

private theorem qfbCurrentOccupation_half {U : Rect}
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ)
    (z : QuenchedSpace) :
    qfbCurrentOccupation U (fun a => (1 / 2 : ℝ) * Φ a) a start T z =
      (1 / 2 : ℝ) * qfbCurrentOccupation U Φ a start T z := by
  unfold qfbCurrentOccupation
  exact integral_const_mul (1 / 2 : ℝ) _

private theorem measurable_iSup_qfbCurrentOccupation_pow_eight {U : Rect}
    (Φ : Environment × GridOffset U → ℝ)
    (hΦ : Measurable Φ) (start : Lattice) (T : ℝ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
        (qfbCurrentOccupation U Φ q.1 start t.val q.2 ^ 8)) := by
  let θ := Set.Icc (0 : ℝ) T
  let G : ((Environment × GridOffset U) × QuenchedSpace) → θ → ℝ≥0∞ := fun q t =>
    ENNReal.ofReal (qfbCurrentOccupation U Φ q.1 start t.val q.2 ^ 8)
  obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense θ
  have hcontinuous (q : (Environment × GridOffset U) × QuenchedSpace) : Continuous (G q) := by
    let path : ℝ → Environment × GridOffset U := fun u =>
      tiledClockSkeletonState U q.1 start ((realizedJumpClock q.2.1).count u, q.2.2)
    have hI : IntegrableOn (fun u => Φ (path u)) (Set.Icc 0 T) := by
      apply (integrableOn_Icc_iff_integrableOn_Ioc).2
      exact integrableOn_qfbCurrentOccupand U Φ q.1 start q.2
    have hc : ContinuousOn (fun t => qfbCurrentOccupation U Φ q.1 start t q.2)
        (Set.Icc 0 T) := intervalIntegral.continuousOn_primitive hI
    exact ENNReal.continuous_ofReal.comp
      ((continuousOn_iff_continuous_domRestrict.mp hc).pow 8)
  have hsup (q : (Environment × GridOffset U) × QuenchedSpace) :
      (⨆ t : θ, G q t) = ⨆ s : S, G q s :=
    (hS_dense.ciSup' (hcontinuous q)).symm
  change Measurable (fun q => ⨆ t : θ, G q t)
  simp_rw [hsup]
  let _ : Countable S := hS_count.to_subtype
  apply Measurable.iSup
  intro s
  exact ENNReal.measurable_ofReal.comp
    ((measurable_qfbCurrentOccupation Φ hΦ start s.val.property.1).pow_const 8)

/-- The uncoupled two-term whole-horizon estimate used below. Its horizon is
independent of every mass parameter occurring in `Φ` or `Ψ`. -/
theorem lintegral_iSup_qfbCurrentOccupation_add_pow_eight_le
    (D : StationaryModel) (U : Rect) (Φ Ψ : Environment × GridOffset U → ℝ)
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) (start : Lattice) (T : ℝ) :
    (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
        (qfbCurrentOccupation U (fun a => Φ a + Ψ a) q.1 start t.val q.2 ^ 8)
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    128 * ((∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
        (qfbCurrentOccupation U Φ q.1 start t.val q.2 ^ 8)
      ∂tiledAugmentedQuenchedLaw D U start) +
    (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
        (qfbCurrentOccupation U Ψ q.1 start t.val q.2 ^ 8)
      ∂tiledAugmentedQuenchedLaw D U start)) := by
  let μ := tiledAugmentedQuenchedLaw D U start
  let F : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
      (qfbCurrentOccupation U Φ q.1 start t.val q.2 ^ 8)
  let G : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
      (qfbCurrentOccupation U Ψ q.1 start t.val q.2 ^ 8)
  have hF : Measurable F := measurable_iSup_qfbCurrentOccupation_pow_eight Φ hΦ start T
  calc
    _ ≤ ∫⁻ q, 128 * (F q + G q) ∂μ := by
      apply lintegral_mono
      intro q
      apply iSup_le
      intro t
      rw [qfbCurrentOccupation_add]
      calc
        _ ≤ ENNReal.ofReal (128 * (qfbCurrentOccupation U Φ q.1 start t.val q.2 ^ 8 +
            qfbCurrentOccupation U Ψ q.1 start t.val q.2 ^ 8)) := by
          apply ENNReal.ofReal_le_ofReal
          have hpow := (show Even 8 by norm_num).add_pow_le
            (a := qfbCurrentOccupation U Φ q.1 start t.val q.2)
            (b := qfbCurrentOccupation U Ψ q.1 start t.val q.2)
          norm_num at hpow
          exact hpow
        _ = 128 * (ENNReal.ofReal (qfbCurrentOccupation U Φ q.1 start t.val q.2 ^ 8) +
            ENNReal.ofReal (qfbCurrentOccupation U Ψ q.1 start t.val q.2 ^ 8)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 128),
            ENNReal.ofReal_add (by positivity) (by positivity)]
          norm_num
        _ ≤ 128 * (F q + G q) := by
          simpa only [mul_comm] using mul_le_mul_left (add_le_add
            (le_iSup (fun t : Set.Icc (0 : ℝ) T => ENNReal.ofReal
              (qfbCurrentOccupation U Φ q.1 start t.val q.2 ^ 8)) t)
            (le_iSup (fun t : Set.Icc (0 : ℝ) T => ENNReal.ofReal
              (qfbCurrentOccupation U Ψ q.1 start t.val q.2 ^ 8)) t)) 128
    _ = 128 * ∫⁻ q, F q + G q ∂μ :=
      lintegral_const_mul 128 (hF.add
        (measurable_iSup_qfbCurrentOccupation_pow_eight Ψ hΨ start T))
    _ = 128 * ((∫⁻ q, F q ∂μ) + ∫⁻ q, G q ∂μ) := by
      rw [lintegral_add_left hF]

private theorem measurable_phaseScalarRep' (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) : Measurable (phaseScalarRep D w) := by
  unfold phaseScalarRep O2ActualPhaseCurrent.potentialRep
  exact Complex.measurable_re.comp
    (Lp.aestronglyMeasurable w).aemeasurable.measurable_mk

private theorem memLp_phaseScalarRep' (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) : MemLp (phaseScalarRep D w) 8 (law D) := by
  have hcomplex : MemLp (potentialRep D w) 8 (law D) :=
    (memLp_congr_ae (Lp.aestronglyMeasurable w).aemeasurable.ae_eq_mk).mp
      (Lp.memLp w)
  exact hcomplex.re

private theorem measurable_massivePhaseScalar' (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (T : ℝ) : Measurable (massivePhaseScalar D w T) :=
  measurable_const.mul ((measurable_phaseScalarRep' D w).comp
    (measurePreserving_phaseStateOfOffset D).measurable)

private theorem memLp_massivePhaseScalar' (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (T : ℝ) : MemLp (massivePhaseScalar D w T) 8
      (jointLaw D phaseRect) :=
  ((memLp_phaseScalarRep' D w).comp_measurePreserving
    (measurePreserving_phaseStateOfOffset D)).const_mul T⁻¹

private theorem integral_massivePhaseScalar_eight' (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (T : ℝ) :
    (∫ a, massivePhaseScalar D w T a ^ 8 ∂jointLaw D phaseRect) =
      (T⁻¹) ^ 8 * ∫ x, phaseScalarRep D w x ^ 8 ∂law D := by
  have htransport :
      (∫ a, phaseScalarRep D w (phaseStateOfOffset a) ^ 8 ∂jointLaw D phaseRect) =
        ∫ x, phaseScalarRep D w x ^ 8 ∂law D := by
    have hm := integral_map (μ := jointLaw D phaseRect)
      (measurePreserving_phaseStateOfOffset D).measurable.aemeasurable
      (f := fun x => phaseScalarRep D w x ^ 8)
      (((measurable_phaseScalarRep' D w).pow_const 8).aestronglyMeasurable)
    rw [(measurePreserving_phaseStateOfOffset D).map_eq] at hm
    exact hm.symm
  unfold massivePhaseScalar
  simp_rw [mul_pow]
  rw [integral_const_mul, htransport]

/-- Scalar massive occupation with reciprocal mass `T⁻¹` and an independent
horizon `H`. The coefficient is exactly `(H/T)^8`. -/
theorem massivePhaseScalar_occupation_eighth_moment_le_of_horizon
    (D : StationaryModel) (w : Lp ℂ 8 (law D)) (start : Lattice)
    {T H : ℝ} (_hT : 0 < T) (hH : 0 ≤ H) :
    (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
      ⨆ t : Set.Icc (0 : ℝ) H, ENNReal.ofReal
        (qfbCurrentOccupation phaseRect (massivePhaseScalar D w T)
          q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
      ENNReal.ofReal ((H * T⁻¹) ^ 8 * ∫ x, phaseScalarRep D w x ^ 8 ∂law D) := by
  have h := lintegral_iSup_qfbCurrentOccupation_pow_eight_le_of_integrable
    D phaseRect (massivePhaseScalar D w T) (measurable_massivePhaseScalar' D w T)
    (integrable_eighth_power (memLp_massivePhaseScalar' D w T)) start hH
  rw [integral_massivePhaseScalar_eight'] at h
  simpa only [mul_pow, mul_assoc] using h

private theorem massiveDirichletPhaseObservable_eq' (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (T : ℝ) :
    massiveDirichletPhaseObservable D w T = fun a =>
      massivePhaseScalar D w T a +
        (1 / 2 : ℝ) * phaseDirichletRep D w (phaseStateOfOffset a) := by
  funext a
  rfl

/-- Joint massive/half-Dirichlet occupation with independent mass time and
path horizon. The divergence is controlled on `max 1 H`; the scalar term
retains the exact `(H/T)^8` coefficient. -/
theorem exists_massiveDirichletPhase_occupation_eighth_moment_le_of_horizon
    (D : StationaryModel) (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Lp ℂ 8 (law D))
      (start : Lattice) (T H : ℝ), 0 < T → 0 < H →
      (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
        ⨆ t : Set.Icc (0 : ℝ) H, ENNReal.ofReal
          (qfbCurrentOccupation phaseRect (massiveDirichletPhaseObservable D w T)
            q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
      ENNReal.ofReal (C * ((max 1 H) ^ 4 *
        (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) +
        (H * T⁻¹) ^ 8 * ∫ x, phaseScalarRep D w x ^ 8 ∂law D)) := by
  obtain ⟨C, hC, hdir⟩ := exists_phaseDirichlet_occupation_eighth_moment_le D hrev
  refine ⟨128 * (C + 1), by positivity, fun w start T H hT hH => ?_⟩
  let K := max 1 H
  have hK : 1 ≤ K := le_max_left _ _
  have hHK : H ≤ K := le_max_right _ _
  have hdirK := hdir w start K hK
  have hhalf : (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
      ⨆ t : Set.Icc (0 : ℝ) H, ENNReal.ofReal
        (qfbCurrentOccupation phaseRect
          (fun a => (1 / 2 : ℝ) * phaseDirichletRep D w (phaseStateOfOffset a))
          q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
      ENNReal.ofReal (C * K ^ 4 * ∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) := by
    apply le_trans _ hdirK
    apply lintegral_mono
    intro q
    apply iSup_le
    intro t
    let tK : Set.Icc (0 : ℝ) K := ⟨t.val, t.property.1, t.property.2.trans hHK⟩
    apply le_trans _ (le_iSup (fun u : Set.Icc (0 : ℝ) K => ENNReal.ofReal
      (qfbCurrentOccupation phaseRect
        (fun a => phaseDirichletRep D w (phaseStateOfOffset a))
        q.1 start u.val q.2 ^ 8)) tK)
    rw [qfbCurrentOccupation_half, mul_pow]
    apply ENNReal.ofReal_le_ofReal
    have hx : 0 ≤ qfbCurrentOccupation phaseRect
        (fun a => phaseDirichletRep D w (phaseStateOfOffset a))
        q.1 start t.val q.2 ^ 8 := by positivity
    calc
      (1 / 2 : ℝ) ^ 8 * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (by norm_num) hx
      _ = _ := one_mul _
  have hscalar := massivePhaseScalar_occupation_eighth_moment_le_of_horizon
    D w start hT hH.le
  rw [massiveDirichletPhaseObservable_eq']
  have hΦ : Measurable (massivePhaseScalar D w T) := measurable_massivePhaseScalar' D w T
  have hmrep : Measurable (potentialRep D w) :=
    (Lp.aestronglyMeasurable w).aemeasurable.measurable_mk
  have hdirrep : Measurable (phaseDirichletRep D w) := by
    unfold phaseDirichletRep
    exact (((((measurable_const.mul (Complex.measurable_re.comp hmrep)).sub
      (Complex.measurable_re.comp (hmrep.comp (measurable_augTranslate (step 0))))).sub
      (Complex.measurable_re.comp (hmrep.comp (measurable_augTranslate (-step 0))))).sub
      (Complex.measurable_re.comp (hmrep.comp (measurable_augTranslate (step 1))))).sub
      (Complex.measurable_re.comp (hmrep.comp (measurable_augTranslate (-step 1)))))
  have hΨ : Measurable (fun a => (1 / 2 : ℝ) *
      phaseDirichletRep D w (phaseStateOfOffset a)) :=
    measurable_const.mul (hdirrep.comp (measurePreserving_phaseStateOfOffset D).measurable)
  have hcombined := lintegral_iSup_qfbCurrentOccupation_add_pow_eight_le
    D phaseRect (massivePhaseScalar D w T)
    (fun a => (1 / 2 : ℝ) * phaseDirichletRep D w (phaseStateOfOffset a))
    hΦ hΨ start H
  calc
    _ ≤ 128 * ((∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
        ⨆ t : Set.Icc (0 : ℝ) H, ENNReal.ofReal
          (qfbCurrentOccupation phaseRect (massivePhaseScalar D w T)
            q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) +
      (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
        ⨆ t : Set.Icc (0 : ℝ) H, ENNReal.ofReal
          (qfbCurrentOccupation phaseRect
            (fun a => (1 / 2 : ℝ) * phaseDirichletRep D w (phaseStateOfOffset a))
            q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start)) :=
      hcombined
    _ ≤ 128 * (ENNReal.ofReal ((H * T⁻¹) ^ 8 *
          ∫ x, phaseScalarRep D w x ^ 8 ∂law D) +
        ENNReal.ofReal (C * K ^ 4 * ∫ x, phaseCurrentBudget D w x ^ 8 ∂law D)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hscalar hhalf) (by norm_num)
    _ ≤ ENNReal.ofReal (128 * (C + 1) * (K ^ 4 *
        (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) +
        (H * T⁻¹) ^ 8 * ∫ x, phaseScalarRep D w x ^ 8 ∂law D)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        show (128 : ℝ≥0∞) = ENNReal.ofReal 128 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 128)]
      apply ENNReal.ofReal_le_ofReal
      have hB : 0 ≤ ∫ x, phaseCurrentBudget D w x ^ 8 ∂law D :=
        integral_nonneg fun x => by positivity
      have hS : 0 ≤ ∫ x, phaseScalarRep D w x ^ 8 ∂law D :=
        integral_nonneg fun x => by positivity
      have hKB : 0 ≤ K ^ 4 * ∫ x, phaseCurrentBudget D w x ^ 8 ∂law D := by positivity
      have hCX : 0 ≤ C * ((H * T⁻¹) ^ 8 *
        ∫ x, phaseScalarRep D w x ^ 8 ∂law D) := mul_nonneg hC (by positivity)
      nlinarith

/-- The actual summed low-frequency `qlow8` estimate on `[0,m*T]`, for every
fixed positive `m`. The source, massive right-inverse and both translated
norm bounds are exactly those of the accepted infinite-band theorem. -/
theorem exists_actual_summed_lowFrequency_qlow8
    (D : StationaryModel) (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a : ℕ) (m : ℝ) (hm : 0 < m) :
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
          ⨆ t : Set.Icc (0 : ℝ) (m * T), ENNReal.ofReal
            (qfbCurrentOccupation phaseRect (massiveDirichletPhaseObservable D w T)
              q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
        ENNReal.ofReal (C * (T ^ 4 * manuscriptEll N T ^ 8)) := by
  obtain ⟨N₀, K, hK, hlow⟩ := exists_actual_summed_lowFrequency_manuscript_bounds
    D S E hcross hfinite a
  obtain ⟨C, hC, hocc⟩ :=
    exists_massiveDirichletPhase_occupation_eighth_moment_le_of_horizon D hrev
  refine ⟨N₀, K, hK, C * K ^ 8 * ((1 + m) ^ 4 * (4 : ℝ) ^ 8 + m ^ 8),
    by positivity, ?_⟩
  intro N hN i T hT hlarge start
  dsimp only
  let w := (2 : ℂ) • walkResolvent D 8 (2 / T)
    (∑' k, nativeForcing D i (regularizedNativeBandLp D hfinite a (N+k) 8))
  obtain ⟨hs, he, hw, hg⟩ := hlow N hN i T hT hlarge
  dsimp only at hs he hw hg
  refine ⟨hs, he, hw, hg, ae_massiveDirichletPhaseRep_eq_real D _ _ T he, ?_⟩
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hp := hocc w start T (m * T) hT0 (mul_pos hm hT0)
  have hmass : m * T * T⁻¹ = m := by
    rw [mul_assoc, mul_inv_cancel₀ hT0.ne', mul_one]
  rw [hmass] at hp
  apply hp.trans
  apply ENNReal.ofReal_le_ofReal
  have hroot : (Real.sqrt T) ^ 8 = T ^ 4 := by
    calc
      _ = ((Real.sqrt T) ^ 2) ^ 4 := by rw [← pow_mul]
      _ = _ := by rw [Real.sq_sqrt hT0.le]
  have hmax : max 1 (m * T) ≤ (1 + m) * T := by
    apply max_le <;> nlinarith [mul_nonneg hm.le hT0.le]
  have hmaxpow : (max 1 (m * T)) ^ 4 ≤ ((1 + m) * T) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hmax 4
  have hcurrent : (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) ≤
      (4 : ℝ) ^ 8 * K ^ 8 * manuscriptEll N T ^ 8 := by
    calc
      _ ≤ (2 * (4 : ℝ) ^ 7) * ∑ k : Axis,
          ‖translateLp D 8 (step k) w - w‖ ^ 8 :=
        integral_phaseCurrentBudget_pow_eight_le D w
      _ ≤ (2 * (4 : ℝ) ^ 7) * ∑ _k : Axis, (K * manuscriptEll N T) ^ 8 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro k hk
        exact pow_le_pow_left₀ (norm_nonneg _) (hg k) 8
      _ = _ := by
        simp only [Fin.sum_univ_two]
        ring
  have hdiv : (max 1 (m * T)) ^ 4 *
      (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) ≤
      ((1 + m) * T) ^ 4 * ((4 : ℝ) ^ 8 * K ^ 8 * manuscriptEll N T ^ 8) := by
    calc
      _ ≤ ((1 + m) * T) ^ 4 * ∫ x, phaseCurrentBudget D w x ^ 8 ∂law D :=
        mul_le_mul_of_nonneg_right hmaxpow (integral_nonneg fun x => by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hcurrent (by positivity)
  have hscalar : (∫ x, phaseScalarRep D w x ^ 8 ∂law D) ≤
      K ^ 8 * T ^ 4 * manuscriptEll N T ^ 8 := by
    calc
      _ ≤ ‖w‖ ^ 8 := integral_phaseScalarRep_pow_eight_le D w
      _ ≤ (K * Real.sqrt T * manuscriptEll N T) ^ 8 :=
        pow_le_pow_left₀ (norm_nonneg _) hw 8
      _ = K ^ 8 * (Real.sqrt T) ^ 8 * manuscriptEll N T ^ 8 := by ring
      _ = _ := by rw [hroot]
  calc
    C * ((max 1 (m * T)) ^ 4 * (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) +
        m ^ 8 * ∫ x, phaseScalarRep D w x ^ 8 ∂law D) ≤
      C * (((1 + m) * T) ^ 4 * ((4 : ℝ) ^ 8 * K ^ 8 * manuscriptEll N T ^ 8) +
        m ^ 8 * (K ^ 8 * T ^ 4 * manuscriptEll N T ^ 8)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add hdiv (mul_le_mul_of_nonneg_left hscalar (by positivity))
    _ = (C * K ^ 8 * ((1 + m) ^ 4 * (4 : ℝ) ^ 8 + m ^ 8)) *
        (T ^ 4 * manuscriptEll N T ^ 8) := by ring

private lemma zero_le_manuscriptEll (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    0 ≤ manuscriptEll N T := by
  have hone : (1 : ℝ) ≤ Real.log 4 := by
    have h := Real.le_log_one_add_of_nonneg (x := (3 : ℝ)) (by norm_num)
    norm_num at h
    linarith
  have hthree : (1 : ℝ) ≤ Real.log (3 + T) :=
    hone.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlog : 0 ≤ Real.log (Real.log (3 + T)) := Real.log_nonneg hthree
  have hmax : 0 ≤ max 0 (Real.log (Real.sqrt T / (2 : ℝ) ^ N)) := le_max_left _ _
  unfold manuscriptEll
  linarith

/-- The manuscript-scale form of actual fixed-`m` `qlow8`. The two scale
relations are the exact inputs of `manuscriptEll_le_qtnormLog`; neither is
silently replaced by an asymptotic or a countable-grid statement. -/
theorem exists_actual_summed_lowFrequency_qlow8_scale
    (D : StationaryModel) (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a : ℕ) (m : ℝ) (hm : 0 < m) (c : ℝ) (hc : 0 ≤ c) :
    ∃ N₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ N₀, ∀ i : Fin 2,
      ∀ T : ℝ, 1 ≤ T →
      (((a + 3 : ℕ) / Real.log 2 + 2 : ℝ) ^ a ≤ (1 + Real.log T)^2) →
      ∀ s : ℝ, 1 ≤ s →
      |Real.log (Real.sqrt T / (2 : ℝ) ^ N)| ≤ c * Real.log (2 + s) →
      (N : ℝ) ≤ c * s ^ 2 →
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
          ⨆ t : Set.Icc (0 : ℝ) (m * T), ENNReal.ofReal
            (qfbCurrentOccupation phaseRect (massiveDirichletPhaseObservable D w T)
              q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
        ENNReal.ofReal (C * (T ^ 4 * Real.log (2 + s) ^ 8)) := by
  obtain ⟨N₀, K, hK, C, hC, hbound⟩ := exists_actual_summed_lowFrequency_qlow8
    D hrev S E hcross hfinite a m hm
  refine ⟨N₀, K, hK, C * (7 + 9 * c) ^ 8, by positivity, ?_⟩
  intro N hN i T hT hlarge s hs hscale hNs start
  dsimp only
  obtain ⟨hsummable, hinverse, hw, hg, hreal, hocc⟩ :=
    hbound N hN i T hT hlarge start
  dsimp only at hsummable hinverse hw hg hreal hocc
  refine ⟨hsummable, hinverse, hw, hg, hreal, hocc.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hEll0 : 0 ≤ manuscriptEll N T := zero_le_manuscriptEll N hT
  have hEll := manuscriptEll_le_qtnormLog N hT hs hc hscale hNs
  have hpow : manuscriptEll N T ^ 8 ≤
      ((7 + 9 * c) * Real.log (2 + s)) ^ 8 :=
    pow_le_pow_left₀ hEll0 hEll 8
  calc
    C * (T ^ 4 * manuscriptEll N T ^ 8) ≤
        C * (T ^ 4 * ((7 + 9 * c) * Real.log (2 + s)) ^ 8) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (C * (7 + 9 * c) ^ 8) * (T ^ 4 * Real.log (2 + s) ^ 8) := by ring

end

end SquareIce.Analysis.O2ActualQLowEight
