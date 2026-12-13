import SquareIce.Analysis.Occupation.ActualScalarOccupation
import SquareIce.Analysis.SpectralEstimates.QLowEight

/-!
# Joint massive/Dirichlet occupation on the actual low-frequency path

The two accepted path estimates are evaluated on one common measurable
representative.  The Dirichlet coefficient is literally `1 / 2`; no other
massive operator or corrector is introduced.  The low-frequency client keeps
the actual infinite regularized-band source and its massive resolvent identity.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.Analysis.O2ActualJointOccupation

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
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2QLowEight
open SquareIce.Analysis.CumulativePhysicalOrthogonality

noncomputable section

/-- The real representative of `T⁻¹ w + (1/2) phaseDirichlet w` on the
original phase-augmented environment. -/
def massiveDirichletPhaseRep (D : StationaryModel) (w : Lp ℂ 8 (law D))
    (T : ℝ) (x : Ω) : ℝ :=
  T⁻¹ * phaseScalarRep D w x + (1 / 2 : ℝ) * phaseDirichletRep D w x

/-- The same field evaluated at the accepted physical phase/offset state. -/
def massiveDirichletPhaseObservable (D : StationaryModel) (w : Lp ℂ 8 (law D))
    (T : ℝ) (a : Environment × GridOffset phaseRect) : ℝ :=
  massiveDirichletPhaseRep D w T (phaseStateOfOffset a)

private theorem massiveDirichletPhaseObservable_eq (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (T : ℝ) :
    massiveDirichletPhaseObservable D w T = fun a =>
      massivePhaseScalar D w T a +
        (1 / 2 : ℝ) * phaseDirichletRep D w (phaseStateOfOffset a) := by
  funext a
  rfl

private theorem ae_potentialRep' (D : StationaryModel) (w : Lp ℂ 8 (law D)) :
    (w : Ω → ℂ) =ᵐ[law D] potentialRep D w :=
  (Lp.aestronglyMeasurable w).aemeasurable.ae_eq_mk

private theorem ae_phaseDirichletRep (D : StationaryModel) (w : Lp ℂ 8 (law D)) :
    (fun x => (phaseDirichlet D 8 w x).re) =ᵐ[law D] phaseDirichletRep D w := by
  have hw := ae_potentialRep' D w
  have h0 := (measurePreserving_augTranslate D (step 0)).quasiMeasurePreserving.ae_eq_comp hw
  have hn0 := (measurePreserving_augTranslate D (-step 0)).quasiMeasurePreserving.ae_eq_comp hw
  have h1 := (measurePreserving_augTranslate D (step 1)).quasiMeasurePreserving.ae_eq_comp hw
  have hn1 := (measurePreserving_augTranslate D (-step 1)).quasiMeasurePreserving.ae_eq_comp hw
  filter_upwards [hw, h0, hn0, h1, hn1,
    coeFn_translateLp D 8 (step 0) w, coeFn_translateLp D 8 (-step 0) w,
    coeFn_translateLp D 8 (step 1) w, coeFn_translateLp D 8 (-step 1) w,
    Lp.coeFn_sub (((4 : ℂ) • w - translateLp D 8 (step 0) w -
      translateLp D 8 (-step 0) w - translateLp D 8 (step 1) w))
      (translateLp D 8 (-step 1) w),
    Lp.coeFn_sub (((4 : ℂ) • w - translateLp D 8 (step 0) w -
      translateLp D 8 (-step 0) w)) (translateLp D 8 (step 1) w),
    Lp.coeFn_sub (((4 : ℂ) • w - translateLp D 8 (step 0) w))
      (translateLp D 8 (-step 0) w),
    Lp.coeFn_sub ((4 : ℂ) • w) (translateLp D 8 (step 0) w),
    Lp.coeFn_smul (4 : ℂ) w]
    with x hx hx0 hxn0 hx1 hxn1 ht0 htn0 ht1 htn1 hs4 hs3 hs2 hs1 hs4w
  simp only [phaseDirichlet, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, phaseDirichletRep] at ⊢
  rw [hs4]
  simp only [Pi.sub_apply]
  rw [hs3]
  simp only [Pi.sub_apply]
  rw [hs2]
  simp only [Pi.sub_apply]
  rw [hs1]
  simp only [Pi.sub_apply]
  rw [hs4w]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [ht0, htn0, ht1, htn1]
  simp only [Function.comp_apply] at hx0 hxn0 hx1 hxn1
  rw [hx, hx0, hxn0, hx1, hxn1]
  norm_num [Complex.sub_re, Complex.mul_re]

/-- The representative identifies the real part of any literal massive
resolvent identity, with exactly the coefficient `1 / 2` on the Dirichlet row. -/
theorem ae_massiveDirichletPhaseRep_eq_real (D : StationaryModel)
    (v w : Lp ℂ 8 (law D)) (T : ℝ)
    (hv : ((T⁻¹ : ℝ) : ℂ) • w + (1 / 2 : ℂ) • phaseDirichlet D 8 w = v) :
    (fun x => (v x).re) =ᵐ[law D] massiveDirichletPhaseRep D w T := by
  rw [← hv]
  have hw : (fun x => (w x).re) =ᵐ[law D] phaseScalarRep D w := by
    filter_upwards [ae_potentialRep' D w] with x hx
    exact congrArg Complex.re hx
  filter_upwards [Lp.coeFn_add (((T⁻¹ : ℝ) : ℂ) • w)
      ((1 / 2 : ℂ) • phaseDirichlet D 8 w),
    Lp.coeFn_smul (((T⁻¹ : ℝ) : ℂ)) w,
    Lp.coeFn_smul (1 / 2 : ℂ) (phaseDirichlet D 8 w), hw,
    ae_phaseDirichletRep D w] with x hadd hmass hdir hwx hdirx
  rw [hadd]
  change ((((T⁻¹ : ℝ) : ℂ) • w : Lp ℂ 8 (law D)) x +
    (((1 / 2 : ℂ) • phaseDirichlet D 8 w : Lp ℂ 8 (law D)) x)).re = _
  rw [show (((T⁻¹ : ℝ) : ℂ) • w : Lp ℂ 8 (law D)) x =
      ((T⁻¹ : ℝ) : ℂ) * w x by
        simpa only [Pi.smul_apply, smul_eq_mul] using hmass,
    show (((1 / 2 : ℂ) • phaseDirichlet D 8 w : Lp ℂ 8 (law D)) x) =
      (1 / 2 : ℂ) * phaseDirichlet D 8 w x by
        simpa only [Pi.smul_apply, smul_eq_mul] using hdir]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [hwx, hdirx]
  norm_num [massiveDirichletPhaseRep]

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

theorem qfbCurrentOccupation_half {U : Rect}
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ)
    (z : QuenchedSpace) :
    qfbCurrentOccupation U (fun a => (1 / 2 : ℝ) * Φ a) a start T z =
      (1 / 2 : ℝ) * qfbCurrentOccupation U Φ a start T z := by
  unfold qfbCurrentOccupation
  exact integral_const_mul (1 / 2 : ℝ) _

/-- Continuity in time reduces the path supremum to a countable dense one,
hence makes it measurable jointly in the annealed data. -/
theorem measurable_iSup_qfbCurrentOccupation_pow_eight {U : Rect}
    (Φ : Environment × GridOffset U → ℝ)
    (hΦ : Measurable Φ) (start : Lattice) {T : ℝ} :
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
        (Set.Icc 0 T) := by
      exact intervalIntegral.continuousOn_primitive hI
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

/-- A common measurable-supremum form of the elementary two-term eighth-power
combination.  The coefficient is exactly `2^(8-1) = 128`. -/
theorem lintegral_iSup_qfbCurrentOccupation_add_pow_eight_le
    (D : StationaryModel) (U : Rect) (Φ Ψ : Environment × GridOffset U → ℝ)
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) (start : Lattice) {T : ℝ} :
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
  have hF : Measurable F := measurable_iSup_qfbCurrentOccupation_pow_eight Φ hΦ start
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
          have hpow := (show Even (8 : ℕ) from ⟨4, rfl⟩).add_pow_le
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
    _ = 128 * ∫⁻ q, F q + G q ∂μ := by
      exact lintegral_const_mul 128 (hF.add
        (measurable_iSup_qfbCurrentOccupation_pow_eight Ψ hΨ start))
    _ = 128 * ((∫⁻ q, F q ∂μ) + ∫⁻ q, G q ∂μ) := by
      rw [lintegral_add_left hF]

private theorem half_dirichlet_occupation_le (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (C : ℝ) (start : Lattice) {T : ℝ}
    (hdir : (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
      ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
        (qfbCurrentOccupation phaseRect
          (fun a => phaseDirichletRep D w (phaseStateOfOffset a))
          q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
      ENNReal.ofReal (C * T ^ 4 * (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D))) :
    (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
      ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
        (qfbCurrentOccupation phaseRect
          (fun a => (1 / 2 : ℝ) * phaseDirichletRep D w (phaseStateOfOffset a))
          q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
      ENNReal.ofReal (C * T ^ 4 * (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D)) := by
  apply le_trans _ hdir
  apply lintegral_mono
  intro q
  apply iSup_le
  intro t
  apply le_trans _ (le_iSup (fun t : Set.Icc (0 : ℝ) T => ENNReal.ofReal
    (qfbCurrentOccupation phaseRect
      (fun a => phaseDirichletRep D w (phaseStateOfOffset a))
      q.1 start t.val q.2 ^ 8)) t)
  rw [qfbCurrentOccupation_half, mul_pow]
  apply ENNReal.ofReal_le_ofReal
  have hx : 0 ≤ qfbCurrentOccupation phaseRect
      (fun a => phaseDirichletRep D w (phaseStateOfOffset a))
      q.1 start t.val q.2 ^ 8 := by positivity
  calc
    (1 / 2 : ℝ) ^ 8 * _ ≤ 1 * _ :=
      mul_le_mul_of_nonneg_right (by norm_num) hx
    _ = _ := one_mul _

/-- Joint whole-horizon estimate on the common actual representative. -/
theorem exists_massiveDirichletPhase_occupation_eighth_moment_le
    (D : StationaryModel) (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Lp ℂ 8 (law D))
      (start : Lattice) (T : ℝ), 1 ≤ T →
      (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
        ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
          (qfbCurrentOccupation phaseRect (massiveDirichletPhaseObservable D w T)
            q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
      ENNReal.ofReal (C * (T ^ 4 * (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) +
        ∫ x, phaseScalarRep D w x ^ 8 ∂law D)) := by
  obtain ⟨C, hC, hdir⟩ := exists_phaseDirichlet_occupation_eighth_moment_le D hrev
  refine ⟨128 * (C + 1), by positivity, fun w start T hT => ?_⟩
  have hscalar := massivePhaseScalar_occupation_eighth_moment_le D w start
    (lt_of_lt_of_le zero_lt_one hT)
  have hhalf := half_dirichlet_occupation_le D w C start (hdir w start T hT)
  rw [massiveDirichletPhaseObservable_eq]
  have hΦ : Measurable (massivePhaseScalar D w T) := by
    unfold massivePhaseScalar phaseScalarRep O2ActualPhaseCurrent.potentialRep
    exact measurable_const.mul (Complex.measurable_re.comp
      ((Lp.aestronglyMeasurable w).aemeasurable.measurable_mk.comp
        (measurePreserving_phaseStateOfOffset D).measurable))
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
    hΦ hΨ start (T := T)
  have hB : 0 ≤ ∫ x, phaseCurrentBudget D w x ^ 8 ∂law D :=
    integral_nonneg fun x => by positivity
  have hS : 0 ≤ ∫ x, phaseScalarRep D w x ^ 8 ∂law D :=
    integral_nonneg fun x => by positivity
  calc
    _ ≤ 128 * ((∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
        ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
          (qfbCurrentOccupation phaseRect (massivePhaseScalar D w T)
            q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) +
      (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
        ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
          (qfbCurrentOccupation phaseRect
            (fun a => (1 / 2 : ℝ) * phaseDirichletRep D w (phaseStateOfOffset a))
            q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start)) :=
      hcombined
    _ ≤ 128 * (ENNReal.ofReal (∫ x, phaseScalarRep D w x ^ 8 ∂law D) +
        ENNReal.ofReal (C * T ^ 4 * (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D))) := by
      gcongr
    _ ≤ ENNReal.ofReal (128 * (C + 1) *
        (T ^ 4 * (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) +
          ∫ x, phaseScalarRep D w x ^ 8 ∂law D)) := by
      rw [← ENNReal.ofReal_add hS (by positivity),
        show (128 : ℝ≥0∞) = ENNReal.ofReal 128 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 128)]
      apply ENNReal.ofReal_le_ofReal
      have hTB : 0 ≤ T ^ 4 * (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) := by positivity
      nlinarith

/-- The actual infinite regularized-band corrector, with the joint path bound
added to the accepted summability, right-inverse and manuscript-log estimates. -/
theorem exists_actual_summed_lowFrequency_joint_occupation_bounds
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
        ENNReal.ofReal (C * (T ^ 4 * (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) +
          ∫ x, phaseScalarRep D w x ^ 8 ∂law D)) := by
  obtain ⟨N₀, K, hK, hlow⟩ := exists_actual_summed_lowFrequency_manuscript_bounds
    D S E hcross hfinite a
  obtain ⟨C, hC, hjoint⟩ := exists_massiveDirichletPhase_occupation_eighth_moment_le D hrev
  refine ⟨N₀, K, hK, C, hC, fun N hN i T hT hlarge start => ?_⟩
  dsimp only
  obtain ⟨hs, he, hw, hg⟩ := hlow N hN i T hT hlarge
  dsimp only at hs he hw hg
  exact ⟨hs, he, hw, hg, ae_massiveDirichletPhaseRep_eq_real D _ _ T he,
    hjoint _ start T hT⟩

end

end SquareIce.Analysis.O2ActualJointOccupation
