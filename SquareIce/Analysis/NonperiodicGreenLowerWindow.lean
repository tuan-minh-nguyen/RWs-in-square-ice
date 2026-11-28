import SquareIce.Analysis.NonperiodicResponseLogWindow

/-!
# Lower Green windows on the nonperiodic carrier

A low-angle heat estimate gives an explicit logarithmic lower bound for the
diagonal Green coefficient. No assertion is made here about off-diagonal
covariance signs or about the physical nonreversible response.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology Real
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter Set
open Classical

namespace SquareIce.Analysis.NonperiodicWalkEnergy

open SquareIce SquareIce.InfiniteVolume
open SquareIce.MassiveHeat
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect

noncomputable section

/-- The quadratic cosine bound gives a Gaussian lower bound for the actual
one-dimensional return integrand. -/
theorem exp_neg_mul_sq_le_returnIntegrand {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) :
    Real.exp (-(s * θ ^ 2)) ≤ returnIntegrand s θ := by
  apply Real.exp_le_exp.mpr
  have hcos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hmul := mul_le_mul_of_nonneg_left hcos
    (show 0 ≤ 2 * s by positivity)
  nlinarith

/-- On the angle window `|θ| ≤ 1/sqrt(s)`, the return integrand is at least
`exp(-1)` whenever `s ≥ 1`. -/
theorem exp_neg_one_le_returnIntegrand_of_mem {s θ : ℝ} (hs : 1 ≤ s)
    (hθ : θ ∈ Set.Icc (-(Real.sqrt s)⁻¹) ((Real.sqrt s)⁻¹)) :
    Real.exp (-1) ≤ returnIntegrand s θ := by
  have hspos : 0 < s := by linarith
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.2 hspos
  let a : ℝ := (Real.sqrt s)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have habs : |θ| ≤ a := (abs_le).2 hθ
  have hsq : θ ^ 2 ≤ a ^ 2 := by
    apply sq_le_sq.mpr
    simpa [abs_of_nonneg ha] using habs
  have ha_sq : a ^ 2 = s⁻¹ := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt hspos.le]
  have hbound : s * θ ^ 2 ≤ 1 := by
    calc
      s * θ ^ 2 ≤ s * s⁻¹ :=
        mul_le_mul_of_nonneg_left (hsq.trans_eq ha_sq) hspos.le
      _ = 1 := mul_inv_cancel₀ hspos.ne'
  calc
    Real.exp (-1) ≤ Real.exp (-(s * θ ^ 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ returnIntegrand s θ := exp_neg_mul_sq_le_returnIntegrand hspos.le θ

/-- Explicit large-time lower return amplitude. The factor two in the angle
window and the normalized Fourier integral are both retained. -/
theorem returnAmplitude_ge_exp_neg_one_div_pi_sqrt {s : ℝ} (hs : 1 ≤ s) :
    Real.exp (-1) / (Real.pi * Real.sqrt s) ≤ returnAmplitude s := by
  have hspos : 0 < s := by linarith
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.2 hspos
  let a : ℝ := (Real.sqrt s)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hsqrt1 : 1 ≤ Real.sqrt s := by
    nlinarith [Real.sq_sqrt hspos.le, Real.sqrt_nonneg s]
  have ha1 : a ≤ 1 := by
    dsimp [a]
    exact (inv_le_one₀ hsqrt).2 hsqrt1
  have hsmall : (∫ _θ in (-a)..a, Real.exp (-1)) ≤
      ∫ θ in (-a)..a, returnIntegrand s θ := by
    apply intervalIntegral.integral_mono_on (by linarith : -a ≤ a)
    · exact continuous_const.intervalIntegrable _ _
    · exact (returnIntegrand_continuous s).intervalIntegrable _ _
    · intro θ hθ
      exact exp_neg_one_le_returnIntegrand_of_mem hs hθ
  have hwide : (∫ θ in (-a)..a, returnIntegrand s θ) ≤
      ∫ θ in (-Real.pi)..Real.pi, returnIntegrand s θ := by
    apply intervalIntegral.integral_mono_interval
    · dsimp [a]
      linarith [Real.pi_gt_three]
    · exact (by linarith : -a ≤ a)
    · linarith [Real.pi_gt_three]
    · filter_upwards [] with θ
      exact returnIntegrand_nonneg s θ
    · exact (returnIntegrand_continuous s).intervalIntegrable _ _
  rw [returnAmplitude]
  have hconst : (∫ _θ in (-a)..a, Real.exp (-1)) =
      (2 * a) * Real.exp (-1) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hconst] at hsmall
  have hfactor : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  calc
    Real.exp (-1) / (Real.pi * Real.sqrt s) =
        (2 * Real.pi)⁻¹ * ((2 * a) * Real.exp (-1)) := by
      dsimp [a]
      field_simp [Real.pi_ne_zero, hsqrt.ne']
    _ ≤ (2 * Real.pi)⁻¹ * (∫ θ in (-a)..a, returnIntegrand s θ) :=
      mul_le_mul_of_nonneg_left hsmall hfactor
    _ ≤ (2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, returnIntegrand s θ) :=
      mul_le_mul_of_nonneg_left hwide hfactor


/-- On `1 ≤ s ≤ μ⁻¹`, the damped two-dimensional diagonal heat kernel has
an explicit inverse-time lower bound. -/
theorem damped_product_zero_ge_exp_neg_three {μ s : ℝ}
    (hs : 1 ≤ s) (hμs : μ * s ≤ 1) :
    (Real.exp (-3) / Real.pi ^ 2) * s⁻¹ ≤
      Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) 0 := by
  have hspos : 0 < s := by linarith
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.2 hspos
  let A : ℝ := returnAmplitude s
  let q : ℝ := (Real.exp (-1) / (Real.pi * Real.sqrt s)) ^ 2
  have hret : Real.exp (-1) / (Real.pi * Real.sqrt s) ≤ A :=
    returnAmplitude_ge_exp_neg_one_div_pi_sqrt hs
  have hret0 : 0 ≤ Real.exp (-1) / (Real.pi * Real.sqrt s) := by positivity
  have hprod : q ≤ productKernel (classicalWalkKernel s) 0 := by
    have hmul := mul_le_mul hret hret hret0 (returnAmplitude_nonneg s)
    change q ≤ classicalWalkKernel s 0 * classicalWalkKernel s 0
    rw [classicalWalkKernel_zero_eq_returnAmplitude]
    simpa [q, A, pow_two] using hmul
  have hdamp : Real.exp (-1) ≤ Real.exp (-(μ * s)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul hdamp hprod (sq_nonneg _) (Real.exp_nonneg _)
  apply le_trans (le_of_eq ?_) hmul
  dsimp [q]
  rw [div_pow]
  have hexp : Real.exp (-1) * (Real.exp (-1) ^ 2) = Real.exp (-3) := by
    rw [show (-3 : ℝ) = -1 + -1 + -1 by norm_num, Real.exp_add, Real.exp_add]
    ring
  rw [← hexp]
  rw [mul_pow, Real.sq_sqrt hspos.le]
  field_simp [Real.pi_ne_zero, hspos.ne']

/-- The exact integral of the explicit inverse-time majorant/minorant on the
positive heat window from one to `μ⁻¹`. -/
theorem integral_exp_neg_three_div_pi_sq_inv {μ : ℝ} (hμ : 0 < μ) :
    (∫ s in (1 : ℝ)..μ⁻¹,
      (Real.exp (-3) / Real.pi ^ 2) * s⁻¹) =
      (Real.exp (-3) / Real.pi ^ 2) * Real.log μ⁻¹ := by
  rw [intervalIntegral.integral_const_mul]
  rw [integral_inv_of_pos zero_lt_one (inv_pos.mpr hμ)]
  simp

/-- **Diagonal Green lower window.**  For `0 < μ ≤ 1`, the literal
nonperiodic Green coefficient at zero is at least an explicit constant times
`log(μ⁻¹)`.  The discarded portions of the heat integral are nonnegative. -/
theorem massiveWalkKernel_zero_ge_log {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    (Real.exp (-3) / Real.pi ^ 2) * Real.log μ⁻¹ ≤
      massiveWalkKernel μ 0 := by
  let c : ℝ := Real.exp (-3) / Real.pi ^ 2
  let a : ℝ := μ⁻¹
  let f : ℝ → ℝ := fun s =>
    Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) 0
  have ha : 0 < a := by dsimp [a]; positivity
  have h1a : 1 ≤ a := by
    dsimp [a]
    exact (one_le_inv₀ hμ).2 hμ1
  have hint0 : IntegrableOn f (Set.Ioi 0) := by
    exact integrableOn_damped_productKernel hμ 0
  have hfc : Continuous f := by
    exact continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_damped_productKernel μ s 0).continuousAt
  have hgc : ContinuousOn (fun s : ℝ => c * s⁻¹) (Set.uIcc (1 : ℝ) a) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ continuousOn_id
    intro s hs
    rw [Set.uIcc_of_le h1a] at hs
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1)
  have hwindow : (∫ s in (1 : ℝ)..a, c * s⁻¹) ≤ ∫ s in (1 : ℝ)..a, f s := by
    apply intervalIntegral.integral_mono_on h1a hgc.intervalIntegrable
      (hfc.intervalIntegrable _ _)
    intro s hs
    have hμs : μ * s ≤ 1 := by
      calc
        μ * s ≤ μ * a := mul_le_mul_of_nonneg_left hs.2 hμ.le
        _ = 1 := by dsimp [a]; exact mul_inv_cancel₀ hμ.ne'
    exact damped_product_zero_ge_exp_neg_three hs.1 hμs
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.exp_nonneg _)
      (productKernel_classicalWalkKernel_nonneg hs.le 0)
  have hsubset : Set.Ioc (1 : ℝ) a ⊆ Set.Ioi 0 := by
    intro s hs
    exact zero_lt_one.trans hs.1
  have hrest : (∫ s in Set.Ioc (1 : ℝ) a, f s) ≤ ∫ s in Set.Ioi 0, f s := by
    exact integral_mono_measure (Measure.restrict_mono hsubset le_rfl) hnonneg hint0
  change c * Real.log μ⁻¹ ≤ ∫ s in Set.Ioi 0, f s
  calc
    c * Real.log μ⁻¹ = ∫ s in (1 : ℝ)..a, c * s⁻¹ := by
      dsimp [c, a]
      exact (integral_exp_neg_three_div_pi_sq_inv hμ).symm
    _ ≤ ∫ s in (1 : ℝ)..a, f s := hwindow
    _ = ∫ s in Set.Ioc (1 : ℝ) a, f s := intervalIntegral.integral_of_le h1a
    _ ≤ ∫ s in Set.Ioi 0, f s := hrest


/-- Summability after taking the real part of every complex covariance
term. -/
theorem summable_real_covarianceTerm (D : StationaryModel) {μ : ℝ}
    (hμ : 0 < μ) (V : phaseH D) :
    Summable (fun z : Lattice => massiveWalkKernel μ z *
      re ⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ) := by
  have h := Complex.reCLM.summable (summable_covarianceTerm D hμ V)
  simpa [covarianceTerm] using h

/-- If every real covariance is nonnegative, the complete Green-covariance
series dominates its diagonal term.  No off-diagonal term is discarded when
its sign is unknown. -/
theorem diagonal_covariance_le_walkDualEnergy (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (V : phaseH D)
    (hcov : ∀ z : Lattice,
      0 ≤ re ⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ) :
    massiveWalkKernel μ 0 * ‖V‖ ^ 2 ≤ walkDualEnergy D μ V := by
  rw [walkDualEnergy_eq_tsum_real_covariance D hμ V]
  have hsum := summable_real_covarianceTerm D hμ V
  have hsingle := hsum.le_tsum (0 : Lattice) (fun z _ =>
    mul_nonneg (massiveWalkKernel_nonneg μ z) (hcov z))
  simpa [PhaseAugmented.translateLp_zero, inner_self_eq_norm_sq, pow_two] using hsingle

/-- Physical reversible-energy lower window on the even lift.  Base
covariance nonnegativity is an explicit statistical premise, and the actual
augmented mass remains `2 * lambda`. -/
theorem hMinusEnergy_lower_of_nonnegative_baseCovariance (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) (h2lambda : 2 * lambda ≤ 1) (V : D.H)
    (hcov : ∀ z : Lattice, 0 ≤ re ⟪V, D.translateL z V⟫_ℂ) :
    2 * (Real.exp (-3) / Real.pi ^ 2) * Real.log (2 * lambda)⁻¹ * ‖V‖ ^ 2 ≤
      D.dissipativeSkewPair.hMinusEnergy hlambda V := by
  have hmass : 0 < 2 * lambda := by positivity
  have hdiag := diagonal_covariance_le_walkDualEnergy D hmass (evenLift D 2 V)
    (fun z => by
      rw [covariance_evenLift]
      exact hcov z)
  have hlog := massiveWalkKernel_zero_ge_log hmass h2lambda
  have hnorm : ‖evenLift D 2 V‖ = ‖V‖ := norm_evenLift D 2 V
  rw [hMinusEnergy_eq_two_mul_walkDualEnergy_evenLift D hlambda]
  have hmul := mul_le_mul_of_nonneg_right hlog (sq_nonneg ‖evenLift D 2 V‖)
  have hlower := hmul.trans hdiag
  have hfinal := mul_le_mul_of_nonneg_left hlower (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [hnorm, mul_assoc] using hfinal

/-- Conditional lower window for the literal nonreversible response.  The three
inputs remain separate: nonnegative base covariance, reversible energy at
least one, and dual-skew control at the reversible minimizer. -/
theorem sqrt_log_two_mass_le_massiveResponse_of_nonnegative_baseCovariance
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (h2lambda : 2 * lambda ≤ 1) (V : D.H) {K : ℝ} (hK : 0 ≤ K)
    (ha1 : 1 ≤ D.dissipativeSkewPair.hMinusEnergy hlambda V)
    (hcov : ∀ z : Lattice, 0 ≤ re ⟪V, D.translateL z V⟫_ℂ)
    (hskew : D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda V *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V)) :
    (2 * Real.sqrt (2 * (Real.exp (-3) / Real.pi ^ 2) * ‖V‖ ^ 2) / (1 + K)) *
        Real.sqrt (Real.log (2 * lambda)⁻¹) ≤ D.massiveResponse hlambda V := by
  have hmass : 0 < 2 * lambda := by positivity
  have hL : 0 ≤ Real.log (2 * lambda)⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ hmass).2 h2lambda)
  apply D.sqrt_mul_le_massiveResponse_of_dualEnergy hlambda V
    (by positivity : 0 ≤ 2 * (Real.exp (-3) / Real.pi ^ 2) * ‖V‖ ^ 2)
    hL hK ha1
  · convert hMinusEnergy_lower_of_nonnegative_baseCovariance D hlambda h2lambda V hcov using 1
    ring
  · exact hskew


/-- The same conditional response window specialized to the literal physical
current `D.phi i`; no normalization or source replacement is made. -/
theorem sqrt_log_two_mass_le_massiveResponse_phi_of_nonnegative_baseCovariance
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (h2lambda : 2 * lambda ≤ 1) (i : Axis) {K : ℝ} (hK : 0 ≤ K)
    (ha1 : 1 ≤ D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))
    (hcov : ∀ z : Lattice, 0 ≤ re ⟪D.phi i, D.translateL z (D.phi i)⟫_ℂ)
    (hskew : D.dissipativeSkewPair.dualSkewEnergy hlambda (D.phi i) ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))) :
    (2 * Real.sqrt (2 * (Real.exp (-3) / Real.pi ^ 2) * ‖D.phi i‖ ^ 2) / (1 + K)) *
        Real.sqrt (Real.log (2 * lambda)⁻¹) ≤ D.massiveResponse hlambda (D.phi i) := by
  exact sqrt_log_two_mass_le_massiveResponse_of_nonnegative_baseCovariance
    D hlambda h2lambda (D.phi i) hK ha1 hcov hskew


end

end SquareIce.Analysis.NonperiodicWalkEnergy
