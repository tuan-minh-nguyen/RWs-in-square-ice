import SquareIce.Analysis.O2QuantitativeMass
import SquareIce.Analysis.NonperiodicResponseLogWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# O2: vanishing massive residual for finite-covariance-range observables

The previously audited nonperiodic Green energy and logarithmic coefficient
bound suffice for the qualitative mass-zero limit. We do not claim the
sharper order in celmass, nor finite covariance range for a new stream.
Pending elaboration and axiom audit.
-/

open scoped InnerProduct BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate Topology
open MeasureTheory InnerProductSpace RCLike Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroCovariance

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Analysis.NonperiodicWalkEnergy
open SquareIce.MassiveHeat
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection

noncomputable section

/-- The squared norm of the mass residual is bounded by mass times the
actual resolvent energy. -/
theorem norm_mass_walkResolvent_sq_le_energy (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (V : phaseH D) :
    ‖(μ : ℂ) • walkResolvent D 2 μ V‖ ^ 2 ≤ μ * walkDualEnergy D μ V := by
  rw [walkDualEnergy_eq_faceEnergy D hμ, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hμ]
  have h := mul_nonneg hμ.le (sq_nonneg ‖phaseFaceMap D (walkResolvent D 2 μ V)‖)
  nlinarith only [h]

/-- A finite covariance range bounds the squared mass residual on the
actual augmented carrier. -/
theorem norm_mass_walkResolvent_sq_le_covarianceRange (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (V : phaseH D) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪V, translateLp D 2 z V⟫_ℂ = 0) :
    ‖(μ : ℂ) • walkResolvent D 2 μ V‖ ^ 2 ≤
      μ * (((2 * R + 1) ^ 2 : ℕ) * (4 * (Real.log (1 + μ⁻¹) + 1)) * ‖V‖ ^ 2) := by
  apply (norm_mass_walkResolvent_sq_le_energy D hμ V).trans
  apply mul_le_mul_of_nonneg_left _ hμ.le
  exact (le_abs_self _).trans
    (abs_walkDualEnergy_le_of_covarianceRange D hμ (greenLogCap_nonneg hμ)
      (massiveWalkKernel_le_four_mul_log_window hμ) V R hzero)

/-- The scalar factor in the finite-range bound tends to zero along any
positive mass sequence tending to zero. -/
lemma tendsto_mass_mul_greenLog (m : ℕ → ℝ)
    (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0)) :
    Tendsto (fun n => m n * (Real.log (1 + (m n)⁻¹) + 1)) atTop (𝓝 0) := by
  have hm' : Tendsto m atTop (𝓝[Set.Ioi 0] (0 : ℝ)) :=
    tendsto_inf.2 ⟨hm0, tendsto_principal.mpr (Eventually.of_forall hm)⟩
  have hlog := (tendsto_log_mul_rpow_nhdsGT_zero
    (show 0 < (1 : ℝ) by norm_num)).comp hm'
  have hlog' : Tendsto (fun n => m n * Real.log (m n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, mul_comm] using hlog
  have hplus : Tendsto (fun n => 1 + m n) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hm0
  have hlogplus : Tendsto (fun n => Real.log (1 + m n)) atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hplus
  have hmain := ((hm0.mul hlogplus).sub hlog').add hm0
  simp only [Real.log_one, mul_zero, sub_zero, add_zero] at hmain
  convert hmain using 1
  funext n
  have he : 1 + (m n)⁻¹ = (1 + m n) / m n := by
    field_simp [ne_of_gt (hm n)]
    ring
  rw [he, Real.log_div
    (ne_of_gt (by linarith [hm n] : (0 : ℝ) < 1 + m n)) (ne_of_gt (hm n))]
  ring

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroCovariance
