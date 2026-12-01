import SquareIce.Analysis.O2HodgeProjection
import SquareIce.Analysis.O2GeneralVectorProjection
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

/-- The mass residual tends strongly to zero on every observable with
finite covariance range, without periodicity or a spectral density axiom. -/
theorem tendsto_mass_walkResolvent_zero_of_covarianceRange (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (V : phaseH D) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪V, translateLp D 2 z V⟫_ℂ = 0) :
    Tendsto (fun n => (m n : ℂ) • walkResolvent D 2 (m n) V) atTop (𝓝 0) := by
  let C : ℝ := 4 * (((2 * R + 1) ^ 2 : ℕ) : ℝ) * ‖V‖ ^ 2
  have hlim : Tendsto (fun n => C * (m n * (Real.log (1 + (m n)⁻¹) + 1)))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_mass_mul_greenLog m hm hm0)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' := hN n hn
  rw [Real.dist_eq, sub_zero] at hn'
  have hb := norm_mass_walkResolvent_sq_le_covarianceRange D (hm n) V R hzero
  have he : ‖(m n : ℂ) • walkResolvent D 2 (m n) V‖ ^ 2 ≤
      C * (m n * (Real.log (1 + (m n)⁻¹) + 1)) := by
    dsimp [C]
    apply hb.trans_eq
    ring
  rw [dist_eq_norm, sub_zero]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1
    (he.trans_lt ((le_abs_self _).trans_lt hn'))

/-- The vanishing mass term is preserved by every actual augmented translation. -/
theorem tendsto_mass_walkResolvent_zero_translate (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (V : phaseH D) (a : Lattice)
    (hV : Tendsto (fun n => (m n : ℂ) • walkResolvent D 2 (m n) V)
      atTop (𝓝 0)) :
    Tendsto (fun n => (m n : ℂ) • walkResolvent D 2 (m n)
      (phaseTranslate D a V)) atTop (𝓝 0) := by
  have h := ((phaseTranslate D a).continuous.tendsto 0).comp hV
  have he (n : ℕ) :
      walkResolvent D 2 (m n) (phaseTranslate D a V) =
        phaseTranslate D a (walkResolvent D 2 (m n) V) := by
    exact congrArg (fun L : phaseH D →L[ℂ] phaseH D => L V)
      (convolutionOperator_comp_translate_comm D 2 a (summable_complexWalkKernel (hm n)))
  simpa only [Function.comp_def, map_smul, map_zero, he] using h

/-- The two physical current rows have vanishing mass residual whenever the
scalar stream does. No separate covariance assertion on the current is used. -/
theorem tendsto_mass_walkResolvent_zero_streamCurrent (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (ψ : phaseH D) (a b : ℂ)
    (hψ : Tendsto (fun n => (m n : ℂ) • walkResolvent D 2 (m n) ψ)
      atTop (𝓝 0)) (k : Fin 2) :
    Tendsto (fun n => (m n : ℂ) • walkResolvent D 2 (m n)
      (streamCurrent D ψ a b k)) atTop (𝓝 0) := by
  have h0 := tendsto_mass_walkResolvent_zero_translate D m hm ψ (-step 0) hψ
  have h1 := tendsto_mass_walkResolvent_zero_translate D m hm ψ (-step 1) hψ
  fin_cases k
  · change Tendsto (fun n => (m n : ℂ) • walkResolvent D 2 (m n)
      (streamCurrent D ψ a b 0)) atTop (𝓝 0)
    have h := (tendsto_const_nhds (x := b)).smul (hψ.neg.sub h1)
    convert h using 1
    · funext n
      simp only [streamCurrent_zero, map_smul, map_neg, map_sub]
      module
    · simp
  · change Tendsto (fun n => (m n : ℂ) • walkResolvent D 2 (m n)
      (streamCurrent D ψ a b 1)) atTop (𝓝 0)
    have h := (tendsto_const_nhds (x := a)).smul (hψ.add h0)
    convert h using 1
    · funext n
      simp only [streamCurrent_one, map_smul, map_add]
      module
    · simp

/-- The second celprojection limit for the literal general stream current.
The only additional datum is the finite covariance range of the scalar
stream; its actual construction is an independent geometric obligation. -/
theorem tendsto_curlGradient_streamCurrent_complement (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (ψ : phaseH D) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪ψ, translateLp D 2 z ψ⟫_ℂ = 0)
    (a b : ℂ) (k : Fin 2) :
    Tendsto (fun n => curlGradient D
      (walkResolvent D 2 (m n) ((curlGradient D).adjoint (streamCurrent D ψ a b))) k) atTop
      (𝓝 (streamCurrent D ψ a b k -
        ((forwardGradient D).range.topologicalClosure.starProjection
          (streamCurrent D ψ a b)) k)) := by
  apply tendsto_curlGradient_complement_row D m hm hm0
  exact tendsto_mass_walkResolvent_zero_streamCurrent D m hm ψ a b
    (tendsto_mass_walkResolvent_zero_of_covarianceRange D m hm hm0 ψ R hzero) k

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroCovariance
