import SquareIce.Analysis.O2HodgeProjection
import SquareIce.Analysis.FiniteCovarianceResolvent
import SquareIce.Analysis.WalkHeatBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# O2: quantitative mass residual via a two-mass comparison

The finite covariance range and the previously verified heat probability
bound give the order mu R^2 ||f||_2^2 without a spectral measure. The
actual regularized cutoff still needs its covariance and moment bounds.
Pending elaboration and axiom audit.
-/

open scoped BigOperators ENNReal NNReal InnerProduct ComplexConjugate Topology
open MeasureTheory InnerProductSpace RCLike ComplexConjugate Filter Set

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2QuantitativeMass

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
open SquareIce.Analysis.NonperiodicWalkEnergy
open SquareIce.MassiveHeat

noncomputable section

/-- Exact symmetry of the real part of the massive normal operator. -/
lemma re_inner_phaseFaceMassiveOperator (D : StationaryModel)
    (μ : ℝ) (u v : phaseH D) :
    re ⟪phaseFaceMassiveOperator D μ u, v⟫_ℂ =
      re ⟪u, phaseFaceMassiveOperator D μ v⟫_ℂ := by
  simp only [phaseFaceMassiveOperator, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, (phaseFaceMap D).adjoint_inner_left,
    (phaseFaceMap D).adjoint_inner_right]

/-- Symmetry of the actual positive-mass resolvent, proved from its
two normal equations. -/
theorem re_inner_walkResolvent_symm (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (u v : phaseH D) :
    re ⟪u, walkResolvent D 2 μ v⟫_ℂ =
      re ⟪walkResolvent D 2 μ u, v⟫_ℂ := by
  have hu : phaseFaceMassiveOperator D μ (walkResolvent D 2 μ u) = u := by
    rw [phaseFaceMassiveOperator_eq]
    exact phaseMassiveOperator_walkResolvent_apply D 2 hμ u
  have hv : phaseFaceMassiveOperator D μ (walkResolvent D 2 μ v) = v := by
    rw [phaseFaceMassiveOperator_eq]
    exact phaseMassiveOperator_walkResolvent_apply D 2 hμ v
  calc
    _ = re ⟪phaseFaceMassiveOperator D μ (walkResolvent D 2 μ u),
        walkResolvent D 2 μ v⟫_ℂ := by rw [hu]
    _ = re ⟪walkResolvent D 2 μ u,
        phaseFaceMassiveOperator D μ (walkResolvent D 2 μ v)⟫_ℂ :=
      re_inner_phaseFaceMassiveOperator D μ _ _
    _ = _ := by rw [hv]

/-- The squared mass residual is controlled by a difference of two
positive-mass energies. No approximation of a singular operator occurs. -/
theorem norm_mass_walkResolvent_sq_le_energy_difference (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (V : phaseH D) :
    ‖(μ : ℂ) • walkResolvent D 2 μ V‖ ^ 2 ≤
      2 * μ * (walkDualEnergy D (μ / 2) V - walkDualEnergy D μ V) := by
  let u := walkResolvent D 2 μ V
  let v := walkResolvent D 2 (μ / 2) V
  have hhalf : 0 < μ / 2 := by positivity
  have hd : v - u = ((μ / 2 : ℝ) : ℂ) • walkResolvent D 2 (μ / 2) u := by
    simpa only [u, v, show μ - μ / 2 = μ / 2 by ring] using
      walkResolvent_sub_resolvent D 2 hhalf hμ V
  have hu : v = u + ((μ / 2 : ℝ) : ℂ) • walkResolvent D 2 (μ / 2) u := by
    rw [← hd]
    abel
  have he : walkDualEnergy D (μ / 2) V - walkDualEnergy D μ V =
      (μ / 2) * re ⟪v, u⟫_ℂ := by
    calc
      _ = re ⟪V, v - u⟫_ℂ := by
        simp only [walkDualEnergy, u, v, inner_sub_right, map_sub]
      _ = (μ / 2) * re ⟪V, walkResolvent D 2 (μ / 2) u⟫_ℂ := by
        rw [hd, inner_smul_right]
        exact RCLike.re_ofReal_mul (K := ℂ) (μ / 2) _
      _ = _ := by rw [re_inner_walkResolvent_symm D hhalf]
  have hi : re ⟪v, u⟫_ℂ = ‖u‖ ^ 2 + (μ / 2) * walkDualEnergy D (μ / 2) u := by
    rw [hu, inner_add_left, inner_smul_left, Complex.conj_ofReal, map_add,
      inner_self_eq_norm_sq]
    calc
      _ = ‖u‖ ^ 2 + (μ / 2) * re ⟪walkResolvent D 2 (μ / 2) u, u⟫_ℂ := by
        exact congrArg (fun t : ℝ => ‖u‖ ^ 2 + t)
          (RCLike.re_ofReal_mul (K := ℂ) (μ / 2)
            ⟪walkResolvent D 2 (μ / 2) u, u⟫_ℂ)
      _ = _ := by rw [inner_re_symm (walkResolvent D 2 (μ / 2) u) u]; rfl
  have hpos := walkDualEnergy_nonneg D hhalf u
  have hbound : (μ / 2) * ‖u‖ ^ 2 ≤
      walkDualEnergy D (μ / 2) V - walkDualEnergy D μ V := by
    rw [he, hi]
    nlinarith only [mul_nonneg hhalf.le (mul_nonneg hhalf.le hpos)]
  change ‖(μ : ℂ) • u‖ ^ 2 ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
  have hh := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2 * μ by positivity)
  nlinarith only [hh]

/-- The difference of the two actual Green coefficients is nonnegative
and uniformly bounded by four. -/
theorem green_halfMass_sub_bounds {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    0 ≤ massiveWalkKernel (μ / 2) z - massiveWalkKernel μ z ∧
      massiveWalkKernel (μ / 2) z - massiveWalkKernel μ z ≤ 4 := by
  have hhalf : 0 < μ / 2 := by positivity
  let f : ℝ → ℝ := fun s => Real.exp (-((μ / 2) * s)) *
    productKernel (classicalWalkKernel s) z
  let g : ℝ → ℝ := fun s => Real.exp (-(μ * s)) *
    productKernel (classicalWalkKernel s) z
  have hf : IntegrableOn f (Ioi 0) := integrableOn_damped_productKernel hhalf z
  have hg : IntegrableOn g (Ioi 0) := integrableOn_damped_productKernel hμ z
  have he : massiveWalkKernel (μ / 2) z - massiveWalkKernel μ z =
      ∫ s in Ioi (0 : ℝ), (f s - g s) := by
    rw [integral_sub hf hg]
    rfl
  rw [he]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 ≤ s := hs.le
    dsimp [f, g]
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_right _ (productKernel_classicalWalkKernel_nonneg hs' z)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hμ.le hs']
  · have hmajor : IntegrableOn (fun s : ℝ =>
        (4 * (μ / 2)) * Real.exp (-((μ / 2) * s))) (Ioi 0) :=
      (integrableOn_damped_exp hhalf).const_mul _
    calc
      _ ≤ ∫ s in Ioi (0 : ℝ), (4 * (μ / 2)) * Real.exp (-((μ / 2) * s)) := by
        apply integral_mono_ae (hf.sub hg) hmajor
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs' : 0 ≤ s := hs.le
        let a : ℝ := (μ / 2) * s
        have ha : 0 ≤ a := mul_nonneg hhalf.le hs'
        have hfactor : 1 - Real.exp (-a) ≤ a := by
          linarith only [Real.add_one_le_exp (-a)]
        have hprod := productKernel_classicalWalkKernel_le_four_div_one_add hs' z
        have hp := productKernel_classicalWalkKernel_nonneg hs' z
        have hsa : a * (4 / (1 + s)) ≤ 4 * (μ / 2) := by
          dsimp [a]
          rw [← mul_div_assoc]
          apply (div_le_iff₀ (by linarith : 0 < 1 + s)).2
          nlinarith only [hhalf.le]
        have hrewrite : f s - g s =
            Real.exp (-a) * ((1 - Real.exp (-a)) *
              productKernel (classicalWalkKernel s) z) := by
          dsimp [f, g, a]
          rw [show -(μ * s) = -((μ / 2) * s) + -((μ / 2) * s) by ring,
            Real.exp_add]
          ring
        rw [Pi.sub_apply, hrewrite]
        change _ ≤ (4 * (μ / 2)) * Real.exp (-a)
        calc
          _ ≤ Real.exp (-a) * (a * productKernel (classicalWalkKernel s) z) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfactor hp)
              (Real.exp_nonneg _)
          _ ≤ Real.exp (-a) * (a * (4 / (1 + s))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod ha)
              (Real.exp_nonneg _)
          _ ≤ _ := by
            rw [mul_comm (4 * (μ / 2))]
            exact mul_le_mul_of_nonneg_left hsa (Real.exp_nonneg _)
      _ = 4 := by
        rw [integral_const_mul]
        simp only [← neg_mul]
        rw [integral_exp_mul_Ioi (by linarith : -(μ / 2) < 0) 0]
        simp only [mul_zero, Real.exp_zero]
        field_simp [ne_of_gt hμ]

/-- Finite covariance range provides the sharp order required by celmass,
with an explicit constant. Only the already proved Green and covariance
identities are used. -/
theorem norm_mass_walkResolvent_sq_le_linear_mass (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (V : phaseH D) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪V, translateLp D 2 z V⟫_ℂ = 0) :
    ‖(μ : ℂ) • walkResolvent D 2 μ V‖ ^ 2 ≤
      8 * μ * (((2 * R + 1) ^ 2 : ℕ) : ℝ) * ‖V‖ ^ 2 := by
  have hhalf : 0 < μ / 2 := by positivity
  have hE : walkDualEnergy D (μ / 2) V - walkDualEnergy D μ V ≤
      4 * (((2 * R + 1) ^ 2 : ℕ) : ℝ) * ‖V‖ ^ 2 := by
    rw [walkDualEnergy_eq_sum_covarianceBox D hhalf V R hzero,
      walkDualEnergy_eq_sum_covarianceBox D hμ V R hzero, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _z ∈ covarianceBox R, 4 * ‖V‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro z hz
        rw [← sub_mul]
        have hg := green_halfMass_sub_bounds hμ z
        have hc : re ⟪V, translateLp D 2 z V⟫_ℂ ≤ ‖V‖ ^ 2 := by
          calc
            _ ≤ |re ⟪V, translateLp D 2 z V⟫_ℂ| := le_abs_self _
            _ ≤ ‖⟪V, translateLp D 2 z V⟫_ℂ‖ := RCLike.abs_re_le_norm _
            _ ≤ ‖V‖ * ‖translateLp D 2 z V‖ := norm_inner_le_norm _ _
            _ = _ := by rw [norm_translateLp]; ring
        exact (mul_le_mul_of_nonneg_left hc hg.1).trans
          (mul_le_mul_of_nonneg_right hg.2 (sq_nonneg ‖V‖))
      _ = _ := by
        simp only [Finset.sum_const, covarianceBox_card, nsmul_eq_mul]
        push_cast
        ring
  have h := (norm_mass_walkResolvent_sq_le_energy_difference D hμ V).trans
    (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 * μ))
  apply h.trans_eq
  ring

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2QuantitativeMass

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroCovariance

open SquareIce.InfiniteVolume PhaseAugmented
open PhaseAugmented.StreamResolvent.O2ForwardProjection
open PhaseAugmented.StreamResolvent.O2HodgeProjection
open PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open PhaseAugmented.StreamResolvent.O2QuantitativeMass

noncomputable section

/-- The massive residual tends to zero along any positive mass sequence
when the covariance has finite range. -/
theorem tendsto_mass_walkResolvent_zero_of_covarianceRange (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (V : phaseH D) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪V, translateLp D 2 z V⟫_ℂ = 0) :
    Tendsto (fun n => (m n : ℂ) • walkResolvent D 2 (m n) V) atTop (𝓝 0) := by
  let C : ℝ := 8 * (((2 * R + 1) ^ 2 : ℕ) : ℝ) * ‖V‖ ^ 2
  have hc : Tendsto (fun n => m n * C) atTop (𝓝 (0 : ℝ)) := by
    simpa using hm0.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hlim := hN n hn
  rw [Real.dist_eq, sub_zero] at hlim
  have hb := norm_mass_walkResolvent_sq_le_linear_mass D (hm n) V R hzero
  have he : ‖(m n : ℂ) • walkResolvent D 2 (m n) V‖ ^ 2 ≤ m n * C := by
    dsimp only [C]
    exact hb.trans_eq (by ring)
  rw [dist_eq_norm, sub_zero]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1
    (he.trans_lt ((le_abs_self _).trans_lt hlim))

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
