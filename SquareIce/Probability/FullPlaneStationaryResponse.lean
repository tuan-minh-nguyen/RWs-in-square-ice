import SquareIce.Probability.FullPlaneWalk

/-!
# Annealed one-skeleton-step response on a stationary full plane

For the actual `FullPlaneWalk.oneStepEnvironmentLaw`, we identify the average
of the one-step environment expectation with the bounded operator
`StationaryModel.G`.  The result is an iterated-integral identity, so it does
not assume measurability of the quenched kernel in its environment variable.
The observable is a bounded cylinder function; no full-plane Gibbs existence,
semigroup statement, stationarity of path increments, or asymptotic estimate is
asserted.
-/

open Filter Finset Function MeasurableSpace MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- Complex form of the paper's environment generator, with the same forward
and backward rates as `InfiniteVolume.StationaryModel.G`. -/
def complexEnvironmentGenerator (F : Environment → ℂ) (ω : Environment) : ℂ :=
  ∑ i : Axis,
    (forwardRate i ω * (F (translate (step i) ω) - F ω) +
      backwardRate i ω * (F (translate (-step i) ω) - F ω))

lemma complexEnvironmentGenerator_re (F : Environment → ℂ) (ω : Environment) :
    (complexEnvironmentGenerator F ω).re =
      environmentGenerator (fun η => (F η).re) ω := by
  rw [environmentGenerator_eq_paper]
  simp [complexEnvironmentGenerator, forwardRate, backwardRate]

lemma complexEnvironmentGenerator_im (F : Environment → ℂ) (ω : Environment) :
    (complexEnvironmentGenerator F ω).im =
      environmentGenerator (fun η => (F η).im) ω := by
  rw [environmentGenerator_eq_paper]
  simp [complexEnvironmentGenerator, forwardRate, backwardRate]

lemma measurable_complexEnvironmentGenerator {F : Environment → ℂ}
    (hF : Measurable F) : Measurable (complexEnvironmentGenerator F) := by
  unfold complexEnvironmentGenerator
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_forwardRate i).mul
    ((hF.comp (measurable_translate (step i))).sub hF)).add
      ((measurable_backwardRate i).mul
        ((hF.comp (measurable_translate (-step i))).sub hF))

lemma norm_complexEnvironmentGenerator_le (F : BoundedCylinder) (ω : Environment) :
    ‖complexEnvironmentGenerator F.toFun ω‖ ≤ 8 * F.bound := by
  have hforward (i : Axis) (z : Lattice) :
      ‖forwardRate i ω * (F.toFun (translate z ω) - F.toFun ω)‖ ≤ 2 * F.bound := by
    rw [norm_mul]
    have hdiff : ‖F.toFun (translate z ω) - F.toFun ω‖ ≤ 2 * F.bound := by
      calc
        ‖F.toFun (translate z ω) - F.toFun ω‖ ≤
            ‖F.toFun (translate z ω)‖ + ‖F.toFun ω‖ := norm_sub_le _ _
        _ ≤ F.bound + F.bound := add_le_add (F.norm_le _) (F.norm_le _)
        _ = 2 * F.bound := by ring
    calc
      ‖forwardRate i ω‖ * ‖F.toFun (translate z ω) - F.toFun ω‖ ≤
          1 * (2 * F.bound) := mul_le_mul (norm_forwardRate i ω) hdiff
            (norm_nonneg _) (by norm_num)
      _ = 2 * F.bound := by ring
  have hbackward (i : Axis) (z : Lattice) :
      ‖backwardRate i ω * (F.toFun (translate z ω) - F.toFun ω)‖ ≤ 2 * F.bound := by
    rw [norm_mul]
    have hdiff : ‖F.toFun (translate z ω) - F.toFun ω‖ ≤ 2 * F.bound := by
      calc
        ‖F.toFun (translate z ω) - F.toFun ω‖ ≤
            ‖F.toFun (translate z ω)‖ + ‖F.toFun ω‖ := norm_sub_le _ _
        _ ≤ F.bound + F.bound := add_le_add (F.norm_le _) (F.norm_le _)
        _ = 2 * F.bound := by ring
    calc
      ‖backwardRate i ω‖ * ‖F.toFun (translate z ω) - F.toFun ω‖ ≤
          1 * (2 * F.bound) := mul_le_mul (norm_backwardRate i ω) hdiff
            (norm_nonneg _) (by norm_num)
      _ = 2 * F.bound := by ring
  calc
    ‖complexEnvironmentGenerator F.toFun ω‖ ≤
        ∑ i : Axis, ‖forwardRate i ω * (F.toFun (translate (step i) ω) - F.toFun ω) +
          backwardRate i ω * (F.toFun (translate (-step i) ω) - F.toFun ω)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Axis, (4 * F.bound) := by
      apply Finset.sum_le_sum
      intro i _
      exact (norm_add_le _ _).trans
        ((add_le_add (hforward i (step i)) (hbackward i (-step i))).trans_eq
          (by ring))
    _ = 8 * F.bound := by simp; ring

lemma integrable_complexEnvironmentGenerator (D : StationaryModel)
    (F : BoundedCylinder) : Integrable (complexEnvironmentGenerator F.toFun) D.π := by
  exact Integrable.of_bound
    (measurable_complexEnvironmentGenerator F.cylinder.measurable).aestronglyMeasurable
    (8 * F.bound) (ae_of_all _ (norm_complexEnvironmentGenerator_le F))

/-- The complex one-step formula follows from the already proved real formula
on the real and imaginary parts.  No new path-law formula is assumed. -/
theorem integral_oneStepEnvironmentLaw_complex (F : BoundedCylinder)
    (hF : Measurable F.toFun) (ω : Environment) (start : Lattice) :
    ∫ η, F.toFun η ∂oneStepEnvironmentLaw ω start =
      F.toFun (translate start ω) +
        complexEnvironmentGenerator F.toFun (translate start ω) / 2 := by
  have hint : Integrable F.toFun (oneStepEnvironmentLaw ω start) :=
    Integrable.of_bound hF.aestronglyMeasurable F.bound
      (ae_of_all _ F.norm_le)
  have hre := integral_oneStepEnvironmentLaw_eq_generator
    (fun η => (F.toFun η).re) hF.re ω start
  have him := integral_oneStepEnvironmentLaw_eq_generator
    (fun η => (F.toFun η).im) hF.im ω start
  have hdiv_re (z : ℂ) : (z / (2 : ℂ)).re = z.re / 2 := by
    norm_num [Complex.div_re]
  have hdiv_im (z : ℂ) : (z / (2 : ℂ)).im = z.im / 2 := by
    norm_num [Complex.div_im]
  apply Complex.ext
  · calc
      (∫ η, F.toFun η ∂oneStepEnvironmentLaw ω start).re =
          ∫ η, (F.toFun η).re ∂oneStepEnvironmentLaw ω start := by
        symm
        simpa only [RCLike.re_eq_complex_re] using (integral_re hint)
      _ = _ := by
        rw [Complex.add_re, hdiv_re, complexEnvironmentGenerator_re]
        exact hre
  · calc
      (∫ η, F.toFun η ∂oneStepEnvironmentLaw ω start).im =
          ∫ η, (F.toFun η).im ∂oneStepEnvironmentLaw ω start := by
        symm
        simpa only [RCLike.im_eq_complex_im] using (integral_im hint)
      _ = _ := by
        rw [Complex.add_im, hdiv_im, complexEnvironmentGenerator_im]
        exact him

/-- Average the actual complex generator against any `L²` vector represented
(almost everywhere) by the bounded cylinder observable. -/
theorem integral_complexEnvironmentGenerator_eq_expectation_G (D : StationaryModel)
    (F : BoundedCylinder) (v : D.H) (hv : v =ᵐ[D.π] F.toFun) :
    ∫ ω, complexEnvironmentGenerator F.toFun ω ∂D.π = D.expectation (D.G v) := by
  rw [D.expectation_apply]
  apply integral_congr_ae
  filter_upwards [D.coeFn_G v, hv,
    D.ae_translate (step 0) hv, D.ae_translate (-step 0) hv,
    D.ae_translate (step 1) hv, D.ae_translate (-step 1) hv]
      with ω hG h0 hp0 hn0 hp1 hn1
  rw [hG]
  simp only [complexEnvironmentGenerator, Fin.sum_univ_two]
  rw [hp0, hn0, hp1, hn1, h0]

/-- **Exact annealed one-skeleton-step response.**  The inner law is the law
constructed from the actual outgoing square-ice rates, not a generic kernel.
The normalization is the skeleton-uniformization value `P + G/2`. -/
theorem annealed_oneStepEnvironmentLaw_eq_expectation_add_G_div_two
    (D : StationaryModel) (F : BoundedCylinder) (start : Lattice) :
    ∫ ω, (∫ η, F.toFun η ∂oneStepEnvironmentLaw ω start) ∂D.π =
      D.expectation (F.toL2 D) + D.expectation (D.G (F.toL2 D)) / 2 := by
  have hFmeas : Measurable F.toFun := F.cylinder.measurable
  have hFint : Integrable F.toFun D.π :=
    Integrable.of_bound hFmeas.aestronglyMeasurable F.bound
      (ae_of_all _ F.norm_le)
  have hGint := integrable_complexEnvironmentGenerator D F
  have hFtrans : Integrable (fun ω => F.toFun (translate start ω)) D.π := by
    change Integrable (F.toFun ∘ translate start) D.π
    exact (D.stationary start).integrable_comp_of_integrable hFint
  have hGtrans : Integrable
      (fun ω => complexEnvironmentGenerator F.toFun (translate start ω)) D.π := by
    change Integrable (complexEnvironmentGenerator F.toFun ∘ translate start) D.π
    exact (D.stationary start).integrable_comp_of_integrable hGint
  calc
    ∫ ω, (∫ η, F.toFun η ∂oneStepEnvironmentLaw ω start) ∂D.π =
        ∫ ω, (F.toFun (translate start ω) +
          complexEnvironmentGenerator F.toFun (translate start ω) / 2) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => integral_oneStepEnvironmentLaw_complex F hFmeas ω start
    _ = (∫ ω, F.toFun (translate start ω) ∂D.π) +
        (∫ ω, complexEnvironmentGenerator F.toFun (translate start ω) ∂D.π) / 2 := by
      rw [integral_add hFtrans (hGtrans.div_const 2), integral_div]
    _ = (∫ ω, F.toFun ω ∂D.π) +
        (∫ ω, complexEnvironmentGenerator F.toFun ω ∂D.π) / 2 := by
      rw [D.integral_translate start F.toFun,
        D.integral_translate start (complexEnvironmentGenerator F.toFun)]
    _ = D.expectation (F.toL2 D) + D.expectation (D.G (F.toL2 D)) / 2 := by
      have hFexp : (∫ ω, F.toFun ω ∂D.π) = D.expectation (F.toL2 D) := by
        rw [D.expectation_apply]
        exact integral_congr_ae (MemLp.coeFn_toLp (F.memLp D 2)).symm
      rw [integral_complexEnvironmentGenerator_eq_expectation_G D F (F.toL2 D)
        (MemLp.coeFn_toLp (F.memLp D 2)), hFexp]

#print axioms SquareIce.FullPlaneWalk.integral_oneStepEnvironmentLaw_complex
#print axioms SquareIce.FullPlaneWalk.integral_complexEnvironmentGenerator_eq_expectation_G
#print axioms SquareIce.FullPlaneWalk.annealed_oneStepEnvironmentLaw_eq_expectation_add_G_div_two

end
end SquareIce.FullPlaneWalk
