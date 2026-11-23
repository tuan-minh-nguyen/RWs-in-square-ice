import SquareIce.Analysis.SecondFamilyUniformHeatKernel
import SquareIce.Analysis.MassiveWalkHeatEquation
import SquareIce.InfiniteVolume.PhaseSectorBridge

/-!
# Actual phase-field correctors and their massive convolution symbols

The input is a genuine observable on the checkerboard-phase-augmented square-ice
law. The forcing is the literal `D_-^* ± D_+^*` formula from `lem:mult` (with
`D_+ f = f ∘ τ_(e1+e2) - f` and `D_- f = f ∘ τ_e2 - f ∘ τ_e1`). The corrector
is convolution by the proved massive classical-walk Green kernel. We prove its
resolvent equation and identify it with the reflected second-family Fourier
kernels; the reflection is necessary because the forcing uses adjoints.

No finite-band construction, height integrability assertion, or first-family
bound is assumed. The `8*sqrt(pi)` estimate is only for `sqrt(mu)` times the
scalar corrector.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

noncomputable section

/-- Negate the displacement in a scalar convolution kernel. -/
def reflectCoefficient (K : Lattice → ℂ) : Lattice → ℂ := fun z => K (-z)

lemma summable_reflectCoefficient {K : Lattice → ℂ} (hK : Summable K) :
    Summable (reflectCoefficient K) := by
  exact (Equiv.neg Lattice).summable_iff.mpr hK

lemma tsum_norm_reflectCoefficient (K : Lattice → ℂ) :
    (∑' z, ‖reflectCoefficient K z‖) = ∑' z, ‖K z‖ := by
  exact (Equiv.neg Lattice).tsum_eq (fun z => ‖K z‖)

/-- The real massive Green coefficients, with their complex coercion exposed. -/
noncomputable def complexWalkKernel (μ : ℝ) : Lattice → ℂ :=
  fun z => (massiveWalkKernel μ z : ℂ)

lemma summable_complexWalkKernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (complexWalkKernel μ) :=
  Complex.summable_ofReal.2 (summable_massiveWalkKernel hμ)

lemma complexWalkKernel_eq_massiveFourierKernel {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    complexWalkKernel μ z = smoothPeriodicKernel2Lattice (massiveWalkPeriodicSymbol μ) z := by
  exact (ComplexJacobiAnger.smoothPeriodicKernel2Lattice_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ z).symm

/-- The time-integrated walk kernel is invariant under lattice inversion. -/
lemma massiveWalkKernel_neg (μ : ℝ) (z : Lattice) :
    massiveWalkKernel μ (-z) = massiveWalkKernel μ z := by
  unfold massiveWalkKernel
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [show productKernel (classicalWalkKernel s) (-z) =
      productKernel (classicalWalkKernel s) z by
    simp [productKernel, classicalWalkKernel_neg]]

lemma complexWalkKernel_neg (μ : ℝ) (z : Lattice) :
    complexWalkKernel μ (-z) = complexWalkKernel μ z := by
  exact congrArg (fun r : ℝ => (r : ℂ)) (massiveWalkKernel_neg μ z)

lemma summable_convolution_apply_terms (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : Lattice → ℂ} (hK : Summable K) (v : Lp ℂ p (law D)) :
    Summable (fun z => K z • translateLp D p z v) := by
  apply Summable.of_norm_bounded (hK.norm.mul_right ‖v‖)
  intro z
  simp [norm_smul]

/-- Scalar multiplication of a kernel is scalar multiplication of its operator. -/
theorem convolutionOperator_const_mul (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℂ) {K : Lattice → ℂ} (hK : Summable K) :
    convolutionOperator D p (fun z => c * K z) = c • convolutionOperator D p K := by
  apply ContinuousLinearMap.ext
  intro v
  rw [convolutionOperator_apply D p ((hK.mul_left c).congr (fun z => rfl)) v,
    ContinuousLinearMap.smul_apply, convolutionOperator_apply D p hK v]
  rw [← tsum_const_smul'' c]
  apply tsum_congr
  intro z
  simp [smul_smul]

/-- Addition of summable kernels gives addition of their convolution operators. -/
theorem convolutionOperator_add (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K Q : Lattice → ℂ} (hK : Summable K) (hQ : Summable Q) :
    convolutionOperator D p (fun z => K z + Q z) =
      convolutionOperator D p K + convolutionOperator D p Q := by
  apply ContinuousLinearMap.ext
  intro v
  rw [convolutionOperator_apply D p (hK.add hQ) v]
  simp only [add_apply]
  rw [convolutionOperator_apply D p hK v, convolutionOperator_apply D p hQ v]
  rw [← (summable_convolution_apply_terms D p hK v).tsum_add
    (summable_convolution_apply_terms D p hQ v)]
  apply tsum_congr
  intro z
  simp only [Pi.add_apply, add_smul]

/-- Subtraction of summable kernels gives subtraction of convolution operators. -/
theorem convolutionOperator_sub (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K Q : Lattice → ℂ} (hK : Summable K) (hQ : Summable Q) :
    convolutionOperator D p (fun z => K z - Q z) =
      convolutionOperator D p K - convolutionOperator D p Q := by
  apply ContinuousLinearMap.ext
  intro v
  rw [convolutionOperator_apply D p (hK.sub hQ) v]
  simp only [sub_apply]
  rw [convolutionOperator_apply D p hK v, convolutionOperator_apply D p hQ v]
  rw [← (summable_convolution_apply_terms D p hK v).tsum_sub
    (summable_convolution_apply_terms D p hQ v)]
  apply tsum_congr
  intro z
  simp only [Pi.sub_apply, sub_smul]

/-- Left translation re-indexes a convolution without reversing its coefficients. -/
theorem translate_comp_convolutionOperator (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : Lattice) {K : Lattice → ℂ} (hK : Summable K) :
    (translateLp D p a).toContinuousLinearMap.comp (convolutionOperator D p K) =
      convolutionOperator D p (translatedCoefficient a K) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, convolutionOperator_apply D p hK v]
  change translateLp D p a (∑' z, K z • translateLp D p z v) = _
  have hmap := (translateLp D p a).toContinuousLinearMap.map_tsum
    (summable_convolution_apply_terms D p hK v)
  change translateLp D p a (∑' z, K z • translateLp D p z v) =
    ∑' z, translateLp D p a (K z • translateLp D p z v) at hmap
  rw [hmap]
  rw [convolutionOperator_apply D p (summable_translatedCoefficient hK a) v]
  calc
    (∑' z, translateLp D p a (K z • translateLp D p z v)) =
        ∑' z, K z • translateLp D p (z + a) v := by
      apply tsum_congr
      intro z
      rw [map_smul, translateLp_add]
    _ = ∑' w, translatedCoefficient a K w • translateLp D p w v := by
      let e := Equiv.addRight a
      have h := e.tsum_eq (fun w => translatedCoefficient a K w • translateLp D p w v)
      dsimp [e] at h
      have hsimple : (∑' z, K z • translateLp D p (z + a) v) =
          ∑' z, translatedCoefficient a K (z + a) • translateLp D p (z + a) v := by
        apply tsum_congr
        intro z
        simp [translatedCoefficient]
      exact hsimple.trans h

lemma translateLp_translateLp_comm (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a z : Lattice) (v : Lp ℂ p (law D)) :
    translateLp D p z (translateLp D p a v) = translateLp D p a (translateLp D p z v) := by
  calc
    translateLp D p z (translateLp D p a v) = translateLp D p (a + z) v :=
      (translateLp_add D p a z v).symm
    _ = translateLp D p (z + a) v := by rw [add_comm]
    _ = translateLp D p a (translateLp D p z v) := translateLp_add D p z a v

/-- Scalar convolution commutes with every actual augmented translation. -/
theorem convolutionOperator_comp_translate_comm (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (a : Lattice) {K : Lattice → ℂ} (hK : Summable K) :
    (convolutionOperator D p K).comp (translateLp D p a).toContinuousLinearMap =
      (translateLp D p a).toContinuousLinearMap.comp (convolutionOperator D p K) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply]
  change convolutionOperator D p K (translateLp D p a v) =
    translateLp D p a (convolutionOperator D p K v)
  rw [convolutionOperator_apply D p hK (translateLp D p a v),
    convolutionOperator_apply D p hK v]
  have hmap := (translateLp D p a).toContinuousLinearMap.map_tsum
    (summable_convolution_apply_terms D p hK v)
  change translateLp D p a (∑' z, K z • translateLp D p z v) =
    ∑' z, translateLp D p a (K z • translateLp D p z v) at hmap
  rw [hmap]
  apply tsum_congr
  intro z
  rw [map_smul, translateLp_translateLp_comm]

/-- Convolution by the point mass at zero is the identity. -/
noncomputable def deltaKernel : Lattice → ℂ := fun z => if z = 0 then 1 else 0

lemma summable_deltaKernel : Summable deltaKernel := by
  apply summable_of_hasFiniteSupport
  have hs : Function.support deltaKernel ⊆ {0} := by
    intro z hz
    simp only [Function.mem_support, deltaKernel, ne_eq, ite_eq_right_iff,
      one_ne_zero, Classical.not_imp] at hz
    exact hz.1
  exact (Set.finite_singleton 0).subset hs

theorem convolutionOperator_deltaKernel (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    convolutionOperator D p deltaKernel = ContinuousLinearMap.id ℂ (Lp ℂ p (law D)) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [convolutionOperator_apply D p summable_deltaKernel v]
  rw [tsum_eq_single 0]
  · simp [deltaKernel]
  · intro z hz
    simp [deltaKernel, hz]

/-- The positive operator `D*D = 4I - T_e1 - T_-e1 - T_e2 - T_-e2` on augmented Lp. -/
noncomputable def phaseDirichlet (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  (4 : ℂ) • ContinuousLinearMap.id ℂ _ -
    (translateLp D p (step 0)).toContinuousLinearMap -
    (translateLp D p (-step 0)).toContinuousLinearMap -
    (translateLp D p (step 1)).toContinuousLinearMap -
    (translateLp D p (-step 1)).toContinuousLinearMap

/-- `mu*I + D*D` on actual phase-augmented observables. -/
noncomputable def phaseMassiveOperator (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : ℝ) : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  (μ : ℂ) • ContinuousLinearMap.id ℂ _ + phaseDirichlet D p

/-- The genuine Green-convolution resolvent. -/
noncomputable def walkResolvent (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : ℝ) : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  convolutionOperator D p (complexWalkKernel μ)

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent


namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

noncomputable section

/-- The exact kernel certificate for `(mu*I + D*D) * G = delta_0`. -/
noncomputable def massiveCertificateKernel (μ : ℝ) : Lattice → ℂ := fun z =>
  ((μ : ℂ) * complexWalkKernel μ z + (4 : ℂ) * complexWalkKernel μ z) -
    translatedCoefficient (step 0) (complexWalkKernel μ) z -
    translatedCoefficient (-step 0) (complexWalkKernel μ) z -
    translatedCoefficient (step 1) (complexWalkKernel μ) z -
    translatedCoefficient (-step 1) (complexWalkKernel μ) z

lemma summable_massiveCertificateKernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (massiveCertificateKernel μ) := by
  have hG := summable_complexWalkKernel hμ
  unfold massiveCertificateKernel
  exact (((((hG.mul_left (μ : ℂ)).add (hG.mul_left (4 : ℂ))).sub
    (summable_translatedCoefficient hG (step 0))).sub
    (summable_translatedCoefficient hG (-step 0))).sub
    (summable_translatedCoefficient hG (step 1))).sub
    (summable_translatedCoefficient hG (-step 1))

/-- The certificate convolves as the sum of its two mass terms and four translates. -/
lemma convolution_massiveCertificateKernel (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    convolutionOperator D p (massiveCertificateKernel μ) =
      convolutionOperator D p (fun z => (μ : ℂ) * complexWalkKernel μ z) +
      convolutionOperator D p (fun z => (4 : ℂ) * complexWalkKernel μ z) -
      convolutionOperator D p (translatedCoefficient (step 0) (complexWalkKernel μ)) -
      convolutionOperator D p (translatedCoefficient (-step 0) (complexWalkKernel μ)) -
      convolutionOperator D p (translatedCoefficient (step 1) (complexWalkKernel μ)) -
      convolutionOperator D p (translatedCoefficient (-step 1) (complexWalkKernel μ)) := by
  have hG := summable_complexWalkKernel hμ
  unfold massiveCertificateKernel
  rw [convolutionOperator_sub D p
    (((((hG.mul_left (μ : ℂ)).add (hG.mul_left (4 : ℂ))).sub
      (summable_translatedCoefficient hG (step 0))).sub
      (summable_translatedCoefficient hG (-step 0))).sub
      (summable_translatedCoefficient hG (step 1)))
    (summable_translatedCoefficient hG (-step 1))]
  rw [convolutionOperator_sub D p
    ((((hG.mul_left (μ : ℂ)).add (hG.mul_left (4 : ℂ))).sub
      (summable_translatedCoefficient hG (step 0))).sub
      (summable_translatedCoefficient hG (-step 0)))
    (summable_translatedCoefficient hG (step 1))]
  rw [convolutionOperator_sub D p
    (((hG.mul_left (μ : ℂ)).add (hG.mul_left (4 : ℂ))).sub
      (summable_translatedCoefficient hG (step 0)))
    (summable_translatedCoefficient hG (-step 0))]
  rw [convolutionOperator_sub D p
    ((hG.mul_left (μ : ℂ)).add (hG.mul_left (4 : ℂ)))
    (summable_translatedCoefficient hG (step 0))]
  rw [convolutionOperator_add D p (hG.mul_left (μ : ℂ)) (hG.mul_left (4 : ℂ))]

lemma massiveCertificateKernel_eq_delta {μ : ℝ} (hμ : 0 < μ) :
    massiveCertificateKernel μ = deltaKernel := by
  funext z
  have h := massiveWalkKernel_resolventEquation hμ z
  have h' : μ * massiveWalkKernel μ z - walkLaplacian (massiveWalkKernel μ) z =
      (if z = (0, 0) then 1 else 0) := by linarith
  have hc := congrArg (fun r : ℝ => (r : ℂ)) h'
  push_cast at hc
  simp only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero,
    Complex.ofReal_one] at hc
  unfold massiveCertificateKernel deltaKernel complexWalkKernel translatedCoefficient
  simp only [Pi.add_apply, Pi.sub_apply]
  change _ = (if z = (0, 0) then (1 : ℂ) else 0)
  rw [← hc]
  simp [walkLaplacian, step, Prod.sub_def]
  push_cast
  ring

/-- The Green convolution is a right inverse of the literal massive operator. -/
theorem phaseMassiveOperator_walkResolvent_apply (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ p (law D)) :
    phaseMassiveOperator D p μ (walkResolvent D p μ v) = v := by
  have hG := summable_complexWalkKernel hμ
  have h0 := translate_comp_convolutionOperator D p (step 0) hG
  have hn0 := translate_comp_convolutionOperator D p (-step 0) hG
  have h1 := translate_comp_convolutionOperator D p (step 1) hG
  have hn1 := translate_comp_convolutionOperator D p (-step 1) hG
  have hm := convolutionOperator_const_mul D p (μ : ℂ) hG
  have h4 := convolutionOperator_const_mul D p (4 : ℂ) hG
  have eval0 := congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v) h0
  have evaln0 := congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v) hn0
  have eval1 := congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v) h1
  have evaln1 := congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v) hn1
  have evalm := congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v) hm.symm
  have eval4 := congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v) h4.symm
  simp only [ContinuousLinearMap.comp_apply] at eval0 evaln0 eval1 evaln1
  simp only [smul_apply] at evalm eval4
  simp only [phaseMassiveOperator, phaseDirichlet, walkResolvent,
    add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  rw [evalm, eval4, eval0, evaln0, eval1, evaln1]
  have hcert := congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v)
    (convolution_massiveCertificateKernel D p hμ)
  simp only [add_apply, sub_apply] at hcert
  calc
    _ = convolutionOperator D p (massiveCertificateKernel μ) v := by
      rw [hcert]
      abel
    _ = convolutionOperator D p deltaKernel v := by rw [massiveCertificateKernel_eq_delta hμ]
    _ = v := by
      have heval := congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v)
        (convolutionOperator_deltaKernel D p)
      simpa using heval

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent


namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

noncomputable section

/-- The first scalar-stream forcing, in its explicit translated form valid on every Lp. -/
noncomputable def phaseForcingOne (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  (translateLp D p (-step 1)).toContinuousLinearMap -
    (translateLp D p (-step 0)).toContinuousLinearMap +
    (translateLp D p (-(step 0 + step 1))).toContinuousLinearMap -
    ContinuousLinearMap.id ℂ _

/-- The second scalar-stream forcing. -/
noncomputable def phaseForcingTwo (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  (translateLp D p (-step 1)).toContinuousLinearMap -
    (translateLp D p (-step 0)).toContinuousLinearMap -
    (translateLp D p (-(step 0 + step 1))).toContinuousLinearMap +
    ContinuousLinearMap.id ℂ _

/-- Coefficients of the first forcing after convolution by an arbitrary kernel K. -/
def forcingOneKernel (K : Lattice → ℂ) : Lattice → ℂ := fun z =>
  translatedCoefficient (-step 1) K z - translatedCoefficient (-step 0) K z +
    translatedCoefficient (-(step 0 + step 1)) K z - K z

/-- Coefficients of the second forcing after convolution by K. -/
def forcingTwoKernel (K : Lattice → ℂ) : Lattice → ℂ := fun z =>
  translatedCoefficient (-step 1) K z - translatedCoefficient (-step 0) K z -
    translatedCoefficient (-(step 0 + step 1)) K z + K z

lemma summable_forcingOneKernel {K : Lattice → ℂ} (hK : Summable K) :
    Summable (forcingOneKernel K) := by
  unfold forcingOneKernel
  exact (((summable_translatedCoefficient hK (-step 1)).sub
    (summable_translatedCoefficient hK (-step 0))).add
    (summable_translatedCoefficient hK (-(step 0 + step 1)))).sub hK

lemma summable_forcingTwoKernel {K : Lattice → ℂ} (hK : Summable K) :
    Summable (forcingTwoKernel K) := by
  unfold forcingTwoKernel
  exact (((summable_translatedCoefficient hK (-step 1)).sub
    (summable_translatedCoefficient hK (-step 0))).sub
    (summable_translatedCoefficient hK (-(step 0 + step 1)))).add hK

/-- Convolution exchanges the first translated forcing for its finite coefficient formula. -/
theorem convolution_forcingOneKernel (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : Lattice → ℂ} (hK : Summable K) :
    convolutionOperator D p (forcingOneKernel K) =
      (convolutionOperator D p K).comp (phaseForcingOne D p) := by
  unfold forcingOneKernel phaseForcingOne
  rw [convolutionOperator_sub D p
    (((summable_translatedCoefficient hK (-step 1)).sub
      (summable_translatedCoefficient hK (-step 0))).add
      (summable_translatedCoefficient hK (-(step 0 + step 1)))) hK]
  rw [convolutionOperator_add D p
    ((summable_translatedCoefficient hK (-step 1)).sub
      (summable_translatedCoefficient hK (-step 0)))
    (summable_translatedCoefficient hK (-(step 0 + step 1)))]
  rw [convolutionOperator_sub D p
    (summable_translatedCoefficient hK (-step 1))
    (summable_translatedCoefficient hK (-step 0))]
  rw [← translate_comp_convolutionOperator D p (-step 1) hK,
    ← translate_comp_convolutionOperator D p (-step 0) hK,
    ← translate_comp_convolutionOperator D p (-(step 0 + step 1)) hK]
  simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_id]
  rw [convolutionOperator_comp_translate_comm D p (-step 1) hK,
    convolutionOperator_comp_translate_comm D p (-step 0) hK,
    convolutionOperator_comp_translate_comm D p (-(step 0 + step 1)) hK]

/-- The same coefficient formula for the second forcing. -/
theorem convolution_forcingTwoKernel (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : Lattice → ℂ} (hK : Summable K) :
    convolutionOperator D p (forcingTwoKernel K) =
      (convolutionOperator D p K).comp (phaseForcingTwo D p) := by
  unfold forcingTwoKernel phaseForcingTwo
  rw [convolutionOperator_add D p
    (((summable_translatedCoefficient hK (-step 1)).sub
      (summable_translatedCoefficient hK (-step 0))).sub
      (summable_translatedCoefficient hK (-(step 0 + step 1)))) hK]
  rw [convolutionOperator_sub D p
    ((summable_translatedCoefficient hK (-step 1)).sub
      (summable_translatedCoefficient hK (-step 0)))
    (summable_translatedCoefficient hK (-(step 0 + step 1)))]
  rw [convolutionOperator_sub D p
    (summable_translatedCoefficient hK (-step 1))
    (summable_translatedCoefficient hK (-step 0))]
  rw [← translate_comp_convolutionOperator D p (-step 1) hK,
    ← translate_comp_convolutionOperator D p (-step 0) hK,
    ← translate_comp_convolutionOperator D p (-(step 0 + step 1)) hK]
  simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_id]
  rw [convolutionOperator_comp_translate_comm D p (-step 1) hK,
    convolutionOperator_comp_translate_comm D p (-step 0) hK,
    convolutionOperator_comp_translate_comm D p (-(step 0 + step 1)) hK]

/-- Reflection turns a translated even Green coefficient into the oppositely
signed translation. This is the exact coercion/sign bridge for the adjoints. -/
lemma reflect_translatedComplexWalkKernel (μ : ℝ) (a z : Lattice) :
    reflectCoefficient (translatedCoefficient a (complexWalkKernel μ)) z =
      translatedCoefficient (-a) (complexWalkKernel μ) z := by
  unfold reflectCoefficient translatedCoefficient
  rw [show -z - a = -(z + a) by abel, complexWalkKernel_neg]
  congr 2
  abel

/-- The reflected unscaled `A₁/(μ+Λ)` kernel is exactly the Green coefficient
of the literal first adjoint forcing. -/
theorem forcingOneKernel_complexWalk_eq_reflectA1 {μ : ℝ} (hμ : 0 < μ) :
    forcingOneKernel (complexWalkKernel μ) =
      reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA1OverDen μ)) := by
  funext z
  rw [show reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA1OverDen μ)) z =
      -(translatedCoefficient (1, 1)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.north) (-z) +
        translatedCoefficient (0, 1)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.north) (-z)) by
    exact congrArg (fun K => reflectCoefficient K z)
      (funext (smoothPeriodicKernel2Lattice_periodicA1OverDen_eq_firstDifferences hμ))]
  unfold forcingOneKernel translatedCoefficient
    complexMassiveWalkKernelFirstDifference complexWalkKernel difference directionVector
  simp [step, Prod.sub_def]
  have h01 : massiveWalkKernel μ (-z.1, -z.2 - 1) =
      massiveWalkKernel μ (z.1, z.2 + 1) := by
    rw [show (-z.1, -z.2 - 1) = -(z + (0, 1)) by ext <;> simp <;> abel]
    exact (massiveWalkKernel_neg μ (z + (0, 1))).trans (congrArg (massiveWalkKernel μ)
      (show z + (0, 1) = (z.1, z.2 + 1) by ext <;> simp))
  have h00 : massiveWalkKernel μ (-z.1, -z.2) = massiveWalkKernel μ z := by
    rw [show (-z.1, -z.2) = -z by ext <;> simp]
    exact massiveWalkKernel_neg μ z
  have h11 : massiveWalkKernel μ (-z.1 - 1, -z.2 - 1) =
      massiveWalkKernel μ (z.1 + 1, z.2 + 1) := by
    rw [show (-z.1 - 1, -z.2 - 1) = -(z + (1, 1)) by ext <;> simp <;> abel]
    exact massiveWalkKernel_neg μ (z + (1, 1))
  have h10 : massiveWalkKernel μ (-z.1 - 1, -z.2) =
      massiveWalkKernel μ (z.1 + 1, z.2) := by
    rw [show (-z.1 - 1, -z.2) = -(z + (1, 0)) by ext <;> simp <;> abel]
    exact (massiveWalkKernel_neg μ (z + (1, 0))).trans (congrArg (massiveWalkKernel μ)
      (show z + (1, 0) = (z.1 + 1, z.2) by ext <;> simp))
  rw [h01, h00, h11, h10]
  push_cast
  ring

/-- The reflected unscaled `A₂/(μ+Λ)` kernel is exactly the Green coefficient
of the literal second adjoint forcing. -/
theorem forcingTwoKernel_complexWalk_eq_reflectA2 {μ : ℝ} (hμ : 0 < μ) :
    forcingTwoKernel (complexWalkKernel μ) =
      reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA2OverDen μ)) := by
  funext z
  rw [show reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA2OverDen μ)) z =
      translatedCoefficient (1, 1)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.east) (-z) +
        translatedCoefficient (1, 0)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.east) (-z) by
    exact congrArg (fun K => reflectCoefficient K z)
      (funext (smoothPeriodicKernel2Lattice_periodicA2OverDen_eq_firstDifferences hμ))]
  unfold forcingTwoKernel translatedCoefficient
    complexMassiveWalkKernelFirstDifference complexWalkKernel difference directionVector
  simp [step, Prod.sub_def]
  have h01 : massiveWalkKernel μ (-z.1, -z.2 - 1) =
      massiveWalkKernel μ (z.1, z.2 + 1) := by
    rw [show (-z.1, -z.2 - 1) = -(z + (0, 1)) by ext <;> simp <;> abel]
    exact (massiveWalkKernel_neg μ (z + (0, 1))).trans (congrArg (massiveWalkKernel μ)
      (show z + (0, 1) = (z.1, z.2 + 1) by ext <;> simp))
  have h00 : massiveWalkKernel μ (-z.1, -z.2) = massiveWalkKernel μ z := by
    rw [show (-z.1, -z.2) = -z by ext <;> simp]
    exact massiveWalkKernel_neg μ z
  have h11 : massiveWalkKernel μ (-z.1 - 1, -z.2 - 1) =
      massiveWalkKernel μ (z.1 + 1, z.2 + 1) := by
    rw [show (-z.1 - 1, -z.2 - 1) = -(z + (1, 1)) by ext <;> simp <;> abel]
    exact massiveWalkKernel_neg μ (z + (1, 1))
  have h10 : massiveWalkKernel μ (-z.1 - 1, -z.2) =
      massiveWalkKernel μ (z.1 + 1, z.2) := by
    rw [show (-z.1 - 1, -z.2) = -(z + (1, 0)) by ext <;> simp <;> abel]
    exact (massiveWalkKernel_neg μ (z + (1, 0))).trans (congrArg (massiveWalkKernel μ)
      (show z + (1, 0) = (z.1 + 1, z.2) by ext <;> simp))
  rw [h01, h00, h11, h10]
  push_cast
  ring

/-- The genuine massive corrector for the first actual phase-field forcing. -/
noncomputable def streamCorrectorOne (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : ℝ) : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  (walkResolvent D p μ).comp (phaseForcingOne D p)

/-- The genuine massive corrector for the second actual phase-field forcing. -/
noncomputable def streamCorrectorTwo (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : ℝ) : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  (walkResolvent D p μ).comp (phaseForcingTwo D p)

/-- Exact unscaled Fourier-kernel representation of the first actual corrector. -/
theorem streamCorrectorOne_eq_reflectA1_convolution (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    streamCorrectorOne D p μ = convolutionOperator D p
      (reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA1OverDen μ))) := by
  rw [← forcingOneKernel_complexWalk_eq_reflectA1 hμ]
  exact (convolution_forcingOneKernel D p (summable_complexWalkKernel hμ)).symm

/-- Exact unscaled Fourier-kernel representation of the second actual corrector. -/
theorem streamCorrectorTwo_eq_reflectA2_convolution (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    streamCorrectorTwo D p μ = convolutionOperator D p
      (reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA2OverDen μ))) := by
  rw [← forcingTwoKernel_complexWalk_eq_reflectA2 hμ]
  exact (convolution_forcingTwoKernel D p (summable_complexWalkKernel hμ)).symm

/-- The first corrector solves the actual massive symmetric resolvent equation. -/
theorem phaseMassiveOperator_streamCorrectorOne (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    phaseMassiveOperator D p μ (streamCorrectorOne D p μ ψ) = phaseForcingOne D p ψ := by
  exact phaseMassiveOperator_walkResolvent_apply D p hμ (phaseForcingOne D p ψ)

/-- The second corrector solves the actual massive symmetric resolvent equation. -/
theorem phaseMassiveOperator_streamCorrectorTwo (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    phaseMassiveOperator D p μ (streamCorrectorTwo D p μ ψ) = phaseForcingTwo D p ψ := by
  exact phaseMassiveOperator_walkResolvent_apply D p hμ (phaseForcingTwo D p ψ)

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent


namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

noncomputable section

/-- The reflected literal second-family kernel for the first corrector. -/
noncomputable def actualSecondKernelOne (μ : ℝ) : Lattice → ℂ :=
  reflectCoefficient (smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ))

/-- The reflected literal second-family kernel for the second corrector. -/
noncomputable def actualSecondKernelTwo (μ : ℝ) : Lattice → ℂ :=
  reflectCoefficient (smoothPeriodicKernel2Lattice (periodicSecondSymbol2 μ))

lemma actualSecondKernelOne_eq_sqrt_mul (μ : ℝ) :
    actualSecondKernelOne μ = fun z => (Real.sqrt μ : ℂ) *
      reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA1OverDen μ)) z := by
  funext z
  unfold actualSecondKernelOne reflectCoefficient smoothPeriodicKernel2Lattice
  rw [periodicKernel2_periodicSecondSymbol1_eq_sqrt_mul]

lemma actualSecondKernelTwo_eq_sqrt_mul (μ : ℝ) :
    actualSecondKernelTwo μ = fun z => (Real.sqrt μ : ℂ) *
      reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA2OverDen μ)) z := by
  funext z
  unfold actualSecondKernelTwo reflectCoefficient smoothPeriodicKernel2Lattice
  rw [periodicKernel2_periodicSecondSymbol2_eq_sqrt_mul]

lemma summable_reflectA1 {μ : ℝ} (hμ : 0 < μ) :
    Summable (reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA1OverDen μ))) := by
  rw [← forcingOneKernel_complexWalk_eq_reflectA1 hμ]
  exact summable_forcingOneKernel (summable_complexWalkKernel hμ)

lemma summable_reflectA2 {μ : ℝ} (hμ : 0 < μ) :
    Summable (reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA2OverDen μ))) := by
  rw [← forcingTwoKernel_complexWalk_eq_reflectA2 hμ]
  exact summable_forcingTwoKernel (summable_complexWalkKernel hμ)

lemma summable_actualSecondKernelOne {μ : ℝ} (hμ : 0 < μ) :
    Summable (actualSecondKernelOne μ) := by
  rw [actualSecondKernelOne_eq_sqrt_mul]
  exact (summable_reflectA1 hμ).mul_left _

lemma summable_actualSecondKernelTwo {μ : ℝ} (hμ : 0 < μ) :
    Summable (actualSecondKernelTwo μ) := by
  rw [actualSecondKernelTwo_eq_sqrt_mul]
  exact (summable_reflectA2 hμ).mul_left _

/-- Exact `sqrt(mu)` normalization for the first genuine stream corrector. -/
theorem sqrt_smul_streamCorrectorOne (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    (Real.sqrt μ : ℂ) • streamCorrectorOne D p μ =
      convolutionOperator D p (actualSecondKernelOne μ) := by
  rw [actualSecondKernelOne_eq_sqrt_mul,
    convolutionOperator_const_mul D p (Real.sqrt μ : ℂ) (summable_reflectA1 hμ),
    streamCorrectorOne_eq_reflectA1_convolution D p hμ]

/-- Exact `sqrt(mu)` normalization for the second genuine stream corrector. -/
theorem sqrt_smul_streamCorrectorTwo (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    (Real.sqrt μ : ℂ) • streamCorrectorTwo D p μ =
      convolutionOperator D p (actualSecondKernelTwo μ) := by
  rw [actualSecondKernelTwo_eq_sqrt_mul,
    convolutionOperator_const_mul D p (Real.sqrt μ : ℂ) (summable_reflectA2 hμ),
    streamCorrectorTwo_eq_reflectA2_convolution D p hμ]

/-- Application form of the first second-family identity, with the explicit
convergent series inherited from `convolutionOperator_apply`. -/
theorem sqrt_smul_streamCorrectorOne_apply (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    (Real.sqrt μ : ℂ) • streamCorrectorOne D p μ ψ =
      convolutionOperator D p (actualSecondKernelOne μ) ψ := by
  exact congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L ψ)
    (sqrt_smul_streamCorrectorOne D p hμ)

/-- The second application identity. -/
theorem sqrt_smul_streamCorrectorTwo_apply (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    (Real.sqrt μ : ℂ) • streamCorrectorTwo D p μ ψ =
      convolutionOperator D p (actualSecondKernelTwo μ) ψ := by
  exact congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L ψ)
    (sqrt_smul_streamCorrectorTwo D p hμ)

/-- Uniform second-family estimate for `sqrt(mu)` times the first corrector. -/
theorem norm_sqrt_smul_streamCorrectorOne_le (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    ‖(Real.sqrt μ : ℂ) • streamCorrectorOne D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * ‖ψ‖ := by
  rw [sqrt_smul_streamCorrectorOne_apply D p hμ]
  calc
    ‖convolutionOperator D p (actualSecondKernelOne μ) ψ‖ ≤
        (∑' z, ‖actualSecondKernelOne μ z‖) * ‖ψ‖ :=
      norm_convolutionOperator_apply_le D p (summable_actualSecondKernelOne hμ) ψ
    _ = (∑' n, ‖DiscreteMikhlin.periodicKernel2 (periodicSecondSymbol1 μ) n‖) * ‖ψ‖ := by
      rw [actualSecondKernelOne, tsum_norm_reflectCoefficient,
        tsum_norm_smoothPeriodicKernel2Lattice]
    _ ≤ (8 * Real.sqrt Real.pi) * ‖ψ‖ :=
      mul_le_mul_of_nonneg_right
        (tsum_norm_periodicKernel2_periodicSecondSymbol1_le hμ) (norm_nonneg ψ)

/-- Uniform second-family estimate for `sqrt(mu)` times the second corrector. -/
theorem norm_sqrt_smul_streamCorrectorTwo_le (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    ‖(Real.sqrt μ : ℂ) • streamCorrectorTwo D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * ‖ψ‖ := by
  rw [sqrt_smul_streamCorrectorTwo_apply D p hμ]
  calc
    ‖convolutionOperator D p (actualSecondKernelTwo μ) ψ‖ ≤
        (∑' z, ‖actualSecondKernelTwo μ z‖) * ‖ψ‖ :=
      norm_convolutionOperator_apply_le D p (summable_actualSecondKernelTwo hμ) ψ
    _ = (∑' n, ‖DiscreteMikhlin.periodicKernel2 (periodicSecondSymbol2 μ) n‖) * ‖ψ‖ := by
      rw [actualSecondKernelTwo, tsum_norm_reflectCoefficient,
        tsum_norm_smoothPeriodicKernel2Lattice]
    _ ≤ (8 * Real.sqrt Real.pi) * ‖ψ‖ :=
      mul_le_mul_of_nonneg_right
        (tsum_norm_periodicKernel2_periodicSecondSymbol2_le hμ) (norm_nonneg ψ)

/-- `eq:mul2` for the genuine first phase-field corrector, with the explicit
constant proved by the second-family heat-kernel package. -/
theorem norm_streamCorrectorOne_le (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    ‖streamCorrectorOne D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by
  have hs : Real.sqrt μ * ‖streamCorrectorOne D p μ ψ‖ =
      ‖(Real.sqrt μ : ℂ) • streamCorrectorOne D p μ ψ‖ := by
    rw [norm_smul (Real.sqrt μ : ℂ), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg μ)]
  have hpos : Real.sqrt μ ≠ 0 := Real.sqrt_ne_zero'.2 hμ
  calc
    ‖streamCorrectorOne D p μ ψ‖ = (Real.sqrt μ)⁻¹ *
        (Real.sqrt μ * ‖streamCorrectorOne D p μ ψ‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
    _ = (Real.sqrt μ)⁻¹ * ‖(Real.sqrt μ : ℂ) • streamCorrectorOne D p μ ψ‖ := by rw [hs]
    _ ≤ (Real.sqrt μ)⁻¹ * ((8 * Real.sqrt Real.pi) * ‖ψ‖) :=
      mul_le_mul_of_nonneg_left (norm_sqrt_smul_streamCorrectorOne_le D p hμ ψ)
        (inv_nonneg.2 (Real.sqrt_nonneg μ))
    _ = (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by ring

/-- `eq:mul2` for the genuine second phase-field corrector. -/
theorem norm_streamCorrectorTwo_le (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    ‖streamCorrectorTwo D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by
  have hs : Real.sqrt μ * ‖streamCorrectorTwo D p μ ψ‖ =
      ‖(Real.sqrt μ : ℂ) • streamCorrectorTwo D p μ ψ‖ := by
    rw [norm_smul (Real.sqrt μ : ℂ), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg μ)]
  have hpos : Real.sqrt μ ≠ 0 := Real.sqrt_ne_zero'.2 hμ
  calc
    ‖streamCorrectorTwo D p μ ψ‖ = (Real.sqrt μ)⁻¹ *
        (Real.sqrt μ * ‖streamCorrectorTwo D p μ ψ‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
    _ = (Real.sqrt μ)⁻¹ * ‖(Real.sqrt μ : ℂ) • streamCorrectorTwo D p μ ψ‖ := by rw [hs]
    _ ≤ (Real.sqrt μ)⁻¹ * ((8 * Real.sqrt Real.pi) * ‖ψ‖) :=
      mul_le_mul_of_nonneg_left (norm_sqrt_smul_streamCorrectorTwo_le D p hμ ψ)
        (inv_nonneg.2 (Real.sqrt_nonneg μ))
    _ = (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by ring

/-- Paper-range `1 < p < infinity` form of `eq:mul2`, first coordinate. -/
theorem norm_streamCorrectorOne_le_of_one_lt_lt_top (D : StationaryModel) (p : ℝ≥0∞)
    (hp : 1 < p) (_hpTop : p < ∞) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ‖streamCorrectorOne D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  exact norm_streamCorrectorOne_le D p hμ ψ

/-- Paper-range `1 < p < infinity` form of `eq:mul2`, second coordinate. -/
theorem norm_streamCorrectorTwo_le_of_one_lt_lt_top (D : StationaryModel) (p : ℝ≥0∞)
    (hp : 1 < p) (_hpTop : p < ∞) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ‖streamCorrectorTwo D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  exact norm_streamCorrectorTwo_le D p hμ ψ

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent


namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

noncomputable section

lemma phaseTranslate_apply_neg (D : StationaryModel) (z : Lattice) (v : phaseH D) :
    phaseTranslate D z (phaseTranslate D (-z) v) = v := by
  change translateLp D 2 z (translateLp D 2 (-z) v) = v
  rw [← translateLp_add D 2 (-z) z v, neg_add_cancel, translateLp_zero]

lemma phaseTranslate_surjective (D : StationaryModel) (z : Lattice) :
    Function.Surjective (phaseTranslate D z) := by
  intro v
  exact ⟨phaseTranslate D (-z) v, phaseTranslate_apply_neg D z v⟩

/-- Augmented translation as a unitary on the genuine phase L2 space. -/
noncomputable def phaseTranslateUnitary (D : StationaryModel) (z : Lattice) :
    phaseH D ≃ₗᵢ[ℂ] phaseH D :=
  LinearIsometryEquiv.ofSurjective (translateLp D 2 z) (phaseTranslate_surjective D z)

@[simp] lemma adjoint_phaseTranslate (D : StationaryModel) (z : Lattice) :
    (phaseTranslate D z)† = phaseTranslate D (-z) := by
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg (fun T : phaseH D →L[ℂ] phaseH D => T v)
    (phaseTranslateUnitary D z).adjoint_eq_symm
  have hsymm : (phaseTranslateUnitary D z).symm v = phaseTranslate D (-z) v := by
    apply (phaseTranslateUnitary D z).injective
    rw [(phaseTranslateUnitary D z).apply_symm_apply]
    symm
    exact phaseTranslate_apply_neg D z v
  change ((phaseTranslate D z)†) v = phaseTranslate D (-z) v
  rw [← hsymm]
  exact h

lemma phaseTranslate_comp (D : StationaryModel) (z w : Lattice) :
    (phaseTranslate D z).comp (phaseTranslate D w) = phaseTranslate D (z + w) := by
  apply ContinuousLinearMap.ext
  intro v
  change translateLp D 2 z (translateLp D 2 w v) = translateLp D 2 (z + w) v
  rw [← translateLp_add D 2 w z v, add_comm]

@[simp] lemma phaseTranslate_zero_operator (D : StationaryModel) :
    phaseTranslate D 0 = ContinuousLinearMap.id ℂ (phaseH D) := by
  apply ContinuousLinearMap.ext
  intro v
  exact translateLp_zero D 2 v

/-- One augmented nearest-cell difference. -/
noncomputable def phaseDifference (D : StationaryModel) (z : Lattice) :
    phaseH D →L[ℂ] phaseH D := phaseTranslate D z - ContinuousLinearMap.id ℂ _

lemma adjoint_phaseDifference (D : StationaryModel) (z : Lattice) :
    (phaseDifference D z)† = phaseDifference D (-z) := by
  simp [phaseDifference, adjoint_phaseTranslate, ContinuousLinearMap.adjoint_id]

/-- The Gram operator used for the literal four-component phase face gradient. -/
noncomputable def phaseGram {D : StationaryModel} (L : phaseH D →L[ℂ] phaseH D) :
    phaseH D →L[ℂ] phaseH D := L†.comp L

lemma phaseGram_difference (D : StationaryModel) (z : Lattice) :
    phaseGram (phaseDifference D z) =
      (2 : ℂ) • ContinuousLinearMap.id ℂ (phaseH D) -
        phaseTranslate D z - phaseTranslate D (-z) := by
  unfold phaseGram
  rw [adjoint_phaseDifference]
  simp only [phaseDifference, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, phaseTranslate_comp]
  simp only [neg_add_cancel, phaseTranslate_zero_operator]
  module

lemma phaseGram_neg {D : StationaryModel} (L : phaseH D →L[ℂ] phaseH D) :
    phaseGram (-L) = phaseGram L := by
  unfold phaseGram
  simp

lemma phaseGram_real_smul {D : StationaryModel} (c : ℝ) (L : phaseH D →L[ℂ] phaseH D) :
    phaseGram ((c : ℂ) • L) = (((c * c : ℝ) : ℂ) • phaseGram L) := by
  unfold phaseGram
  rw [map_smulₛₗ]
  simp only [Complex.conj_ofReal, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, smul_smul]
  rw [Complex.ofReal_mul]

lemma phaseGram_translate_difference (D : StationaryModel) (a z : Lattice) :
    phaseGram ((phaseTranslate D a).comp (phaseDifference D z)) =
      phaseGram (phaseDifference D z) := by
  unfold phaseGram
  rw [ContinuousLinearMap.adjoint_comp, adjoint_phaseTranslate, adjoint_phaseDifference]
  change ((phaseDifference D (-z)).comp
    ((phaseTranslate D (-a)).comp (phaseTranslate D a))).comp (phaseDifference D z) = _
  rw [phaseTranslate_comp, neg_add_cancel, phaseTranslate_zero_operator,
    ContinuousLinearMap.comp_id]

/-- The literal four-component face gradient on augmented L2. -/
noncomputable def phaseComponent (D : StationaryModel) : Fin 4 → phaseH D →L[ℂ] phaseH D :=
  ![((SquareIce.Stream.faceScale : ℂ) • phaseDifference D (step 0)),
    ((SquareIce.Stream.faceScale : ℂ) •
      (phaseTranslate D (step 0)).comp (phaseDifference D (step 1))),
    (-(SquareIce.Stream.faceScale : ℂ) •
      (phaseTranslate D (step 1)).comp (phaseDifference D (step 0))),
    (-(SquareIce.Stream.faceScale : ℂ) • phaseDifference D (step 1))]

/-- The actual face-gradient map taking values in the four-component L2 fibre. -/
noncomputable def phaseFaceMap (D : StationaryModel) :
    phaseH D →L[ℂ] PiLp 2 (fun _ : Fin 4 => phaseH D) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => phaseH D)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (phaseComponent D))

@[simp] lemma phaseFaceMap_apply (D : StationaryModel) (v : phaseH D) (k : Fin 4) :
    phaseFaceMap D v k = phaseComponent D k v := rfl

lemma adjoint_phaseFaceMap (D : StationaryModel)
    (w : PiLp 2 (fun _ : Fin 4 => phaseH D)) :
    ((phaseFaceMap D)†) w = ∑ k, (((phaseComponent D k)†) (w k)) := by
  apply ext_inner_left ℂ
  intro v
  rw [(phaseFaceMap D).adjoint_inner_right, PiLp.inner_apply]
  simp only [phaseFaceMap_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [(phaseComponent D k).adjoint_inner_right]

lemma phaseFaceMap_adjoint_comp (D : StationaryModel) :
    (phaseFaceMap D)†.comp (phaseFaceMap D) =
      ∑ k, phaseGram (phaseComponent D k) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, sum_apply]
  rw [adjoint_phaseFaceMap]
  rfl

/-- Exact `D*D` normalization of the phase massive operator. -/
theorem phaseFaceMap_adjoint_comp_eq_phaseDirichlet (D : StationaryModel) :
    (phaseFaceMap D)†.comp (phaseFaceMap D) = phaseDirichlet D 2 := by
  rw [phaseFaceMap_adjoint_comp, Fin.sum_univ_four]
  change phaseGram ((SquareIce.Stream.faceScale : ℂ) • phaseDifference D (step 0)) +
    phaseGram ((SquareIce.Stream.faceScale : ℂ) •
      (phaseTranslate D (step 0)).comp (phaseDifference D (step 1))) +
    phaseGram ((-(SquareIce.Stream.faceScale : ℂ)) •
      (phaseTranslate D (step 1)).comp (phaseDifference D (step 0))) +
    phaseGram ((-(SquareIce.Stream.faceScale : ℂ)) • phaseDifference D (step 1)) = _
  simp only [neg_smul]
  simp_rw [phaseGram_neg, phaseGram_real_smul, phaseGram_translate_difference]
  rw [show ((SquareIce.Stream.faceScale * SquareIce.Stream.faceScale : ℝ) : ℂ) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) from congrArg (fun r : ℝ => (r : ℂ))
        SquareIce.Stream.faceScale_sq]
  simp only [phaseGram_difference]
  unfold phaseDirichlet phaseTranslate
  module

/-- The diagonal difference `D_+`. -/
noncomputable def diagonalPlus (D : StationaryModel) : phaseH D →L[ℂ] phaseH D :=
  phaseTranslate D (step 0 + step 1) - ContinuousLinearMap.id ℂ _

/-- The diagonal difference `D_-`. -/
noncomputable def diagonalMinus (D : StationaryModel) : phaseH D →L[ℂ] phaseH D :=
  phaseTranslate D (step 1) - phaseTranslate D (step 0)

/-- The first explicit forcing is literally `D_-^* + D_+^*`. -/
theorem phaseForcingOne_eq_adjoints (D : StationaryModel) :
    phaseForcingOne D 2 = (diagonalMinus D)† + (diagonalPlus D)† := by
  simp [diagonalMinus, diagonalPlus, adjoint_phaseTranslate,
    ContinuousLinearMap.adjoint_id, phaseForcingOne]
  simp only [phaseTranslate]
  abel

/-- The second explicit forcing is literally `D_-^* - D_+^*`. -/
theorem phaseForcingTwo_eq_adjoints (D : StationaryModel) :
    phaseForcingTwo D 2 = (diagonalMinus D)† - (diagonalPlus D)† := by
  simp [diagonalMinus, diagonalPlus, adjoint_phaseTranslate,
    ContinuousLinearMap.adjoint_id, phaseForcingTwo]
  simp only [phaseTranslate]
  abel

/-- The paper's scalar massive operator `mu*I + D^*D` on phase L2. -/
noncomputable def phaseFaceMassiveOperator (D : StationaryModel) (μ : ℝ) :
    phaseH D →L[ℂ] phaseH D :=
  (μ : ℂ) • ContinuousLinearMap.id ℂ _ + (phaseFaceMap D)†.comp (phaseFaceMap D)

lemma phaseFaceMassiveOperator_eq (D : StationaryModel) (μ : ℝ) :
    phaseFaceMassiveOperator D μ = phaseMassiveOperator D 2 μ := by
  rw [phaseFaceMassiveOperator, phaseMassiveOperator,
    phaseFaceMap_adjoint_comp_eq_phaseDirichlet]

/-- First corrector equation, written with the literal `D^*D` operator. -/
theorem phaseFaceMassiveOperator_streamCorrectorOne (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    phaseFaceMassiveOperator D μ (streamCorrectorOne D 2 μ ψ) = phaseForcingOne D 2 ψ := by
  rw [phaseFaceMassiveOperator_eq]
  exact phaseMassiveOperator_streamCorrectorOne D 2 hμ ψ

/-- Second corrector equation, written with the literal `D^*D` operator. -/
theorem phaseFaceMassiveOperator_streamCorrectorTwo (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    phaseFaceMassiveOperator D μ (streamCorrectorTwo D 2 μ ψ) = phaseForcingTwo D 2 ψ := by
  rw [phaseFaceMassiveOperator_eq]
  exact phaseMassiveOperator_streamCorrectorTwo D 2 hμ ψ

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent


namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

noncomputable section

/-- Explicit absolutely summable convolution series for the scaled first corrector. -/
theorem sqrt_smul_streamCorrectorOne_apply_eq_tsum (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    (Real.sqrt μ : ℂ) • streamCorrectorOne D p μ ψ =
      ∑' z, actualSecondKernelOne μ z • translateLp D p z ψ := by
  rw [sqrt_smul_streamCorrectorOne_apply D p hμ,
    convolutionOperator_apply D p (summable_actualSecondKernelOne hμ)]

/-- Explicit absolutely summable convolution series for the scaled second corrector. -/
theorem sqrt_smul_streamCorrectorTwo_apply_eq_tsum (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    (Real.sqrt μ : ℂ) • streamCorrectorTwo D p μ ψ =
      ∑' z, actualSecondKernelTwo μ z • translateLp D p z ψ := by
  rw [sqrt_smul_streamCorrectorTwo_apply D p hμ,
    convolutionOperator_apply D p (summable_actualSecondKernelTwo hμ)]

/-- `eq:mul2` for a genuine bounded cylinder observable on the augmented law.
This is the precise local-observable specialization available regardless of how
a finite component-radius band is constructed. -/
theorem norm_streamCorrectorOne_boundedCylinder (D : StationaryModel) (p : ℝ≥0∞)
    (hp : 1 < p) (_hpTop : p < ∞) {μ : ℝ} (hμ : 0 < μ)
    (F : SquareIce.InfiniteVolume.PhaseAugmented.BoundedCylinder) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ‖streamCorrectorOne D p μ (F.toLp D p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖F.toLp D p‖ := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  exact norm_streamCorrectorOne_le D p hμ (F.toLp D p)

/-- The corresponding bounded-cylinder statement for the second corrector. -/
theorem norm_streamCorrectorTwo_boundedCylinder (D : StationaryModel) (p : ℝ≥0∞)
    (hp : 1 < p) (_hpTop : p < ∞) {μ : ℝ} (hμ : 0 < μ)
    (F : SquareIce.InfiniteVolume.PhaseAugmented.BoundedCylinder) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ‖streamCorrectorTwo D p μ (F.toLp D p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖F.toLp D p‖ := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  exact norm_streamCorrectorTwo_le D p hμ (F.toLp D p)

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
