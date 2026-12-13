import SquareIce.Analysis.Multipliers.MassiveMatrixCoefficients
import SquareIce.Analysis.Heat.MassiveResolventGenerating
import SquareIce.Analysis.Heat.MassiveWalkHeatEquation
import SquareIce.InfiniteVolume.PhaseFaceGradient

/-! # The massive stream response on the phase-augmented law -/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat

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
    smul_apply, convolutionOperator_apply D p hK v]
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
  simp only [add_smul]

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
  simp only [sub_smul]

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
  change _ = (if z = (0, 0) then (1 : ℂ) else 0)
  rw [← hc]
  simp [walkLaplacian, step, Prod.sub_def]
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

/-- The genuine massive corrector for the first actual phase-field forcing. -/
noncomputable def streamCorrectorOne (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : ℝ) : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  (walkResolvent D p μ).comp (phaseForcingOne D p)

/-- The genuine massive corrector for the second actual phase-field forcing. -/
noncomputable def streamCorrectorTwo (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : ℝ) : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  (walkResolvent D p μ).comp (phaseForcingTwo D p)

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
