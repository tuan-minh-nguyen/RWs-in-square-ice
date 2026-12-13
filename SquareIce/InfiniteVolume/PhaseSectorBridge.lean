import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import SquareIce.InfiniteVolume.PhaseStreamDictionary
import SquareIce.InfiniteVolume.PhaseAugmented
import SquareIce.InfiniteVolume.Auxiliary

/-!
# Phase sectors, the arrow-only full stream, and sharp support cutoffs

This module uses the canonical checkerboard action from `PhaseAugmented`, not
the phase-fixing action from `Auxiliary`.  The bounded coefficients of the
full stream are lifted from `PhaseStreamDictionary`; the unanchored height is
not used as an `L²` observable.

There are three independent, unconditional results.

* The literal expanded full-height stream has an arrow-only invariant lift.
  On that lift, canonical phase-augmented translation intertwines exactly with
  base translation.  This is the operator-invariance assertion used in the
  proof of `prop:exact.massive.resolvent.bridge` in `main.tex`.
* The phase-even and phase-odd lifts of base `L²` are isometric and
  orthogonal.  Translation acts on the odd lift by the character
  `(-1)^(z.1+z.2)` (`ZMod 2` addition in the implementation).  Every absolutely
  summable convolution respects both sector formulas.
* A finite-support convolution is the literal finite sum.  Its operator-norm
  error is bounded by the complementary `ℓ¹` tail, so the sharp support
  cutoffs converge along `Finset.atTop`.  This is a result for `lem:mult`-type
  convolution series.  It is NOT the component-radius cutoff convergence in
  `eq:full.stream.operator.strong.limit`.

Source correspondence: `main.tex`, lines 1354--1366 (augmented law/action),
1515--1579 (bounded local full stream and its arrow-only invariant subspace),
1689--1716 (convolution representation in `lem:mult`), and 3042--3043
(orthogonal invariant phase subspaces).  No result from an external Lean
project is copied here.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section

variable (D : StationaryModel)

/-- The Hilbert space on the exact arrow/checkerboard-phase product law. -/
noncomputable abbrev phaseH : Type _ := Lp ℂ 2 (law D)

/-- The phase-even inclusion, valid in every `Lᵖ`. -/
noncomputable def evenLift (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p D.π →ₗᵢ[ℂ] Lp ℂ p (law D) :=
  Auxiliary.arrowOnly D phaseLaw p

/-- Continuous-map form of the phase-even inclusion. -/
noncomputable def evenLiftL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p D.π →L[ℂ] Lp ℂ p (law D) :=
  (evenLift D p).toContinuousLinearMap

lemma coeFn_evenLift (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) :
    evenLift D p v =ᵐ[law D] fun x => v x.1 :=
  Auxiliary.coeFn_arrowOnly D phaseLaw p v

@[simp] lemma norm_evenLift (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) :
    ‖evenLift D p v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving v (Auxiliary.measurePreserving_fst D phaseLaw)

/-- Canonical phase translation as a continuous linear map on `L²`. -/
noncomputable def phaseTranslate (z : Lattice) : phaseH D →L[ℂ] phaseH D :=
  (translateLp D 2 z).toContinuousLinearMap

lemma coeFn_phaseTranslate (z : Lattice) (v : phaseH D) :
    phaseTranslate D z v =ᵐ[law D] fun x => v (augTranslate z x) :=
  coeFn_translateLp D 2 z v

/-- The checkerboard action intertwines exactly with base translation on the
arrow-only (phase-even) lift. -/
theorem phaseTranslate_evenLift (z : Lattice) (v : D.H) :
    phaseTranslate D z (evenLift D 2 v) = evenLift D 2 (D.translateL z v) := by
  apply Lp.ext
  filter_upwards [coeFn_phaseTranslate D z (evenLift D 2 v),
    ae_comp (measurePreserving_augTranslate D z) (coeFn_evenLift D 2 v),
    coeFn_evenLift D 2 (D.translateL z v),
    Auxiliary.ae_comp (Auxiliary.measurePreserving_fst D phaseLaw)
      (D.coeFn_translateL z v)] with x hleft hcomp hright hbase
  rw [hleft, hcomp, hright, hbase]
  rfl

/-- Scalar multiplication by an arrow-only bounded coefficient, on augmented
`L²`.  Multiplication itself does not depend on the phase action. -/
noncomputable def phaseMul (a : Lp ℂ ∞ (law D)) : phaseH D →L[ℂ] phaseH D :=
  Auxiliary.auxMulL D phaseLaw a

lemma coeFn_phaseMul (a : Lp ℂ ∞ (law D)) (v : phaseH D) :
    phaseMul D a v =ᵐ[law D] fun x => a x * v x :=
  Auxiliary.coeFn_auxMulL D phaseLaw a v

theorem phaseMul_evenLift (a : Lp ℂ ∞ D.π) (v : D.H) :
    phaseMul D (evenLift D ∞ a) (evenLift D 2 v) =
      evenLift D 2 (D.mulL a v) :=
  Auxiliary.auxMulL_arrowOnly D phaseLaw a v

/-- The literal full-height stream on the phase-augmented Hilbert space.  Its
coefficients are the same nearest-neighbor height differences as in
`StationaryModel.fullStream`, pulled back from the arrows. -/
noncomputable def phaseFullStream : phaseH D →L[ℂ] phaseH D :=
  ((-phaseMul D (evenLift D ∞ (D.heightStepMultiplierY (-step 1)))).comp
      (phaseTranslate D (step 0))) +
    ((phaseMul D (evenLift D ∞ (D.heightStepMultiplierX (-step 0)))).comp
      (phaseTranslate D (step 1))) -
    ((phaseMul D (evenLift D ∞ (D.heightStepMultiplierX (-(step 0 + step 1))))).comp
      (phaseTranslate D (-step 1))) +
    ((phaseMul D (evenLift D ∞ (D.heightStepMultiplierY (-(step 0 + step 1))))).comp
      (phaseTranslate D (-step 0)))

/-- **Arrow-only invariance of the literal full stream.**  No norm or
integrability assertion for the unanchored height is involved. -/
theorem phaseFullStream_evenLift (v : D.H) :
    phaseFullStream D (evenLift D 2 v) = evenLift D 2 (D.fullStream v) := by
  unfold phaseFullStream StationaryModel.fullStream
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, neg_apply,
    phaseTranslate_evenLift, phaseMul_evenLift, map_add, map_sub, map_neg]

/-- The nontrivial checkerboard character, with values `1,-1` in `ℂ`. -/
def phaseSign (σ : Phase) : ℂ := if σ = 0 then 1 else -1

@[simp] lemma phaseSign_zero : phaseSign 0 = 1 := by simp [phaseSign]

@[simp] lemma phaseSign_one : phaseSign 1 = -1 := by
  norm_num [phaseSign]

lemma phase_eq_zero_or_one (σ : Phase) : σ = 0 ∨ σ = 1 := by
  revert σ
  decide

lemma phaseSign_add (σ τ : Phase) :
    phaseSign (σ + τ) = phaseSign σ * phaseSign τ := by
  rcases phase_eq_zero_or_one σ with rfl | hσ
  · simp
  rcases phase_eq_zero_or_one τ with rfl | hτ
  · subst σ
    simp
  · subst σ
    subst τ
    rw [show (1 : Phase) + 1 = 0 by decide]
    norm_num

@[simp] lemma phaseSign_mul_self (σ : Phase) : phaseSign σ * phaseSign σ = 1 := by
  by_cases h : σ = 0
  · simp [h]
  · simp [phaseSign, h]

@[simp] lemma norm_phaseSign (σ : Phase) : ‖phaseSign σ‖ = 1 := by
  by_cases h : σ = 0
  · simp [h]
  · simp [phaseSign, h]

lemma measurable_phaseSign : Measurable phaseSign := Measurable.of_discrete

/-- The phase character as an `L∞` multiplier on the product law. -/
noncomputable def phaseSignMultiplier : Lp ℂ ∞ (law D) :=
  (MemLp.of_bound
    (μ := law D)
    (measurable_phaseSign.comp measurable_snd).aestronglyMeasurable 1
    (ae_of_all _ (fun x => (norm_phaseSign x.2).le))).toLp
    (fun x : Ω => phaseSign x.2)

lemma coeFn_phaseSignMultiplier :
    phaseSignMultiplier D =ᵐ[law D] fun x => phaseSign x.2 :=
  MemLp.coeFn_toLp _

lemma norm_phaseSignMultiplier_le : ‖phaseSignMultiplier D‖ ≤ 1 := by
  rw [phaseSignMultiplier, Lp.norm_toLp]
  have hle : eLpNorm (fun x : Ω => phaseSign x.2) ∞ (law D) ≤ 1 := by
    simpa using
      (eLpNormEssSup_le_of_ae_bound (μ := law D)
        (ae_of_all _ (fun x => (norm_phaseSign x.2).le)))
  have htop : eLpNorm (fun x : Ω => phaseSign x.2) ∞ (law D) ≠ ∞ := by
    exact ne_top_of_le_ne_top (by simp) hle
  simpa using (ENNReal.toReal_le_toReal htop (by simp)).2 hle

/-- Multiplication by the phase character. -/
noncomputable def phaseSignMultiply : phaseH D →L[ℂ] phaseH D :=
  phaseMul D (phaseSignMultiplier D)

lemma coeFn_phaseSignMultiply (v : phaseH D) :
    phaseSignMultiply D v =ᵐ[law D] fun x => phaseSign x.2 * v x := by
  filter_upwards [coeFn_phaseMul D (phaseSignMultiplier D) v,
    coeFn_phaseSignMultiplier D] with x hmul hsign
  change phaseMul D (phaseSignMultiplier D) v x = _
  rw [hmul, hsign]

lemma phaseSignMultiply_involutive (v : phaseH D) :
    phaseSignMultiply D (phaseSignMultiply D v) = v := by
  apply Lp.ext
  filter_upwards [coeFn_phaseSignMultiply D (phaseSignMultiply D v),
    coeFn_phaseSignMultiply D v] with x houter hinner
  rw [houter, hinner, ← mul_assoc, phaseSign_mul_self, one_mul]

lemma norm_phaseSignMultiply_apply_le (v : phaseH D) :
    ‖phaseSignMultiply D v‖ ≤ ‖v‖ := by
  have hnorm : ‖phaseSignMultiply D‖ ≤ 1 := by
    calc
      ‖phaseSignMultiply D‖ ≤ ‖phaseSignMultiplier D‖ := by
        unfold phaseSignMultiply phaseMul Auxiliary.auxMulL
        exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
      _ ≤ 1 := norm_phaseSignMultiplier_le D
  calc
    ‖phaseSignMultiply D v‖ ≤ ‖phaseSignMultiply D‖ * ‖v‖ :=
      (phaseSignMultiply D).le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = ‖v‖ := one_mul _

@[simp] lemma norm_phaseSignMultiply (v : phaseH D) :
    ‖phaseSignMultiply D v‖ = ‖v‖ := by
  apply le_antisymm (norm_phaseSignMultiply_apply_le D v)
  calc
    ‖v‖ = ‖phaseSignMultiply D (phaseSignMultiply D v)‖ := by
      rw [phaseSignMultiply_involutive D]
    _ ≤ ‖phaseSignMultiply D v‖ := norm_phaseSignMultiply_apply_le D _

/-- The phase-odd lift `v(ω) * (-1)^σ`. -/
noncomputable def oddLiftL : D.H →L[ℂ] phaseH D :=
  (phaseSignMultiply D).comp (evenLiftL D 2)

lemma coeFn_oddLift (v : D.H) :
    oddLiftL D v =ᵐ[law D] fun x => phaseSign x.2 * v x.1 := by
  filter_upwards [coeFn_phaseSignMultiply D (evenLift D 2 v),
    coeFn_evenLift D 2 v] with x hmul hv
  change phaseSignMultiply D (evenLift D 2 v) x = _
  rw [hmul, hv]

@[simp] lemma norm_oddLift (v : D.H) : ‖oddLiftL D v‖ = ‖v‖ := by
  change ‖phaseSignMultiply D (evenLift D 2 v)‖ = ‖v‖
  rw [norm_phaseSignMultiply D, norm_evenLift]

/-- The odd lift packaged as a linear isometry, hence an injection. -/
noncomputable def oddLift : D.H →ₗᵢ[ℂ] phaseH D :=
  LinearIsometry.mk (oddLiftL D).toLinearMap (norm_oddLift D)

lemma oddLift_injective : Function.Injective (oddLift D) :=
  (oddLift D).injective

lemma coeFn_oddLift_isometry (v : D.H) :
    oddLift D v =ᵐ[law D] fun x => phaseSign x.2 * v x.1 := by
  change oddLiftL D v =ᵐ[law D] fun x => phaseSign x.2 * v x.1
  exact coeFn_oddLift D v


/-- Translation twists the odd lift by exactly the checkerboard character. -/
theorem phaseTranslate_oddLift (z : Lattice) (v : D.H) :
    phaseTranslate D z (oddLift D v) =
      phaseSign (phaseIncrement z) • oddLift D (D.translateL z v) := by
  apply Lp.ext
  filter_upwards [coeFn_phaseTranslate D z (oddLift D v),
    ae_comp (measurePreserving_augTranslate D z) (coeFn_oddLift_isometry D v),
    Lp.coeFn_smul (phaseSign (phaseIncrement z)) (oddLift D (D.translateL z v)),
    coeFn_oddLift_isometry D (D.translateL z v),
    Auxiliary.ae_comp (Auxiliary.measurePreserving_fst D phaseLaw)
      (D.coeFn_translateL z v)] with x hleft hcomp hsmul hright hbase
  rw [hleft, hcomp, hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hright, hbase]
  change phaseSign (phaseIncrement z + x.2) * v (translate z x.1) = _
  rw [phaseSign_add]
  ring

/-- The uniform checkerboard character has mean zero. -/
lemma integral_phaseSign : ∫ σ, phaseSign σ ∂phaseLaw = 0 := by
  rw [phaseLaw, PMF.integral_eq_sum]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp [PMF.uniformOfFintype_apply, Finset.sum_insert, Finset.mem_singleton]

/-- The phase-even and phase-odd lifts are orthogonal in the actual augmented
`L²` inner product. -/
theorem inner_evenLift_oddLift (u v : D.H) :
    ⟪evenLift D 2 u, oddLift D v⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have hpoint :
      (fun x : Ω => ⟪evenLift D 2 u x, oddLift D v x⟫_ℂ) =ᵐ[law D]
        (fun x => (v x.1 * conj (u x.1)) * phaseSign x.2) := by
    filter_upwards [coeFn_evenLift D 2 u, coeFn_oddLift_isometry D v] with x hu hv
    rw [hu, hv, RCLike.inner_apply]
    ring
  rw [integral_congr_ae hpoint]
  change (∫ x : Environment × Phase,
    (v x.1 * conj (u x.1)) * phaseSign x.2 ∂D.π.prod phaseLaw) = 0
  calc
    _ = (∫ ω, v ω * conj (u ω) ∂D.π) * ∫ σ, phaseSign σ ∂phaseLaw :=
      integral_prod_mul _ _
    _ = 0 := by rw [integral_phaseSign, mul_zero]

/-- Every absolutely summable augmented convolution preserves the even lift. -/
theorem convolutionOperator_evenLift {K : Lattice → ℂ} (hK : Summable K)
    (v : D.H) :
    convolutionOperator D 2 K (evenLift D 2 v) =
      ∑' z, K z • evenLift D 2 (D.translateL z v) := by
  rw [convolutionOperator_apply D 2 hK]
  apply tsum_congr
  intro z
  change K z • phaseTranslate D z (evenLift D 2 v) = _
  rw [phaseTranslate_evenLift]

/-- The same convolution acts on the odd lift through the checkerboard-twisted
kernel `K z * (-1)^(z.1+z.2)`. -/
theorem convolutionOperator_oddLift {K : Lattice → ℂ} (hK : Summable K)
    (v : D.H) :
    convolutionOperator D 2 K (oddLift D v) =
      ∑' z, (K z * phaseSign (phaseIncrement z)) •
        oddLift D (D.translateL z v) := by
  rw [convolutionOperator_apply D 2 hK]
  apply tsum_congr
  intro z
  change K z • phaseTranslate D z (oddLift D v) = _
  rw [phaseTranslate_oddLift, smul_smul]

end

/- Finite-support and complementary convolution operators.  The definitions
are valid on every `Lᵖ`, just as the original transference bound. -/
noncomputable section

variable (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]

noncomputable def cutoffConvolutionOperator (s : Finset Lattice) (K : Lattice → ℂ) :
    Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  ∑ z ∈ s, K z • (translateLp D p z).toContinuousLinearMap

noncomputable def complementConvolutionOperator (s : Finset Lattice) (K : Lattice → ℂ) :
    Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  ∑' z : {z // z ∉ s}, K z • (translateLp D p z).toContinuousLinearMap

lemma summable_complementConvolutionOperator_terms {K : Lattice → ℂ}
    (hK : Summable K) (s : Finset Lattice) :
    Summable (fun z : {z // z ∉ s} =>
      K z • (translateLp D p z).toContinuousLinearMap) := by
  apply Summable.of_norm_bounded (hK.norm.subtype _)
  intro z
  calc
    ‖K z • (translateLp D p z).toContinuousLinearMap‖ =
        ‖K z‖ * ‖(translateLp D p z).toContinuousLinearMap‖ := norm_smul _ _
    _ ≤ ‖K z‖ * 1 := mul_le_mul_of_nonneg_left
      (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _)
    _ = ‖K z‖ := mul_one _

lemma cutoff_add_complement {K : Lattice → ℂ} (hK : Summable K)
    (s : Finset Lattice) :
    cutoffConvolutionOperator D p s K + complementConvolutionOperator D p s K =
      convolutionOperator D p K := by
  exact (summable_convolutionOperator_terms D p hK).sum_add_tsum_subtype_compl s

/-- The complementary operator norm is at most the sharp complementary `ℓ¹`
tail of the scalar kernel. -/
theorem norm_complementConvolutionOperator_le {K : Lattice → ℂ}
    (hK : Summable K) (s : Finset Lattice) :
    ‖complementConvolutionOperator D p s K‖ ≤
      ∑' z : {z // z ∉ s}, ‖K z‖ := by
  apply tsum_of_norm_bounded (hK.norm.subtype _).hasSum
  intro z
  calc
    ‖K z • (translateLp D p z).toContinuousLinearMap‖ =
        ‖K z‖ * ‖(translateLp D p z).toContinuousLinearMap‖ := norm_smul _ _
    _ ≤ ‖K z‖ * 1 := mul_le_mul_of_nonneg_left
      (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _)
    _ = ‖K z‖ := mul_one _

/-- Sharp finite-support error, in the continuous-linear-operator norm. -/
theorem norm_convolution_sub_cutoff_le {K : Lattice → ℂ} (hK : Summable K)
    (s : Finset Lattice) :
    ‖convolutionOperator D p K - cutoffConvolutionOperator D p s K‖ ≤
      ∑' z : {z // z ∉ s}, ‖K z‖ := by
  have heq : convolutionOperator D p K - cutoffConvolutionOperator D p s K =
      complementConvolutionOperator D p s K := by
    rw [← cutoff_add_complement D p hK s]
    abel
  rw [heq]
  exact norm_complementConvolutionOperator_le D p hK s

/-- Sharp support cutoffs converge in operator norm along the directed system
of all finite subsets. -/
theorem tendsto_cutoffConvolutionOperator {K : Lattice → ℂ} (hK : Summable K) :
    Tendsto (fun s : Finset Lattice => cutoffConvolutionOperator D p s K)
      atTop (𝓝 (convolutionOperator D p K)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun s => norm_nonneg _)
    (fun s => by simpa only [norm_sub_rev] using
      norm_convolution_sub_cutoff_le D p hK s)
  exact tendsto_tsum_compl_atTop_zero (fun z : Lattice => ‖K z‖)

end
end SquareIce.InfiniteVolume.PhaseAugmented
