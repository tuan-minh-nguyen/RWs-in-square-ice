import SquareIce.Analysis.B2A2MassZeroRawPhaseApproximation
import SquareIce.Analysis.O2ActualSpectralExistence

set_option warningAsError true

/-!
# Spectral strong mass-zero approximation on the augmented action

For a summable lattice convolution and a vector with a scalar spectral measure,
the physical `L²` norm is the corresponding weighted Fourier norm. Applied to
the literal B2A2 rows, pointwise convergence of the symbols and dominated
convergence give strong (not operator-norm) approximation on the actual
nonperiodic augmented action. No summability of the mass-zero kernel is used.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace Filter
open Classical

namespace SquareIce.MassiveMultiplier.MassZeroSpectralStrong

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.Analysis.O2ActualSpectralExistence
open SquareIce.Analysis.O2SpectralExistence
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation

noncomputable section

set_option maxHeartbeats 800000

/-- Translation covariance with the exact square-lattice index difference. -/
lemma inner_translate_lattice (D : StationaryModel) (V : phaseH D)
    (z w : Lattice) :
    ⟪translateLp D 2 z V, translateLp D 2 w V⟫_ℂ =
      ⟪V, translateLp D 2 (w - z) V⟫_ℂ := by
  calc
    ⟪translateLp D 2 z V, translateLp D 2 w V⟫_ℂ =
        ⟪translateLp D 2 z V,
          translateLp D 2 z (translateLp D 2 (w - z) V)⟫_ℂ := by
      congr 1
      rw [← translateLp_add]
      congr 2
      abel
    _ = _ := (translateLp D 2 z).inner_map_map _ _

/-- The two-variable continuous lift of a jointly continuous, separately
one-periodic symbol. -/
def periodicContinuousMap2 (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m))
    (hmx : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hmy : ∀ x, Function.Periodic (m x) 1) : C(TwoTorus, ℂ) where
  toFun z := Quotient.liftOn₂ (z 0) (z 1) m (by
    intro a₁ b₁ a₂ b₂ ha hb
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp (Quotient.sound ha)
    obtain ⟨l, hl⟩ := QuotientAddGroup.eq.mp (Quotient.sound hb)
    rw [show a₂ = a₁ + k • (1 : ℝ) from (add_eq_of_eq_neg_add hk).symm,
      show b₂ = b₁ + l • (1 : ℝ) from (add_eq_of_eq_neg_add hl).symm]
    calc
      m a₁ b₁ = m (a₁ + k • (1 : ℝ)) b₁ := ((hmx b₁).zsmul k a₁).symm
      _ = m (a₁ + k • (1 : ℝ)) (b₁ + l • (1 : ℝ)) :=
        ((hmy (a₁ + k • (1 : ℝ))).zsmul l b₁).symm)
  continuous_toFun := by
    let q : ℝ × ℝ → UnitAddCircle × UnitAddCircle :=
      Prod.map QuotientAddGroup.mk QuotientAddGroup.mk
    let e : TwoTorus ≃ₜ UnitAddCircle × UnitAddCircle := Homeomorph.piFinTwo _
    let f : UnitAddCircle × UnitAddCircle → ℂ := fun z =>
      Quotient.liftOn₂ z.1 z.2 m (by
        intro a₁ b₁ a₂ b₂ ha hb
        obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp (Quotient.sound ha)
        obtain ⟨l, hl⟩ := QuotientAddGroup.eq.mp (Quotient.sound hb)
        rw [show a₂ = a₁ + k • (1 : ℝ) from (add_eq_of_eq_neg_add hk).symm,
          show b₂ = b₁ + l • (1 : ℝ) from (add_eq_of_eq_neg_add hl).symm]
        calc
          m a₁ b₁ = m (a₁ + k • (1 : ℝ)) b₁ := ((hmx b₁).zsmul k a₁).symm
          _ = m (a₁ + k • (1 : ℝ)) (b₁ + l • (1 : ℝ)) :=
            ((hmy (a₁ + k • (1 : ℝ))).zsmul l b₁).symm)
    have hq : Topology.IsQuotientMap q :=
      (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
        QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
    have hf : Continuous f := hq.continuous_iff.mpr (by
      have heq : f ∘ q = Function.uncurry m := by
        funext p
        rcases p with ⟨x, y⟩
        rfl
      rw [heq]
      exact hm)
    change Continuous (f ∘ e)
    exact hf.comp e.continuous


@[simp] lemma periodicContinuousMap2_coe (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m))
    (hmx : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hmy : ∀ x, Function.Periodic (m x) 1) (x y : ℝ) :
    periodicContinuousMap2 m hm hmx hmy
      ![(x : UnitAddCircle), (y : UnitAddCircle)] = m x y := rfl

lemma periodicContinuousMap2_representative (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m))
    (hmx : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hmy : ∀ x, Function.Periodic (m x) 1) (z : TwoTorus) :
    periodicContinuousMap2 m hm hmx hmy z =
      m (representative z 0) (representative z 1) := by
  have hz : z = ![((representative z 0 : ℝ) : UnitAddCircle),
      ((representative z 1 : ℝ) : UnitAddCircle)] := by
    funext i
    fin_cases i
    · exact (AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ)) (y := z 0)).symm
    · exact (AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ)) (y := z 1)).symm
  calc
    periodicContinuousMap2 m hm hmx hmy z =
        periodicContinuousMap2 m hm hmx hmy
          ![((representative z 0 : ℝ) : UnitAddCircle),
            ((representative z 1 : ℝ) : UnitAddCircle)] := congrArg _ hz
    _ = m (representative z 0) (representative z 1) :=
      periodicContinuousMap2_coe m hm hmx hmy _ _

/-- The literal positive-mass B2A2 symbol as a continuous torus function. -/
def b2A2ContinuousSymbol (μ : ℝ) (hμ : 0 < μ) : C(TwoTorus, ℂ) :=
  periodicContinuousMap2 (periodicB2A2Coefficient μ)
    (contDiff_periodicB2A2Coefficient hμ).continuous
    (periodic_x_periodicB2A2Coefficient μ)
    (periodic_y_periodicB2A2Coefficient μ)

@[simp] lemma b2A2ContinuousSymbol_apply (μ : ℝ) (hμ : 0 < μ) (z : TwoTorus) :
    b2A2ContinuousSymbol μ hμ z = b2A2SymbolTorus μ z :=
  periodicContinuousMap2_representative _ _ _ _ z

lemma mFourierCoeff_b2A2ContinuousSymbol (μ : ℝ) (hμ : 0 < μ) (k : TwoIndex) :
    UnitAddTorus.mFourierCoeff (b2A2ContinuousSymbol μ hμ) k =
      periodicB2A2Kernel μ k := by
  unfold periodicB2A2Kernel
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [b2A2ContinuousSymbol_apply]

/-- Fourier reconstruction of the raw positive-mass B2A2 symbol, reindexed
from `TwoIndex` to the physical square lattice. -/
theorem coefficientTransform_periodicB2A2Lattice (μ : ℝ) (hμ : 0 < μ)
    (x : Torus) :
    coefficientTransform (fun z : Lattice =>
      periodicB2A2Kernel μ ((finTwoArrowEquiv ℤ).symm z)) x = b2A2SymbolTorus μ x := by
  have hs : Summable (UnitAddTorus.mFourierCoeff (b2A2ContinuousSymbol μ hμ)) := by
    have heq : (fun k : TwoIndex =>
        UnitAddTorus.mFourierCoeff (b2A2ContinuousSymbol μ hμ) k) =
        periodicB2A2Kernel μ := by
      funext k
      exact mFourierCoeff_b2A2ContinuousSymbol μ hμ k
    change Summable (fun k : TwoIndex =>
      UnitAddTorus.mFourierCoeff (b2A2ContinuousSymbol μ hμ) k)
    rw [heq]
    exact summable_periodicB2A2Kernel hμ
  calc
    coefficientTransform (fun z : Lattice =>
        periodicB2A2Kernel μ ((finTwoArrowEquiv ℤ).symm z)) x =
        ∑' z : Lattice, periodicB2A2Kernel μ ((finTwoArrowEquiv ℤ).symm z) *
          character z x := coefficientTransform_apply
      ((finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_periodicB2A2Kernel hμ)) x
    _ = ∑' n : TwoIndex, periodicB2A2Kernel μ n * UnitAddTorus.mFourier n x := by
      exact (finTwoArrowEquiv ℤ).symm.tsum_eq (fun n =>
        periodicB2A2Kernel μ n * UnitAddTorus.mFourier n x)
    _ = ∑' n : TwoIndex,
        UnitAddTorus.mFourierCoeff (b2A2ContinuousSymbol μ hμ) n •
          UnitAddTorus.mFourier n x := by
      apply tsum_congr
      intro n
      rw [mFourierCoeff_b2A2ContinuousSymbol]
      rfl
    _ = b2A2ContinuousSymbol μ hμ x :=
      (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs x).tsum_eq
    _ = b2A2SymbolTorus μ x := b2A2ContinuousSymbol_apply μ hμ x


lemma character_neg_argument (z : Lattice) (x : Torus) :
    character z (-x) = conj (character z x) := by
  simp only [character, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    Pi.neg_apply, fourier_apply, smul_neg, fourier_neg', map_prod]

/-- Reflection of summable coefficients dualizes to negation of the torus
argument; no symmetry of the original kernel is assumed. -/
theorem coefficientTransform_reflect {K : Lattice → ℂ} (hK : Summable K)
    (x : Torus) :
    coefficientTransform (reflectCoefficient K) x = coefficientTransform K (-x) := by
  rw [coefficientTransform_apply (summable_reflectCoefficient hK),
    coefficientTransform_apply hK]
  calc
    (∑' z : Lattice, reflectCoefficient K z * character z x) =
        ∑' z : Lattice, K z * character (-z) x := by
      simpa only [reflectCoefficient, Equiv.neg_apply, neg_neg] using
        (Equiv.neg Lattice).tsum_eq (fun z => K z * character (-z) x)
    _ = ∑' z : Lattice, K z * character z (-x) := by
      apply tsum_congr
      intro z
      rw [character_neg, character_neg_argument]

lemma coefficientTransform_smoothB2A2 (μ : ℝ) (hμ : 0 < μ) (x : Torus) :
    coefficientTransform (smoothPeriodicKernel2Lattice (periodicB2A2Coefficient μ)) x =
      b2A2SymbolTorus μ x := by
  have heq : smoothPeriodicKernel2Lattice (periodicB2A2Coefficient μ) =
      (fun z : Lattice => periodicB2A2Kernel μ ((finTwoArrowEquiv ℤ).symm z)) := by
    funext z
    exact (periodicB2A2Kernel_eq_periodicKernel2 hμ _).symm
  rw [heq]
  exact coefficientTransform_periodicB2A2Lattice μ hμ x

lemma coefficientTransform_reflectedB2A2 (μ : ℝ) (hμ : 0 < μ) (x : Torus) :
    coefficientTransform (reflectedB2A2 μ) x = b2A2SymbolTorus μ (-x) := by
  rw [coefficientTransform_reflect
    (summable_smoothPeriodicKernel2Lattice (contDiff_periodicB2A2Coefficient hμ)
      (periodic_x_periodicB2A2Coefficient μ) (periodic_y_periodicB2A2Coefficient μ)),
    coefficientTransform_smoothB2A2 μ hμ]

/-- Exact Fourier symbol of the literal southwest row of `D u₂`. -/
theorem coefficientTransform_streamGradientTwo_one (μ : ℝ) (hμ : 0 < μ)
    (x : Torus) :
    coefficientTransform (streamGradientKernelTwo μ 1) x =
      -(SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x *
        b2A2SymbolTorus μ (-x) := by
  change coefficientTransform (fun z => -(SquareIce.Stream.faceScale : ℂ) *
    translatedCoefficient (step 0 + step 1) (reflectedB2A2 μ) z) x = _
  rw [coefficientTransform_mul
    (summable_translatedCoefficient (summable_reflectedB2A2 hμ) _),
    coefficientTransform_translate (summable_reflectedB2A2 hμ),
    coefficientTransform_reflectedB2A2 μ hμ]
  ring

/-- Exact Fourier symbol of the literal north row of `D u₂`. -/
theorem coefficientTransform_streamGradientTwo_three (μ : ℝ) (hμ : 0 < μ)
    (x : Torus) :
    coefficientTransform (streamGradientKernelTwo μ 3) x =
      (SquareIce.Stream.faceScale : ℂ) * character (step 1) x *
        b2A2SymbolTorus μ (-x) := by
  change coefficientTransform (fun z => (SquareIce.Stream.faceScale : ℂ) *
    translatedCoefficient (step 1) (reflectedB2A2 μ) z) x = _
  rw [coefficientTransform_mul
    (summable_translatedCoefficient (summable_reflectedB2A2 hμ) _),
    coefficientTransform_translate (summable_reflectedB2A2 hμ),
    coefficientTransform_reflectedB2A2 μ hμ]
  ring


lemma summable_covariance_product (D : StationaryModel) (V : phaseH D)
    {K Q : Lattice → ℂ} (hK : Summable K) (hQ : Summable Q) :
    Summable (fun p : Lattice × Lattice => conj (K p.1) * Q p.2 *
      ⟪V, translateLp D 2 (p.2 - p.1) V⟫_ℂ) := by
  have hprod : Summable (fun p : Lattice × Lattice => ‖K p.1‖ * ‖Q p.2‖) := by
    simpa only [norm_mul] using hK.norm.mul_norm hQ.norm
  apply Summable.of_norm_bounded (hprod.mul_left (‖V‖ * ‖V‖))
  intro p
  have hc : ‖⟪V, translateLp D 2 (p.2 - p.1) V⟫_ℂ‖ ≤ ‖V‖ * ‖V‖ := by
    calc
      ‖⟪V, translateLp D 2 (p.2 - p.1) V⟫_ℂ‖ ≤
          ‖V‖ * ‖translateLp D 2 (p.2 - p.1) V‖ := norm_inner_le_norm _ _
      _ = ‖V‖ * ‖V‖ := by rw [norm_translateLp]
  calc
    ‖conj (K p.1) * Q p.2 * ⟪V, translateLp D 2 (p.2 - p.1) V⟫_ℂ‖ =
        ‖K p.1‖ * ‖Q p.2‖ *
          ‖⟪V, translateLp D 2 (p.2 - p.1) V⟫_ℂ‖ := by
      simp only [norm_mul, Complex.norm_conj]
    _ ≤ ‖K p.1‖ * ‖Q p.2‖ * (‖V‖ * ‖V‖) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (‖V‖ * ‖V‖) * (‖K p.1‖ * ‖Q p.2‖) := by ring

/-- The exact Gram sum of two summable convolutions on the same cyclic
vector. -/
theorem inner_convolution_convolution_eq_tsum (D : StationaryModel)
    (V : phaseH D) {K Q : Lattice → ℂ} (hK : Summable K) (hQ : Summable Q) :
    ⟪convolutionOperator D 2 K V, convolutionOperator D 2 Q V⟫_ℂ =
      ∑' p : Lattice × Lattice, conj (K p.1) * Q p.2 *
        ⟪V, translateLp D 2 (p.2 - p.1) V⟫_ℂ := by
  have hKt := summable_convolution_apply_terms D 2 hK V
  have hQt := summable_convolution_apply_terms D 2 hQ V
  have hL : Summable (fun z => (innerSL ℂ) (K z • translateLp D 2 z V)) := by
    apply Summable.of_norm_bounded (hK.norm.mul_right ‖V‖)
    intro z
    simp only [innerSL_apply_norm, norm_smul, norm_translateLp]
    exact le_rfl
  calc
    ⟪convolutionOperator D 2 K V, convolutionOperator D 2 Q V⟫_ℂ =
        ∑' z, ⟪K z • translateLp D 2 z V, convolutionOperator D 2 Q V⟫_ℂ := by
      rw [convolutionOperator_apply D 2 hK]
      change ((innerSL ℂ) (∑' z, K z • translateLp D 2 z V))
        (convolutionOperator D 2 Q V) = _
      rw [(innerSL ℂ).map_tsum hKt]
      change (ContinuousLinearMap.apply ℂ ℂ (convolutionOperator D 2 Q V))
        (∑' z, (innerSL ℂ) (K z • translateLp D 2 z V)) = _
      rw [(ContinuousLinearMap.apply ℂ ℂ _).map_tsum hL]
      rfl
    _ = ∑' z, ∑' w, ⟪K z • translateLp D 2 z V,
        Q w • translateLp D 2 w V⟫_ℂ := by
      apply tsum_congr
      intro z
      change (innerSL ℂ (K z • translateLp D 2 z V))
        (convolutionOperator D 2 Q V) = _
      rw [convolutionOperator_apply D 2 hQ, (innerSL ℂ _).map_tsum hQt]
      rfl
    _ = ∑' z, ∑' w, conj (K z) * Q w *
        ⟪V, translateLp D 2 (w - z) V⟫_ℂ := by
      apply tsum_congr
      intro z
      apply tsum_congr
      intro w
      rw [inner_smul_left, inner_smul_right, inner_translate_lattice]
      simp only [starRingEnd_apply]
      ring
    _ = ∑' p : Lattice × Lattice, conj (K p.1) * Q p.2 *
        ⟪V, translateLp D 2 (p.2 - p.1) V⟫_ℂ :=
      (summable_covariance_product D V hK hQ).tsum_prod.symm


/-- The spectral integral of a product of two Fourier transforms is the same
covariance double sum. -/
theorem integral_conj_coefficientTransform_mul_eq_tsum (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    {K Q : Lattice → ℂ} (hK : Summable K) (hQ : Summable Q) :
    (∫ x, conj (coefficientTransform K x) * coefficientTransform Q x ∂ν) =
      ∑' p : Lattice × Lattice, conj (K p.1) * Q p.2 *
        ⟪V, translateLp D 2 (p.2 - p.1) V⟫_ℂ := by
  let A : Lattice → C(Torus, ℂ) := fun z => K z • character z
  let B : Lattice → C(Torus, ℂ) := fun z => Q z • character z
  have hA : Summable A := summable_character_terms hK
  have hB : Summable B := summable_character_terms hQ
  have hprod : Summable (fun p : Lattice × Lattice => star (A p.1) * B p.2) := by
    apply Summable.of_norm_bounded (by
      simpa only [norm_mul] using hK.norm.mul_norm hQ.norm)
    intro p
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    intro x
    simp [A, B, character, UnitAddTorus.mFourier, Circle.norm_coe]
  have hmul := hA.hasSum.star.mul hB.hasSum hprod
  have hmul' : (∑' p : Lattice × Lattice, star (A p.1) * B p.2) =
      star (coefficientTransform K) * coefficientTransform Q := hmul.tsum_eq
  calc
    (∫ x, conj (coefficientTransform K x) * coefficientTransform Q x ∂ν) =
        weightedIntegral ν 1 (star (coefficientTransform K) * coefficientTransform Q) := by
      simp only [weightedIntegral_apply, ContinuousMap.mul_apply,
        ContinuousMap.star_apply, ContinuousMap.one_apply, mul_one, starRingEnd_apply]
    _ = weightedIntegral ν 1 (∑' p : Lattice × Lattice, star (A p.1) * B p.2) :=
      congrArg (weightedIntegral ν 1) hmul'.symm
    _ = ∑' p : Lattice × Lattice, weightedIntegral ν 1 (star (A p.1) * B p.2) :=
      (weightedIntegral ν 1).map_tsum hprod
    _ = ∑' p : Lattice × Lattice, conj (K p.1) * Q p.2 *
        ⟪V, translateLp D 2 (p.2 - p.1) V⟫_ℂ := by
      apply tsum_congr
      rintro ⟨z, w⟩
      have hc : star (A z) * B w = (conj (K z) * Q w) • character (w - z) := by
        ext x
        simp only [A, B, ContinuousMap.mul_apply, ContinuousMap.star_apply,
          ContinuousMap.smul_apply, smul_eq_mul, starRingEnd_apply, star_mul]
        rw [show star (character z x) = character (-z) x from (character_neg z x).symm]
        calc
          character (-z) x * star (K z) * (Q w * character w x) =
              star (K z) * Q w * (character w x * character (-z) x) := by ring
          _ = star (K z) * Q w * character (w - z) x := by
            rw [← character_add]
            have hzw : w + -z = w - z := by abel
            rw [hzw]
      rw [hc]
      simp only [weightedIntegral_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one, integral_const_mul, hν]

/-- **Spectral Gram identity on the actual augmented Hilbert space.** -/
theorem inner_convolution_convolution_eq_spectralIntegral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    {K Q : Lattice → ℂ} (hK : Summable K) (hQ : Summable Q) :
    ⟪convolutionOperator D 2 K V, convolutionOperator D 2 Q V⟫_ℂ =
      ∫ x, conj (coefficientTransform K x) * coefficientTransform Q x ∂ν := by
  rw [inner_convolution_convolution_eq_tsum D V hK hQ,
    integral_conj_coefficientTransform_mul_eq_tsum D V ν hν hK hQ]

/-- The physical squared norm of a summable convolution is its exact spectral
`squared`-symbol integral. -/
theorem norm_convolution_sq_eq_spectralIntegral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    {K : Lattice → ℂ} (hK : Summable K) :
    ((‖convolutionOperator D 2 K V‖ ^ 2 : ℝ) : ℂ) =
      ∫ x, (Complex.normSq (coefficientTransform K x) : ℂ) ∂ν := by
  calc
    ((‖convolutionOperator D 2 K V‖ ^ 2 : ℝ) : ℂ) =
        (‖convolutionOperator D 2 K V‖ : ℂ) ^ 2 :=
      Complex.ofReal_pow _ _
    _ = ⟪convolutionOperator D 2 K V, convolutionOperator D 2 K V⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (convolutionOperator D 2 K V)).symm
    _ = ∫ x, conj (coefficientTransform K x) * coefficientTransform K x ∂ν :=
      inner_convolution_convolution_eq_spectralIntegral D V ν hν hK hK
    _ = ∫ x, (Complex.normSq (coefficientTransform K x) : ℂ) ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => Complex.normSq_eq_conj_mul_self.symm


theorem norm_convolution_sq_eq_integral_normSq (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    {K : Lattice → ℂ} (hK : Summable K) :
    ‖convolutionOperator D 2 K V‖ ^ 2 =
      ∫ x, Complex.normSq (coefficientTransform K x) ∂ν := by
  have h := congrArg Complex.re (norm_convolution_sq_eq_spectralIntegral D V ν hν hK)
  have hi : (∫ x, (Complex.normSq (coefficientTransform K x) : ℂ) ∂ν) =
      ((∫ x, Complex.normSq (coefficientTransform K x) ∂ν : ℝ) : ℂ) := integral_ofReal
  rw [hi] at h
  simpa only [Complex.ofReal_re] using h

lemma norm_character_apply (z : Lattice) (x : Torus) : ‖character z x‖ = 1 := by
  simp [character, UnitAddTorus.mFourier, Circle.norm_coe]

/-- Strong spectral Cauchy criterion for summable kernels on the genuine
nonperiodic action.  Only the *differences* have to converge; no limiting
kernel or summable mass-zero series is needed. -/
theorem cauchySeq_convolution_of_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (K : ℕ → Lattice → ℂ) (hK : ∀ n, Summable (K n)) (C : ℝ)
    (hbound : ∀ p : ℕ × ℕ, ∀ x,
      Complex.normSq (coefficientTransform (fun z => K p.1 z - K p.2 z) x) ≤ C)
    (hlim : ∀ x, Tendsto (fun p : ℕ × ℕ =>
      coefficientTransform (fun z => K p.1 z - K p.2 z) x) atTop (𝓝 0)) :
    CauchySeq (fun n => convolutionOperator D 2 (K n) V) := by
  let G : ℕ × ℕ → ℝ := fun p => ∫ x,
    Complex.normSq (coefficientTransform (fun z => K p.1 z - K p.2 z) x) ∂ν
  have hG : Tendsto G atTop (𝓝 0) := by
    have hD : Tendsto (fun p : ℕ × ℕ => ∫ x,
        Complex.normSq (coefficientTransform (fun z => K p.1 z - K p.2 z) x) ∂ν)
        atTop (𝓝 (∫ _x : Torus, (0 : ℝ) ∂ν)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      · exact Eventually.of_forall fun p =>
          (Complex.continuous_normSq.comp
            (coefficientTransform (fun z => K p.1 z - K p.2 z)).continuous).measurable.aestronglyMeasurable
      · exact Eventually.of_forall fun p => ae_of_all _ fun x => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)] using hbound p x
      · exact integrable_const C
      · exact ae_of_all _ fun x => by
          have hx := (Complex.continuous_normSq.tendsto (0 : ℂ)).comp (hlim x)
          simpa only [Function.comp_def, Complex.normSq_zero] using hx
    simpa [G] using hD
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hdist (p : ℕ × ℕ) :
      dist (convolutionOperator D 2 (K p.1) V)
          (convolutionOperator D 2 (K p.2) V) ^ 2 = G p := by
    rw [dist_eq_norm]
    change ‖(convolutionOperator D 2 (K p.1) - convolutionOperator D 2 (K p.2)) V‖ ^ 2 = G p
    rw [← convolutionOperator_sub D 2 (hK p.1) (hK p.2)]
    exact norm_convolution_sq_eq_integral_normSq D V ν hν ((hK p.1).sub (hK p.2))
  have hsqrt := hG.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  apply hsqrt.congr
  intro p
  rw [← hdist p, Real.sqrt_sq dist_nonneg]


lemma normSq_scaled_b2A2_sub_le (a : ℂ) {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (x : Torus) :
    Complex.normSq (a * (b2A2SymbolTorus μ x - b2A2SymbolTorus ν x)) ≤
      4 * ‖a‖ ^ 2 := by
  have hsub : ‖b2A2SymbolTorus μ x - b2A2SymbolTorus ν x‖ ≤ 2 := by
    calc
      ‖b2A2SymbolTorus μ x - b2A2SymbolTorus ν x‖ ≤
          ‖b2A2SymbolTorus μ x‖ + ‖b2A2SymbolTorus ν x‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_b2A2SymbolTorus_le_one hμ _)
        (norm_b2A2SymbolTorus_le_one hν _)
      _ = 2 := by norm_num
  calc
    Complex.normSq (a * (b2A2SymbolTorus μ x - b2A2SymbolTorus ν x)) =
        (‖a‖ * ‖b2A2SymbolTorus μ x - b2A2SymbolTorus ν x‖) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul]
    _ ≤ (‖a‖ * 2) ^ 2 := by gcongr
    _ = 4 * ‖a‖ ^ 2 := by ring

lemma tendsto_scaled_b2A2_sub_zero (μ : ℕ → ℝ) (hμ : Tendsto μ atTop (𝓝 0))
    (a : ℂ) (x : Torus) :
    Tendsto (fun p : ℕ × ℕ =>
      a * (b2A2SymbolTorus (μ p.1) (-x) - b2A2SymbolTorus (μ p.2) (-x)))
      atTop (𝓝 0) := by
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨(b, 0), fun _p hp => hp.1⟩
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨(0, b), fun _p hp => hp.2⟩
  have hl : Tendsto (fun p : ℕ × ℕ => b2A2SymbolTorus (μ p.1) (-x)) atTop
      (𝓝 (b2A2SymbolTorus 0 (-x))) :=
    (tendsto_b2A2SymbolTorus_zero_mass_seq μ hμ (-x)).comp hfst
  have hr : Tendsto (fun p : ℕ × ℕ => b2A2SymbolTorus (μ p.2) (-x)) atTop
      (𝓝 (b2A2SymbolTorus 0 (-x))) :=
    (tendsto_b2A2SymbolTorus_zero_mass_seq μ hμ (-x)).comp hsnd
  have hsub : Tendsto (fun p : ℕ × ℕ =>
      b2A2SymbolTorus (μ p.1) (-x) - b2A2SymbolTorus (μ p.2) (-x))
      atTop (𝓝 (0 : ℂ)) := by
    convert hl.sub hr using 1
    simp
  simpa using tendsto_const_nhds.mul hsub

lemma coefficientTransform_streamGradientTwo_one_sub {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (x : Torus) :
    coefficientTransform (fun z => streamGradientKernelTwo μ 1 z -
      streamGradientKernelTwo ν 1 z) x =
      (-(SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x) *
        (b2A2SymbolTorus μ (-x) - b2A2SymbolTorus ν (-x)) := by
  rw [coefficientTransform_sub (summable_streamGradientKernelTwo hμ 1)
    (summable_streamGradientKernelTwo hν 1),
    coefficientTransform_streamGradientTwo_one μ hμ,
    coefficientTransform_streamGradientTwo_one ν hν]
  ring

lemma coefficientTransform_streamGradientTwo_three_sub {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (x : Torus) :
    coefficientTransform (fun z => streamGradientKernelTwo μ 3 z -
      streamGradientKernelTwo ν 3 z) x =
      ((SquareIce.Stream.faceScale : ℂ) * character (step 1) x) *
        (b2A2SymbolTorus μ (-x) - b2A2SymbolTorus ν (-x)) := by
  rw [coefficientTransform_sub (summable_streamGradientKernelTwo hμ 3)
    (summable_streamGradientKernelTwo hν 3),
    coefficientTransform_streamGradientTwo_three μ hμ,
    coefficientTransform_streamGradientTwo_three ν hν]
  ring

/-- Strong mass-zero Cauchy property of the actual southwest B2A2 row on any
vector carrying the displayed scalar spectral measure. -/
theorem cauchySeq_streamGradientTwo_one_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    CauchySeq (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1) V) := by
  apply cauchySeq_convolution_of_spectral D V ν hν _
    (fun n => summable_streamGradientKernelTwo (hμpos n) 1)
    (4 * ‖(SquareIce.Stream.faceScale : ℂ)‖ ^ 2)
  · intro p x
    rw [coefficientTransform_streamGradientTwo_one_sub (hμpos p.1) (hμpos p.2)]
    calc
      Complex.normSq ((-(SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x) *
          (b2A2SymbolTorus (μ p.1) (-x) - b2A2SymbolTorus (μ p.2) (-x))) ≤
          4 * ‖-(SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x‖ ^ 2 :=
        normSq_scaled_b2A2_sub_le _ (hμpos p.1) (hμpos p.2) (-x)
      _ = 4 * ‖(SquareIce.Stream.faceScale : ℂ)‖ ^ 2 := by
        rw [norm_mul, norm_neg, norm_character_apply, mul_one]
  · intro x
    apply (tendsto_scaled_b2A2_sub_zero μ hμ
      (-(SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x) x).congr
    intro p
    exact (coefficientTransform_streamGradientTwo_one_sub (hμpos p.1) (hμpos p.2) x).symm

/-- The corresponding strong result for the actual north B2A2 row, with the
positive face sign and north displacement retained. -/
theorem cauchySeq_streamGradientTwo_three_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    CauchySeq (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3) V) := by
  apply cauchySeq_convolution_of_spectral D V ν hν _
    (fun n => summable_streamGradientKernelTwo (hμpos n) 3)
    (4 * ‖(SquareIce.Stream.faceScale : ℂ)‖ ^ 2)
  · intro p x
    rw [coefficientTransform_streamGradientTwo_three_sub (hμpos p.1) (hμpos p.2)]
    calc
      Complex.normSq (((SquareIce.Stream.faceScale : ℂ) * character (step 1) x) *
          (b2A2SymbolTorus (μ p.1) (-x) - b2A2SymbolTorus (μ p.2) (-x))) ≤
          4 * ‖(SquareIce.Stream.faceScale : ℂ) * character (step 1) x‖ ^ 2 :=
        normSq_scaled_b2A2_sub_le _ (hμpos p.1) (hμpos p.2) (-x)
      _ = 4 * ‖(SquareIce.Stream.faceScale : ℂ)‖ ^ 2 := by
        rw [norm_mul, norm_character_apply, mul_one]
  · intro x
    apply (tendsto_scaled_b2A2_sub_zero μ hμ
      ((SquareIce.Stream.faceScale : ℂ) * character (step 1) x) x).congr
    intro p
    exact (coefficientTransform_streamGradientTwo_three_sub (hμpos p.1) (hμpos p.2) x).symm

/-- Existence of a strong physical `L²` mass-zero limit for the southwest row.
This is vectorwise strong convergence, not an operator-norm assertion. -/
theorem exists_strong_massZero_southwest_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ∃ W : phaseH D, Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1) V)
      atTop (𝓝 W) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_streamGradientTwo_one_spectral D V ν hν μ hμpos hμ)

/-- Existence of the corresponding strong physical `L²` limit for the north
row on the same nonperiodic augmented model. -/
theorem exists_strong_massZero_north_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ∃ W : phaseH D, Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3) V)
      atTop (𝓝 W) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_streamGradientTwo_three_spectral D V ν hν μ hμpos hμ)


/-- Chosen strong mass-zero limit of the southwest row on a fixed spectral
vector and mass sequence. -/
noncomputable def massZeroSouthwestStrongLimit (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) : phaseH D :=
  Classical.choose (exists_strong_massZero_southwest_spectral D V ν hν μ hμpos hμ)

theorem tendsto_massZeroSouthwestStrongLimit (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1) V)
      atTop (𝓝 (massZeroSouthwestStrongLimit D V ν hν μ hμpos hμ)) :=
  Classical.choose_spec (exists_strong_massZero_southwest_spectral D V ν hν μ hμpos hμ)

/-- The mass-zero southwest limit retains the exact physical row bound. -/
theorem norm_massZeroSouthwestStrongLimit_le (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ‖massZeroSouthwestStrongLimit D V ν hν μ hμpos hμ‖ ≤
      SquareIce.Stream.faceScale * ‖V‖ := by
  apply le_of_tendsto' (tendsto_massZeroSouthwestStrongLimit D V ν hν μ hμpos hμ).norm
  intro n
  exact (convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1)).le_of_opNorm_le
    (InfiniteVolume.PhaseAugmented.RowTransferenceL2.norm_convolutionOperator_streamGradientKernelTwo_one
      D (hμpos n)) V

/-- Chosen strong mass-zero limit of the north row. -/
noncomputable def massZeroNorthStrongLimit (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) : phaseH D :=
  Classical.choose (exists_strong_massZero_north_spectral D V ν hν μ hμpos hμ)

theorem tendsto_massZeroNorthStrongLimit (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3) V)
      atTop (𝓝 (massZeroNorthStrongLimit D V ν hν μ hμpos hμ)) :=
  Classical.choose_spec (exists_strong_massZero_north_spectral D V ν hν μ hμpos hμ)

/-- The north limit has the same physical `L²` bound. -/
theorem norm_massZeroNorthStrongLimit_le (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ‖massZeroNorthStrongLimit D V ν hν μ hμpos hμ‖ ≤
      SquareIce.Stream.faceScale * ‖V‖ := by
  apply le_of_tendsto' (tendsto_massZeroNorthStrongLimit D V ν hν μ hμpos hμ).norm
  intro n
  exact (convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3)).le_of_opNorm_le
    (InfiniteVolume.PhaseAugmented.RowTransferenceL2.norm_convolutionOperator_streamGradientKernelTwo_three
      D (hμpos n)) V

/-- Inner-product covariance on torus frequency indices, with no real-valued
or finite-cutoff assumption on the observable. -/
def innerCovariance (D : StationaryModel) (V : phaseH D) : Frequency → ℂ :=
  fun z => ⟪V, translateLp D 2 (frequencyLattice z) V⟫_ℂ

/-- Positive definiteness is the exact Koopman Gram inequality for any complex
observable. -/
theorem positiveCovariance_innerCovariance (D : StationaryModel) (V : phaseH D) :
    PositiveCovariance (innerCovariance D V) := by
  intro t a
  have he := inner_self_eq_norm_sq (𝕜 := ℂ)
    (∑ z ∈ t, a z • translateLp D 2 (frequencyLattice z) V)
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_translate_frequency] at he
  have hsum :
      (∑ u ∈ t, ∑ v ∈ t, conj (a u) * a v * innerCovariance D V (v - u)) =
        ∑ x ∈ t, a x * ∑ y ∈ t, conj (a y) * innerCovariance D V (x - y) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    ring
  rw [hsum]
  change 0 ≤ RCLike.re (∑ x ∈ t, a x * ∑ y ∈ t,
    conj (a y) * ⟪V, translateLp D 2 (frequencyLattice (x - y)) V⟫_ℂ)
  rw [he]
  exact sq_nonneg _

/-- Hermitian symmetry of the inner-product covariance. -/
theorem innerCovariance_neg (D : StationaryModel) (V : phaseH D) (z : Frequency) :
    innerCovariance D V (-z) = conj (innerCovariance D V z) := by
  have h := inner_translate_frequency D V z 0
  rw [zero_sub] at h
  change ⟪translateLp D 2 (frequencyLattice z) V, translateLp D 2 0 V⟫_ℂ =
    innerCovariance D V (-z) at h
  rw [translateLp_zero] at h
  change innerCovariance D V (-z) = conj (innerCovariance D V z)
  rw [← h]
  change ⟪translateLp D 2 (frequencyLattice z) V, V⟫_ℂ =
    conj (⟪V, translateLp D 2 (frequencyLattice z) V⟫_ℂ)
  rw [inner_conj_symm]

/-- The existing finite-covariance Herglotz construction instantiated with an
arbitrary complex observable on the actual augmented action. -/
theorem exists_spectralMeasure_innerCovariance (D : StationaryModel)
    (V : phaseH D) (s : Finset Frequency)
    (hzero : ∀ z ∉ s, innerCovariance D V z = 0)
    (hs : s.image Neg.neg = s) :
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ := by
  obtain ⟨ν, hfinite, _hdensity, hmom⟩ := exists_spectralMeasure_of_finiteCovariance
    s (innerCovariance D V) hzero (positiveCovariance_innerCovariance D V) hs
    (innerCovariance_neg D V)
  refine ⟨ν, hfinite, fun z => ?_⟩
  rw [character, hmom]
  simp only [innerCovariance, frequencyLattice_latticeFrequency]

/-- Strong nonperiodic phase-`L²` mass-zero approximation for a southwest-row
observable with explicitly finite covariance support. -/
theorem exists_strong_massZero_southwest_of_finiteCovariance (D : StationaryModel)
    (V : phaseH D) (s : Finset Frequency)
    (hzero : ∀ z ∉ s, innerCovariance D V z = 0)
    (hs : s.image Neg.neg = s)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ∃ W : phaseH D, Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1) V)
      atTop (𝓝 W) := by
  obtain ⟨ν, hfinite, hν⟩ := exists_spectralMeasure_innerCovariance D V s hzero hs
  let _ : IsFiniteMeasure ν := hfinite
  exact exists_strong_massZero_southwest_spectral D V ν hν μ hμpos hμ

/-- The corresponding north-row theorem under the same finite-covariance
hypothesis; no periodicity of the underlying stationary law is assumed. -/
theorem exists_strong_massZero_north_of_finiteCovariance (D : StationaryModel)
    (V : phaseH D) (s : Finset Frequency)
    (hzero : ∀ z ∉ s, innerCovariance D V z = 0)
    (hs : s.image Neg.neg = s)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ∃ W : phaseH D, Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3) V)
      atTop (𝓝 W) := by
  obtain ⟨ν, hfinite, hν⟩ := exists_spectralMeasure_innerCovariance D V s hzero hs
  let _ : IsFiniteMeasure ν := hfinite
  exact exists_strong_massZero_north_spectral D V ν hν μ hμpos hμ

end

end SquareIce.MassiveMultiplier.MassZeroSpectralStrong
