/-
Copyright 2026 Square Ice formalisation contributors
Licensed under the Apache License, Version 2.0

Exact small-mass physical spectrum of the explicit row-band model.
-/
import SquareIce.Analysis.PhysicalDyadicSourceBand
import SquareIce.Analysis.RowBandPhysicalResponse
import SquareIce.Components.SaturatedActualDyadicBand

open ComplexConjugate InnerProductSpace RCLike MeasureTheory
open scoped ComplexConjugate InnerProduct BigOperators ENNReal

noncomputable section

namespace SquareIce.Analysis.RowBandSmallMassSpectrum

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew
open SquareIce.TorusLimit SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.ReversibleSourceLargeMass
open SquareIce.Analysis.RowBandPhysicalResponse
open SquareIce.Analysis.PeriodicPhysicalSpectral
open TranslationPeriod

/-- Translation by a full period fixes every environment in the row-band orbit. -/
theorem translate_rowSampleEnv_of_vertexMod_eq_zero {z : Lattice}
    (hz : vertexMod 4 z = 0) (w : Vertex 4) :
    translate z (rowSampleEnv w) = rowSampleEnv w := by
  rw [translate_rowSampleEnv, hz, zero_add]

/-- The lifted row-band law has exact period four on the full-plane action. -/
lemma translate_ae_rowModel_of_vertexMod_eq_zero {z : Lattice}
    (hz : vertexMod 4 z = 0) :
    translate z =ᵐ[rowModel.π] id := by
  change ∀ᵐ ω ∂rowOrbitMeasure, translate z ω = id ω
  rw [rowOrbitMeasure, ae_map_iff measurable_rowSampleEnv.aemeasurable
    (measurableSet_eq_fun (InfiniteVolume.measurable_translate z) measurable_id)]
  exact ae_of_all _ (fun w => translate_rowSampleEnv_of_vertexMod_eq_zero hz w)

/-- The actual row-band translation representation has period four. -/
theorem rowTranslationPeriod : TranslationPeriod rowModel 4 where
  apply z hz V := by
    apply Lp.ext
    filter_upwards [rowModel.coeFn_translateL z V,
      translate_ae_rowModel_of_vertexMod_eq_zero hz] with ω hV hω
    rw [hV, hω]
    rfl

/-- The explicit symmetric second-difference operator applied to the physical
skew drift. -/
def directSymmetricSkewDrift (ω : Environment) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ j : Axis,
    (directSkewDrift 0 (translate (InfiniteVolume.step j) ω) +
      directSkewDrift 0 (translate (-InfiniteVolume.step j) ω) -
        (2 : ℂ) * directSkewDrift 0 ω)

lemma measurable_iceArrowCoefficient (k : Fin 4) :
    Measurable (fun ω : Environment => (iceArrowCoefficient ω k : ℂ)) := by
  fin_cases k <;> simp +decide [iceArrowCoefficient]
  · exact (measurable_arrowComplex 0 0).div_const 2
  · exact (measurable_arrowComplex 0 (-InfiniteVolume.step 0)).neg.div_const 2
  · exact (measurable_arrowComplex 1 0).div_const 2
  · exact (measurable_arrowComplex 1 (-InfiniteVolume.step 1)).neg.div_const 2

lemma measurable_directSkewDrift : Measurable (directSkewDrift 0) := by
  unfold directSkewDrift
  apply Finset.measurable_sum
  intro k _hk
  exact (measurable_iceArrowCoefficient k).mul
    (((measurable_drift 0).comp
      (InfiniteVolume.measurable_translate (iceNeighborStep k))).sub (measurable_drift 0))

lemma measurable_directSymmetricSkewDrift :
    Measurable directSymmetricSkewDrift := by
    apply Measurable.mul measurable_const
    apply Finset.measurable_sum
    intro j _hj
    exact ((measurable_directSkewDrift.comp
      (InfiniteVolume.measurable_translate (InfiniteVolume.step j))).add
      (measurable_directSkewDrift.comp
        (InfiniteVolume.measurable_translate (-InfiniteVolume.step j)))).sub
      (measurable_const.mul measurable_directSkewDrift)

/-- Representative formula for the symmetric generator applied to the skew
part of the horizontal physical drift. -/
lemma coeFn_symmetricPart_skewPart_phi (D : StationaryModel) :
    D.symmetricPart (D.skewPart (D.phi 0)) =ᵐ[D.π]
      directSymmetricSkewDrift := by
  rw [D.symmetricPart_eq_explicit]
  filter_upwards [D.coeFn_explicitSymmetric (D.skewPart (D.phi 0)),
    coeFn_skewPart_phi D 0,
    D.ae_translate (InfiniteVolume.step 0) (coeFn_skewPart_phi D 0),
    D.ae_translate (-InfiniteVolume.step 0) (coeFn_skewPart_phi D 0),
    D.ae_translate (InfiniteVolume.step 1) (coeFn_skewPart_phi D 0),
    D.ae_translate (-InfiniteVolume.step 1) (coeFn_skewPart_phi D 0)]
      with ω hS h0 hxp hxm hyp hym
  rw [hS]
  simp only [directSymmetricSkewDrift, Fin.sum_univ_two, h0, hxp, hxm, hyp, hym]

lemma rowSkewValue_neighbour_cancel (r : ZMod 4) :
    (rowValue (r + 1 - 1) - rowValue (r + 1 + 1) : ℤ) +
      (rowValue (r - 1 - 1) - rowValue (r - 1 + 1) : ℤ) = 0 := by
  fin_cases r <;> decide

/-- Opposite next/previous rows also cancel for the skew drift. -/
theorem directSymmetricSkewDrift_rowSampleEnv (z : Vertex 4) :
    directSymmetricSkewDrift (rowSampleEnv z) =
      -directSkewDrift 0 (rowSampleEnv z) := by
  have h := rowSkewValue_neighbour_cancel z.2
  have hc : (((rowValue (z.2 + 1 - 1) - rowValue (z.2 + 1 + 1) : ℤ) +
      (rowValue (z.2 - 1 - 1) - rowValue (z.2 - 1 + 1) : ℤ) : ℤ) : ℂ) = 0 := by
    exact_mod_cast h
  simp only [directSymmetricSkewDrift, Fin.sum_univ_two, translate_rowSampleEnv,
    directSkewDrift_rowSampleEnv, vertexMod, InfiniteVolume.step,
    Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  norm_num only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
    zero_add, add_zero, zero_sub, sub_zero]
  push_cast at hc ⊢
  ring_nf at hc ⊢
  linear_combination (1 / 4 : ℂ) * hc

/-- The skew source is itself a minus-one eigenvector of the symmetric part. -/
theorem rowModel_symmetricPart_skewPart_phi_zero :
    rowModel.symmetricPart (rowModel.skewPart (rowModel.phi 0)) =
      -rowModel.skewPart (rowModel.phi 0) := by
  have hdirect : directSymmetricSkewDrift =ᵐ[rowOrbitMeasure]
      (fun ω => -directSkewDrift 0 ω) := by
    have hmneg : Measurable (fun ω : Environment => -directSkewDrift 0 ω) :=
      measurable_directSkewDrift.neg
    change ∀ᵐ ω ∂rowOrbitMeasure,
      directSymmetricSkewDrift ω = -directSkewDrift 0 ω
    rw [rowOrbitMeasure, ae_map_iff measurable_rowSampleEnv.aemeasurable
      (measurableSet_eq_fun measurable_directSymmetricSkewDrift hmneg)]
    exact ae_of_all _ directSymmetricSkewDrift_rowSampleEnv
  apply Lp.ext
  filter_upwards [coeFn_symmetricPart_skewPart_phi rowModel,
    Lp.coeFn_neg (rowModel.skewPart (rowModel.phi 0)),
    coeFn_skewPart_phi rowModel 0, hdirect]
      with ω hS hneg hphi hd
  rw [hS, hneg]
  simp only [Pi.neg_apply]
  rw [hphi, hd]

/-- The symmetric resolvent is scalar on any minus-one symmetric eigenvector. -/
private theorem hInverse_of_symmetricPart_neg {D : StationaryModel} {V : D.H}
    (hS : D.symmetricPart V = -V) {lambda : ℝ} (hlambda : 0 < lambda) :
    (D.dissipativeSkewPair.hEquiv hlambda).symm V =
      (((lambda + 1 : ℝ) : ℂ)⁻¹) • V := by
  have hH : D.dissipativeSkewPair.H lambda V =
      ((lambda + 1 : ℝ) : ℂ) • V := by
    change (lambda : ℂ) • V - D.symmetricPart V = _
    rw [hS]
    push_cast
    module
  have hc : ((lambda + 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (add_pos_of_pos_of_nonneg hlambda zero_le_one))
  push_cast at hc
  apply (D.dissipativeSkewPair.hEquiv hlambda).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change V = D.dissipativeSkewPair.H lambda
    ((((lambda + 1 : ℝ) : ℂ)⁻¹) • V)
  rw [map_smul, hH, smul_smul]
  simp [hc]

/-- The exact resolvent of the row-band skew source at every positive mass. -/
theorem rowModel_hInverse_skewPart_phi_zero {lambda : ℝ}
    (hlambda : 0 < lambda) :
    (rowModel.dissipativeSkewPair.hEquiv hlambda).symm
        (rowModel.skewPart (rowModel.phi 0)) =
      (((lambda + 1 : ℝ) : ℂ)⁻¹) • rowModel.skewPart (rowModel.phi 0) :=
  hInverse_of_symmetricPart_neg rowModel_symmetricPart_skewPart_phi_zero hlambda

/-- Exact reversible dual energy of a minus-one symmetric eigenvector. -/
private theorem hMinusEnergy_of_symmetricPart_neg {D : StationaryModel} {V : D.H}
    (hS : D.symmetricPart V = -V) {lambda : ℝ} (hlambda : 0 < lambda) :
    D.dissipativeSkewPair.hMinusEnergy hlambda V =
      ‖V‖ ^ 2 / (lambda + 1) := by
  let P := D.dissipativeSkewPair
  change re ⟪V, (P.hEquiv hlambda).symm V⟫_ℂ = _
  rw [hInverse_of_symmetricPart_neg hS hlambda, inner_smul_right,
    ← Complex.ofReal_inv]
  have hnorm : re ⟪V, V⟫_ℂ = ‖V‖ ^ 2 := inner_self_eq_norm_sq V
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, RCLike.re_eq_complex_re]
  have hnorm' : (⟪V, V⟫_ℂ).re = ‖V‖ ^ 2 := by
    simpa only [RCLike.re_eq_complex_re] using hnorm
  rw [div_eq_mul_inv, mul_comm, hnorm']

/-- The original physical drift has the exact bounded reversible dual energy
`‖phi 0‖²/(lambda+1)` at every positive mass. -/
theorem rowModel_hMinusEnergy_phi_zero {lambda : ℝ}
    (hlambda : 0 < lambda) :
    rowModel.dissipativeSkewPair.hMinusEnergy hlambda (rowModel.phi 0) =
      ‖rowModel.phi 0‖ ^ 2 / (lambda + 1) :=
  hMinusEnergy_of_symmetricPart_neg rowModel_symmetricPart_phi_zero hlambda

/-- The physical skew source has the same exact reversible energy law. -/
theorem rowModel_hMinusEnergy_skewPart_phi_zero {lambda : ℝ}
    (hlambda : 0 < lambda) :
    rowModel.dissipativeSkewPair.hMinusEnergy hlambda
        (rowModel.skewPart (rowModel.phi 0)) =
      ‖rowModel.skewPart (rowModel.phi 0)‖ ^ 2 / (lambda + 1) :=
  hMinusEnergy_of_symmetricPart_neg rowModel_symmetricPart_skewPart_phi_zero hlambda

/-- Exact small-mass rate of the literal dual-skew energy, not merely its
strict positivity. -/
theorem rowModel_dualSkewEnergy_phi_zero {lambda : ℝ}
    (hlambda : 0 < lambda) :
    rowModel.dissipativeSkewPair.dualSkewEnergy hlambda (rowModel.phi 0) =
      ‖rowModel.skewPart (rowModel.phi 0)‖ ^ 2 / (lambda + 1) ^ 3 := by
  let P := rowModel.dissipativeSkewPair
  change P.hMinusEnergy hlambda
    (P.A ((P.hEquiv hlambda).symm (rowModel.phi 0))) = _
  rw [rowModel_hInverse_phi_zero hlambda, map_smul, ← Complex.ofReal_inv]
  rw [P.hMinusEnergy_real_smul hlambda]
  dsimp only [P]
  change (lambda + 1)⁻¹ ^ 2 *
    rowModel.dissipativeSkewPair.hMinusEnergy hlambda
      (rowModel.skewPart (rowModel.phi 0)) = _
  rw [rowModel_hMinusEnergy_skewPart_phi_zero hlambda]
  have hpos : 0 < lambda + 1 := add_pos_of_pos_of_nonneg hlambda zero_le_one
  field_simp [hpos.ne']

/-- The literal reversible-minimizer field is the explicit scalar multiple of
the skew physical drift. -/
theorem rowModel_reversibleSourceField_phi_zero {lambda : ℝ}
    (hlambda : 0 < lambda) :
    reversibleSourceField rowModel hlambda (rowModel.phi 0) =
      (((lambda + 1 : ℝ) : ℂ)⁻¹) • rowModel.skewPart (rowModel.phi 0) := by
  unfold reversibleSourceField
  rw [rowModel_hInverse_phi_zero hlambda, map_smul]

/-- Every physical Fourier source weight has the exact `(lambda+1)⁻²` law.
There is no suppressed mass-dependent mode or unscaled residual. -/
theorem rowModel_sourceSpectralWeight_phi_zero {lambda : ℝ}
    (hlambda : 0 < lambda) (q : Freq 4) :
    sourceSpectralWeight rowModel hlambda q (rowModel.phi 0) =
      (lambda + 1)⁻¹ ^ 2 *
        spectralWeight rowModel q (rowModel.skewPart (rowModel.phi 0)) := by
  unfold sourceSpectralWeight spectralWeight
  rw [rowModel_reversibleSourceField_phi_zero hlambda, map_smul, norm_smul,
    ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < (lambda + 1)⁻¹ := inv_pos.mpr
    (add_pos_of_pos_of_nonneg hlambda zero_le_one)
  rw [abs_of_pos hpos]
  ring

/-- Exact mass scaling of the source mass retained by any finite frequency
window, including a low window or an individual physical dyadic shell. -/
theorem rowModel_sourceWindowMass_phi_zero {lambda : ℝ}
    (hlambda : 0 < lambda) (T : Finset (Freq 4)) :
    (∑ q ∈ T, sourceSpectralWeight rowModel hlambda q (rowModel.phi 0)) =
      (lambda + 1)⁻¹ ^ 2 * ∑ q ∈ T,
        spectralWeight rowModel q (rowModel.skewPart (rowModel.phi 0)) := by
  simp_rw [rowModel_sourceSpectralWeight_phi_zero hlambda]
  rw [Finset.mul_sum]

/-- A nontrivial actual small-mass band client.  A nonzero skew-drift mode is
retained either in the literal low window or in one explicit physical dyadic
shell.  Its retained source mass is strictly positive. -/
theorem rowModel_exists_positive_sourceWindow_phi_zero {lambda : ℝ}
    (hlambda : 0 < lambda) :
    (0 < ∑ q ∈ lowFrequencyWindow (n := 4) lambda,
        sourceSpectralWeight rowModel hlambda q (rowModel.phi 0)) ∨
      ∃ j : ℕ, 0 < ∑ q ∈ dyadicFrequencyBand (n := 4) lambda j,
        sourceSpectralWeight rowModel hlambda q (rowModel.phi 0) := by
  classical
  obtain ⟨q, hq⟩ := exists_modeOperator_ne_zero (n := 4) rowModel
    (rowModel.skewPart (rowModel.phi 0)) rowModel_skewPart_phi_zero_ne_zero
  have hbase : 0 < spectralWeight rowModel q
      (rowModel.skewPart (rowModel.phi 0)) := by
    exact sq_pos_of_pos (norm_pos_iff.mpr hq)
  have hw : 0 < sourceSpectralWeight rowModel hlambda q (rowModel.phi 0) := by
    rw [rowModel_sourceSpectralWeight_phi_zero hlambda]
    have hfactor : 0 < (lambda + 1)⁻¹ ^ 2 := by positivity
    exact mul_pos hfactor hbase
  by_cases hlow : spectralLambda q ≤ lambda
  · left
    apply Finset.sum_pos'
    · intro r _hr
      exact sourceSpectralWeight_nonneg _ _ _ _
    · exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hlow⟩, hw⟩
  · right
    have hlq : lambda < spectralLambda q := lt_of_not_ge hlow
    have hqΛ : 0 < spectralLambda q := hlambda.trans hlq
    have hex : ∃ j : ℕ, (2 : ℝ) ^ j * lambda < spectralLambda q ∧
        spectralLambda q ≤ 2 ^ (j + 1) * lambda := by
      by_cases htwo : spectralLambda q ≤ 2 * lambda
      · refine ⟨0, ?_, ?_⟩
        · norm_num
          exact hlq
        · norm_num
          exact htwo
      · let r : ℝ := spectralLambda q / (2 * lambda)
        have hr : 1 ≤ r := by
          dsimp [r]
          exact (one_le_div (mul_pos (by norm_num) hlambda)).mpr (le_of_not_ge htwo)
        obtain ⟨j, hj⟩ := exists_mem_dyadicScale hr
        refine ⟨j, ?_, ?_⟩
        · have hpow : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) _
          have hden : 0 < 2 * lambda := mul_pos (by norm_num) hlambda
          have hleft := hj.1
          dsimp [r] at hleft
          unfold dyadicScale at hleft
          calc
            (2 : ℝ) ^ j * lambda = ((2 : ℝ) ^ j / 2) * (2 * lambda) := by ring
            _ < (spectralLambda q / (2 * lambda)) * (2 * lambda) :=
              mul_lt_mul_of_pos_right hleft hden
            _ = spectralLambda q := by field_simp [hden.ne']
        · have hden : 0 < 2 * lambda := mul_pos (by norm_num) hlambda
          have hright := hj.2
          dsimp [r] at hright
          rw [two_mul_dyadicScale] at hright
          calc
            spectralLambda q = (spectralLambda q / (2 * lambda)) * (2 * lambda) := by
              field_simp [hden.ne']
            _ ≤ (2 : ℝ) ^ j * (2 * lambda) :=
              mul_le_mul_of_nonneg_right hright hden.le
            _ = 2 ^ (j + 1) * lambda := by rw [pow_succ]; ring
    obtain ⟨j, hjlow, hjupp⟩ := hex
    refine ⟨j, ?_⟩
    apply Finset.sum_pos'
    · intro r _hr
      exact sourceSpectralWeight_nonneg _ _ _ _
    · refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hjlow, hjupp⟩, hw⟩

/-- The full nonreversible response is bounded by the sharp coercive dual
energy, here evaluated exactly rather than estimated by `lambda⁻¹`. -/
theorem rowModel_massiveResponse_le_two_hMinusEnergy {lambda : ℝ}
    (hlambda : 0 < lambda) :
    rowModel.massiveResponse hlambda (rowModel.phi 0) ≤
      2 * (‖rowModel.phi 0‖ ^ 2 / (lambda + 1)) := by
  let P := rowModel.dissipativeSkewPair
  have hle : rowModel.massiveResponse hlambda (rowModel.phi 0) ≤
      2 * P.hMinusEnergy hlambda (rowModel.phi 0) := by
    rw [rowModel.massiveResponse_eq_two_schurResponse,
      ← P.resolventQuadratic_eq_schurResponse]
    exact mul_le_mul_of_nonneg_left
      (P.resolventQuadratic_le_hMinusEnergy hlambda (rowModel.phi 0)) (by norm_num)
  rw [rowModel_hMinusEnergy_phi_zero hlambda] at hle
  exact hle

/-- Exact rational Schur lower bound for the literal full response. -/
theorem rowModel_schur_lower_phi_zero {lambda : ℝ}
    (hlambda : 0 < lambda) :
    2 * ((‖rowModel.phi 0‖ ^ 2 / (lambda + 1)) ^ 2 /
        (‖rowModel.phi 0‖ ^ 2 / (lambda + 1) +
          ‖rowModel.skewPart (rowModel.phi 0)‖ ^ 2 / (lambda + 1) ^ 3)) ≤
      rowModel.massiveResponse hlambda (rowModel.phi 0) := by
  have h := rowModel.dualEnergy_sq_div_add_dualSkewEnergy_le_massiveResponse
    hlambda (rowModel.phi 0)
  rw [rowModel_hMinusEnergy_phi_zero hlambda,
    rowModel_dualSkewEnergy_phi_zero hlambda] at h
  exact h

/-- **Bounded small-mass response obstruction.**  On this genuine row-band
square-ice model, the horizontal physical response has a mass-independent
strictly positive lower bound and a finite upper bound for every `0<lambda≤1`.
Thus its nonzero source spectrum does not manufacture a logarithmic rate. -/
theorem rowModel_massiveResponse_bounded_phi_zero {lambda : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) :
    let p := ‖rowModel.phi 0‖ ^ 2
    let b := ‖rowModel.skewPart (rowModel.phi 0)‖ ^ 2
    2 * p ^ 2 / (4 * p + b) ≤
        rowModel.massiveResponse hlambda (rowModel.phi 0) ∧
      rowModel.massiveResponse hlambda (rowModel.phi 0) ≤ 2 * p := by
  let p := ‖rowModel.phi 0‖ ^ 2
  let b := ‖rowModel.skewPart (rowModel.phi 0)‖ ^ 2
  let L := lambda + 1
  have hp : 0 < p := sq_pos_of_pos (norm_pos_iff.mpr rowModel_phi_zero_ne_zero)
  have hb : 0 < b := sq_pos_of_pos
    (norm_pos_iff.mpr rowModel_skewPart_phi_zero_ne_zero)
  have hL : 1 < L := by dsimp [L]; linarith
  have hL2 : L ≤ 2 := by dsimp [L]; linarith
  have hden : 0 < 4 * p + b := by positivity
  have hlower := rowModel_schur_lower_phi_zero hlambda
  change 2 * ((p / L) ^ 2 / (p / L + b / L ^ 3)) ≤ _ at hlower
  have hrational : 2 * ((p / L) ^ 2 / (p / L + b / L ^ 3)) =
      2 * p ^ 2 * L / (p * L ^ 2 + b) := by
    have hL0 : L ≠ 0 := ne_of_gt (zero_lt_one.trans hL)
    field_simp [hL0, hp.ne', hb.ne']
  rw [hrational] at hlower
  constructor
  · calc
      2 * p ^ 2 / (4 * p + b) ≤ 2 * p ^ 2 * L / (4 * p + b) := by
        apply div_le_div_of_nonneg_right _ hden.le
        nlinarith [sq_nonneg p]
      _ ≤ 2 * p ^ 2 * L / (p * L ^ 2 + b) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have hLsquared : L ^ 2 ≤ 4 := by nlinarith
        have hprod := mul_le_mul_of_nonneg_left hLsquared hp.le
        nlinarith
      _ ≤ rowModel.massiveResponse hlambda (rowModel.phi 0) := hlower
  · have hupper := rowModel_massiveResponse_le_two_hMinusEnergy hlambda
    change rowModel.massiveResponse hlambda (rowModel.phi 0) ≤ 2 * (p / L) at hupper
    apply hupper.trans
    have hdiv : p / L ≤ p := by
      apply (div_le_iff₀ (zero_lt_one.trans hL)).mpr
      nlinarith
    nlinarith

#print axioms translate_rowSampleEnv_of_vertexMod_eq_zero
#print axioms translate_ae_rowModel_of_vertexMod_eq_zero
#print axioms rowTranslationPeriod
#print axioms directSymmetricSkewDrift
#print axioms measurable_iceArrowCoefficient
#print axioms measurable_directSkewDrift
#print axioms measurable_directSymmetricSkewDrift
#print axioms coeFn_symmetricPart_skewPart_phi
#print axioms rowSkewValue_neighbour_cancel
#print axioms directSymmetricSkewDrift_rowSampleEnv
#print axioms rowModel_symmetricPart_skewPart_phi_zero
#check @hInverse_of_symmetricPart_neg
#print axioms hInverse_of_symmetricPart_neg
#print axioms rowModel_hInverse_skewPart_phi_zero
#check @hMinusEnergy_of_symmetricPart_neg
#print axioms hMinusEnergy_of_symmetricPart_neg
#print axioms rowModel_hMinusEnergy_phi_zero
#print axioms rowModel_hMinusEnergy_skewPart_phi_zero
#print axioms rowModel_dualSkewEnergy_phi_zero
#print axioms rowModel_reversibleSourceField_phi_zero
#print axioms rowModel_sourceSpectralWeight_phi_zero
#print axioms rowModel_sourceWindowMass_phi_zero
#print axioms rowModel_exists_positive_sourceWindow_phi_zero
#print axioms rowModel_massiveResponse_le_two_hMinusEnergy
#print axioms rowModel_schur_lower_phi_zero
#print axioms rowModel_massiveResponse_bounded_phi_zero

end SquareIce.Analysis.RowBandSmallMassSpectrum
