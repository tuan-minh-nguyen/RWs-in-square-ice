/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Large-mass nondegeneracy of the physical reversible source.
-/
import SquareIce.Analysis.ReversibleSourceSpectralFloor

open ComplexConjugate InnerProductSpace RCLike MeasureTheory
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.ReversibleSourceLargeMass

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.Environment SquareIce.Environment.Torus
open InfiniteVolume.StationaryModel
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

/-- The pointwise representative of the skew operator applied to a local
physical drift.  Unlike the resolvent source, this expression is finite-range. -/
def directSkewDrift (i : Axis) (ω : Environment) : ℂ :=
  ∑ k : Fin 4, (iceArrowCoefficient ω k : ℂ) *
    (drift i (translate (iceNeighborStep k) ω) - drift i ω)

/-- The finite-range representative is exactly the skew physical drift. -/
theorem coeFn_skewPart_phi (D : StationaryModel) (i : Axis) :
    D.skewPart (D.phi i) =ᵐ[D.π] directSkewDrift i := by
  filter_upwards [coeFn_skewPart_ice D (D.phi i), D.coeFn_phi i,
    ae_all_iff.2 (fun k => D.ae_translate (iceNeighborStep k) (D.coeFn_phi i))]
    with ω hskew hphi htrans
  rw [hskew]
  simp_rw [htrans]
  rw [hphi]
  rfl

/-- A nonconstant horizontal band, with a forward horizontal arrow on the
row `y = -1 (mod 3)` and backward arrows elsewhere.  Every row satisfies the
ice rule because both coordinates are independent of the incoming horizontal
position, while the vertical arrows are constant. -/
def bandConfiguration : Configuration 3 :=
  ⟨fun x i => if i = 0 then
      (if x.2 = -1 then .forward else .backward)
    else .backward⟩

theorem ice_bandConfiguration : IceConfiguration bandConfiguration := by
  intro x
  simp [IceAt, bandConfiguration, Environment.Torus.step, Arrow.value]

/-- The band as an actual six-vertex configuration on the `3 × 3` torus. -/
def bandEnvironment : IceEnvironment 3 :=
  ⟨bandConfiguration, ice_bandConfiguration⟩

/-- The band has direct skew horizontal drift exactly one at the origin. -/
theorem directSkewDrift_bandEnvironment :
    directSkewDrift 0 (periodicLift bandEnvironment) = 1 := by
  have hrow : (1 : ZMod 3) ≠ -1 := by decide
  norm_num [hrow, directSkewDrift, iceArrowCoefficient, iceNeighborStep, drift,
    translate, periodicLift, bandEnvironment, bandConfiguration,
    Fin.sum_univ_four, Environment.Torus.step, InfiniteVolume.step, vertexMod,
    Arrow.value, arrowIntValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, ZMod.val_one]

/-- The actual uniform `3 × 3` periodic lift has nonzero direct skew physical
horizontal drift.  This is a statement about the real model, not an extra
nonzero-mode hypothesis. -/
theorem finiteVolume_three_skewPart_phi_zero_ne_zero :
    (finiteVolumeStationaryModel 3).skewPart
      ((finiteVolumeStationaryModel 3).phi 0) ≠ 0 := by
  intro hzero
  have hs : (finiteVolumeStationaryModel 3).skewPart
      ((finiteVolumeStationaryModel 3).phi 0) =ᵐ[finiteVolumeMeasure 3]
        (fun _ => (0 : ℂ)) := by
    rw [hzero]
    exact Lp.coeFn_zero ℂ 2 (finiteVolumeMeasure 3)
  have hae : directSkewDrift 0 =ᵐ[finiteVolumeMeasure 3] 0 :=
    (coeFn_skewPart_phi (finiteVolumeStationaryModel 3) 0).symm.trans hs
  have htorus : (fun ω => directSkewDrift 0 (periodicLift ω)) =ᵐ[uniformMeasure 3]
      (fun _ => 0) :=
    ae_of_ae_map (measurable_periodicLift 3).aemeasurable hae
  change ∀ᵐ ω ∂uniformMeasure 3, directSkewDrift 0 (periodicLift ω) = 0 at htorus
  rw [ae_iff] at htorus
  have hsingleton : uniformMeasure 3 {bandEnvironment} = 0 := by
    apply measure_mono_null (Set.singleton_subset_iff.mpr ?_) htorus
    change directSkewDrift 0 (periodicLift bandEnvironment) ≠ 0
    rw [directSkewDrift_bandEnvironment]
    exact one_ne_zero
  rw [uniformMeasure, uniformPMF,
    PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton bandEnvironment)] at hsingleton
  simp at hsingleton

/-- Nonzero vectors in a periodic physical space have a nonzero Fourier mode. -/
theorem exists_modeOperator_ne_zero {n : ℕ} [NeZero n]
    (D : StationaryModel) (V : D.H) (hV : V ≠ 0) :
    ∃ q : Freq n, TranslationPeriod.modeOperator D q V ≠ 0 := by
  by_contra h
  push Not at h
  apply hV
  rw [← TranslationPeriod.sum_modeOperator (n := n) D V]
  simp [h]

/-- The coercive inverse-`H` norm bound, with `H = lambda I - S`. -/
theorem norm_hInverse_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    ‖(P.hEquiv hlambda).symm V‖ ≤ lambda⁻¹ * ‖V‖ := by
  let x : E := (P.hEquiv hlambda).symm V
  have hHx : P.H lambda x = V := P.H_apply_inverse hlambda V
  have hlower : lambda * ‖x‖ ^ 2 ≤ re ⟪V, x⟫_ℂ := by
    have h := P.hEnergy_lower lambda x
    rw [hHx] at h
    exact h
  have hquad : lambda * ‖x‖ ^ 2 ≤ ‖V‖ * ‖x‖ :=
    hlower.trans (re_inner_le_norm V x)
  have hmass : lambda * ‖x‖ ≤ ‖V‖ := by
    by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      apply le_of_mul_le_mul_right _ hxpos
      calc
        (lambda * ‖x‖) * ‖x‖ = lambda * ‖x‖ ^ 2 := by ring
        _ ≤ ‖V‖ * ‖x‖ := hquad
  calc
    ‖x‖ = lambda⁻¹ * (lambda * ‖x‖) := by field_simp [hlambda.ne']
    _ ≤ lambda⁻¹ * ‖V‖ := mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hlambda.le)

/-- Exact first-order normalization error for the reversible resolvent. -/
theorem norm_scaled_hInverse_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    ‖(lambda : ℂ) • (P.hEquiv hlambda).symm V - V‖ ≤
      ‖P.S‖ * lambda⁻¹ * ‖V‖ := by
  let x : E := (P.hEquiv hlambda).symm V
  have hHx : P.H lambda x = V := P.H_apply_inverse hlambda V
  have hid : (lambda : ℂ) • x - V = P.S x := by
    rw [← hHx]
    simp only [DissipativeSkewPair.H, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    abel
  rw [hid]
  calc
    ‖P.S x‖ ≤ ‖P.S‖ * ‖x‖ := P.S.le_opNorm x
    _ ≤ ‖P.S‖ * (lambda⁻¹ * ‖V‖) :=
      mul_le_mul_of_nonneg_left (norm_hInverse_le P hlambda V) (norm_nonneg _)
    _ = ‖P.S‖ * lambda⁻¹ * ‖V‖ := by ring

/-- The skew field at the reversible minimizer converges quantitatively to the
skew forcing after multiplication by the mass. -/
theorem norm_scaled_skew_reversibleMinimizer_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    ‖(lambda : ℂ) • P.A ((P.hEquiv hlambda).symm V) - P.A V‖ ≤
      ‖P.A‖ * ‖P.S‖ * lambda⁻¹ * ‖V‖ := by
  let x : E := (P.hEquiv hlambda).symm V
  have hid : (lambda : ℂ) • P.A x - P.A V =
      P.A ((lambda : ℂ) • x - V) := by
    rw [map_sub, map_smul]
  rw [hid]
  calc
    ‖P.A ((lambda : ℂ) • x - V)‖ ≤ ‖P.A‖ * ‖(lambda : ℂ) • x - V‖ :=
      P.A.le_opNorm _
    _ ≤ ‖P.A‖ * (‖P.S‖ * lambda⁻¹ * ‖V‖) :=
      mul_le_mul_of_nonneg_left (norm_scaled_hInverse_sub_le P hlambda V) (norm_nonneg _)
    _ = ‖P.A‖ * ‖P.S‖ * lambda⁻¹ * ‖V‖ := by ring

/-- Reverse triangle inequality for the mass-normalized reversible source. -/
theorem scaled_skew_reversibleMinimizer_norm_lower
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    ‖P.A V‖ - ‖P.A‖ * ‖P.S‖ * lambda⁻¹ * ‖V‖ ≤
      lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ := by
  let u : E := P.A ((P.hEquiv hlambda).symm V)
  have htri := norm_sub_norm_le (P.A V) ((lambda : ℂ) • u)
  rw [norm_sub_rev] at htri
  have hestimate := norm_scaled_skew_reversibleMinimizer_sub_le P hlambda V
  change ‖(lambda : ℂ) • u - P.A V‖ ≤ _ at hestimate
  have hnorm : ‖(lambda : ℂ) • u‖ = lambda * ‖u‖ := by
    rw [norm_smul]
    simp [abs_of_pos hlambda]
  rw [← hnorm]
  linarith

/-- Coercivity gives a lower, not only an upper, dual-energy estimate in terms
of the literal reversible-source norm. -/
theorem mass_mul_source_norm_sq_div_le_dualSkewEnergy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 /
        (lambda + ‖P.S‖) ^ 2 ≤ P.dualSkewEnergy hlambda V := by
  let u : E := P.A ((P.hEquiv hlambda).symm V)
  let z : E := (P.hEquiv hlambda).symm u
  let B : ℝ := lambda + ‖P.S‖
  have hB : 0 < B := add_pos_of_pos_of_nonneg hlambda (norm_nonneg _)
  have hHz : P.H lambda z = u := P.H_apply_inverse hlambda u
  have hnorm : ‖u‖ ≤ B * ‖z‖ := by
    rw [← hHz]
    exact P.norm_H_apply_le_add_opNorm hlambda z
  have hnormsq : ‖u‖ ^ 2 ≤ B ^ 2 * ‖z‖ ^ 2 := by
    calc
      ‖u‖ ^ 2 ≤ (B * ‖z‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB.le (norm_nonneg _))).2 hnorm
      _ = B ^ 2 * ‖z‖ ^ 2 := by ring
  have henergy : P.dualSkewEnergy hlambda V = P.hEnergy lambda z := by
    change P.hMinusEnergy hlambda u = P.hEnergy lambda z
    exact P.hMinusEnergy_eq_hEnergy_inverse hlambda u
  apply (div_le_iff₀ (sq_pos_of_pos hB)).2
  change lambda * ‖u‖ ^ 2 ≤ P.dualSkewEnergy hlambda V * B ^ 2
  calc
    lambda * ‖u‖ ^ 2 ≤ lambda * (B ^ 2 * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnormsq hlambda.le
    _ = B ^ 2 * (lambda * ‖z‖ ^ 2) := by ring
    _ ≤ B ^ 2 * P.hEnergy lambda z :=
      mul_le_mul_of_nonneg_left (P.hEnergy_lower lambda z) (sq_nonneg B)
    _ = P.dualSkewEnergy hlambda V * B ^ 2 := by rw [henergy]; ring

/-- Exact physical response floor in terms of the reversible-source norm.
The numerator is intentionally `lambda⁴`; no positive source is assumed here. -/
theorem source_norm_responseAmplitude_floor (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) {V : D.H} (hV : V ≠ 0) :
    lambda ^ 4 * ‖D.skewPart ((D.dissipativeSkewPair.hEquiv hlambda).symm V)‖ ^ 2 /
        ((lambda + ‖D.dissipativeSkewPair.S‖) ^ 2 *
          ((lambda + ‖D.dissipativeSkewPair.S‖ + 2 * Real.sqrt lambda) ^ 2 * ‖V‖ ^ 2)) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
        D.massiveResponse hlambda V - 1 := by
  let P := D.dissipativeSkewPair
  let B : ℝ := lambda + ‖P.S‖
  let K : ℝ := lambda + ‖P.S‖ + 2 * Real.sqrt lambda
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hnorm : 0 < ‖V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV)
  have hdual := mass_mul_source_norm_sq_div_le_dualSkewEnergy P hlambda V
  change lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 / B ^ 2 ≤
    P.dualSkewEnergy hlambda V at hdual
  have hbase := D.cube_mass_mul_dualSkewEnergy_div_le_responseAmplitude hlambda hV
  change lambda ^ 3 * P.dualSkewEnergy hlambda V /
      ((lambda + ‖P.S‖ + 2 * Real.sqrt lambda) ^ 2 * ‖V‖ ^ 2) ≤ _ at hbase
  have hnum : lambda ^ 3 *
      (lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 / B ^ 2) ≤
        lambda ^ 3 * P.dualSkewEnergy hlambda V :=
    mul_le_mul_of_nonneg_left hdual (by positivity)
  have hdiv := div_le_div_of_nonneg_right hnum (mul_nonneg (sq_nonneg K) (sq_nonneg ‖V‖))
  calc
    lambda ^ 4 * ‖D.skewPart ((D.dissipativeSkewPair.hEquiv hlambda).symm V)‖ ^ 2 /
        ((lambda + ‖D.dissipativeSkewPair.S‖) ^ 2 *
          ((lambda + ‖D.dissipativeSkewPair.S‖ + 2 * Real.sqrt lambda) ^ 2 * ‖V‖ ^ 2)) =
        lambda ^ 3 * (lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 / B ^ 2) /
          (K ^ 2 * ‖V‖ ^ 2) := by
            change lambda ^ 4 * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 /
              (B ^ 2 * (K ^ 2 * ‖V‖ ^ 2)) = _
            field_simp [hB.ne', hK.ne', hnorm.ne']
    _ ≤ lambda ^ 3 * P.dualSkewEnergy hlambda V / (K ^ 2 * ‖V‖ ^ 2) := hdiv
    _ ≤ _ := hbase

/-- The explicit large-mass threshold obtained from the first-order
resolvent error.  Division is Lean's total real division; the threshold is used
for nonzero `A V` below. -/
noncomputable def skewSourceLargeMassThreshold {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) (V : E) : ℝ :=
  (‖P.A‖ * ‖P.S‖ * ‖V‖) / ‖P.A V‖ + 1

/-- A nonzero skew forcing gives a nonzero reversible source at every mass
past the explicit threshold. -/
theorem skew_reversibleMinimizer_ne_zero_of_large_mass
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) (V : E) (hAV : P.A V ≠ 0)
    {lambda : ℝ} (hlambda_pos : 0 < lambda)
    (hlarge : skewSourceLargeMassThreshold P V ≤ lambda) :
    P.A ((P.hEquiv hlambda_pos).symm V) ≠ 0 := by
  let C : ℝ := ‖P.A‖ * ‖P.S‖ * ‖V‖
  have hnorm : 0 < ‖P.A V‖ := norm_pos_iff.mpr hAV
  have hquot : C / ‖P.A V‖ < lambda := by
    calc
      C / ‖P.A V‖ < skewSourceLargeMassThreshold P V := by
        dsimp [C, skewSourceLargeMassThreshold]
        linarith
      _ ≤ lambda := hlarge
  intro hsource
  have hscaled : (lambda : ℂ) • P.A ((P.hEquiv hlambda_pos).symm V) = 0 := by
    rw [hsource, smul_zero]
  have hestimate := norm_scaled_skew_reversibleMinimizer_sub_le P hlambda_pos V
  rw [hscaled, zero_sub, norm_neg] at hestimate
  have hlarge' : C < lambda * ‖P.A V‖ := (div_lt_iff₀ hnorm).mp hquot
  have hsmall : C * lambda⁻¹ < ‖P.A V‖ := by
    calc
      C * lambda⁻¹ < (lambda * ‖P.A V‖) * lambda⁻¹ :=
        mul_lt_mul_of_pos_right hlarge' (inv_pos.mpr hlambda_pos)
      _ = ‖P.A V‖ := by field_simp [hlambda_pos.ne']
  apply (not_le_of_gt hsmall)
  calc
    ‖P.A V‖ ≤ ‖P.A‖ * ‖P.S‖ * lambda⁻¹ * ‖V‖ := hestimate
    _ = C * lambda⁻¹ := by dsimp [C]; ring

/-- Existential packaging of the explicit source threshold. -/
theorem exists_large_mass_skew_reversibleMinimizer_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) (V : E) (hAV : P.A V ≠ 0) :
    ∃ Lambda : ℝ, 0 < Lambda ∧ ∀ {lambda : ℝ} (hlambda_pos : 0 < lambda),
      Lambda ≤ lambda → P.A ((P.hEquiv hlambda_pos).symm V) ≠ 0 := by
  have hnorm : 0 < ‖P.A V‖ := norm_pos_iff.mpr hAV
  have hC : 0 ≤ ‖P.A‖ * ‖P.S‖ * ‖V‖ := by positivity
  refine ⟨skewSourceLargeMassThreshold P V, ?_, fun {lambda} hlambda_pos hlambda =>
    skew_reversibleMinimizer_ne_zero_of_large_mass P V hAV hlambda_pos hlambda⟩
  dsimp [skewSourceLargeMassThreshold]
  positivity

/-- Eventual strict dual-skew energy from the local skew-forcing test. -/
theorem exists_large_mass_dualSkewEnergy_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) (V : E) (hAV : P.A V ≠ 0) :
    ∃ Lambda : ℝ, 0 < Lambda ∧ ∀ {lambda : ℝ} (hlambda_pos : 0 < lambda),
      Lambda ≤ lambda → 0 < P.dualSkewEnergy hlambda_pos V := by
  obtain ⟨Lambda, hLambda, hsource⟩ :=
    exists_large_mass_skew_reversibleMinimizer_ne_zero P V hAV
  refine ⟨Lambda, hLambda, fun {lambda} hlambda_pos hlambda => ?_⟩
  exact (P.dualSkewEnergy_pos_iff_skew_reversibleMinimizer_ne_zero hlambda_pos V).2
    (hsource hlambda_pos hlambda)

/-- The actual `3 × 3` periodic law has a literal nonzero physical Fourier
source mode for `phi 0` at every sufficiently large mass. -/
theorem finiteVolume_three_exists_large_mass_phi_sourceMode :
    ∃ Lambda : ℝ, 0 < Lambda ∧ ∀ {lambda : ℝ} (hlambda_pos : 0 < lambda),
      Lambda ≤ lambda → ∃ q : Freq 3,
        TranslationPeriod.modeOperator (finiteVolumeStationaryModel 3) q
          (reversibleSourceField (finiteVolumeStationaryModel 3) hlambda_pos
            ((finiteVolumeStationaryModel 3).phi 0)) ≠ 0 := by
  obtain ⟨Lambda, hLambda, hsource⟩ :=
    exists_large_mass_skew_reversibleMinimizer_ne_zero
      (finiteVolumeStationaryModel 3).dissipativeSkewPair
      ((finiteVolumeStationaryModel 3).phi 0)
      finiteVolume_three_skewPart_phi_zero_ne_zero
  refine ⟨Lambda, hLambda, fun {lambda} hlambda_pos hlambda => ?_⟩
  have hs : reversibleSourceField (finiteVolumeStationaryModel 3) hlambda_pos
      ((finiteVolumeStationaryModel 3).phi 0) ≠ 0 := by
    exact hsource hlambda_pos hlambda
  exact exists_modeOperator_ne_zero (finiteVolumeStationaryModel 3) _ hs

/-- Strict physical response for the actual periodic model, now consuming the
Wave 62 spectral-floor theorem with no nonzero-mode hypothesis left over. -/
theorem finiteVolume_three_eventual_phi_responseAmplitude_pos :
    ∃ Lambda : ℝ, 0 < Lambda ∧ ∀ {lambda : ℝ} (hlambda_pos : 0 < lambda),
      Lambda ≤ lambda →
      0 < 2 * (finiteVolumeStationaryModel 3).dissipativeSkewPair.hMinusEnergy
          hlambda_pos ((finiteVolumeStationaryModel 3).phi 0) /
        (finiteVolumeStationaryModel 3).massiveResponse hlambda_pos
          ((finiteVolumeStationaryModel 3).phi 0) - 1 := by
  obtain ⟨Lambda, hLambda, hmode⟩ := finiteVolume_three_exists_large_mass_phi_sourceMode
  refine ⟨Lambda, hLambda, fun {lambda} hlambda_pos hlambda => ?_⟩
  obtain ⟨q, hq⟩ := hmode hlambda_pos hlambda
  exact finiteVolumeTranslationPeriod.dualEnergy_responseAmplitude_pos_of_sourceMode_ne_zero
    hlambda_pos q ((finiteVolumeStationaryModel 3).phi 0) hq

end SquareIce.Analysis.ReversibleSourceLargeMass
