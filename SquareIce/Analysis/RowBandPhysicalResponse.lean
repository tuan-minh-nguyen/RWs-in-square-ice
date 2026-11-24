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

An explicit period-four physical source with positive response at every mass.
-/

import SquareIce.Analysis.SkewRangeSourcePositiveMass
import SquareIce.TorusLimit.FiniteExpectation

/-!
# A row-band model with positive original physical response

The stationary law is the uniform translation orbit of an explicit period-four
square-ice environment.  It is **not** identified with the full-plane DKKLM or
Gibbs law.  On this model the original horizontal drift `phi 0` is a minus-one
eigenvector of the symmetric generator and has nonzero skew part. Consequently its
symmetric resolvent is scalar, its literal reversible-minimizer source is
nonzero at every positive mass, and the original normalized response amplitude
is strictly positive.  This supplies a genuine model-specific contrast to the
period-two skew-zero obstruction, but no small-mass logarithmic response window,
period transport, `MainMomentStatement`, or `qip`.
-/

open ComplexConjugate InnerProductSpace RCLike MeasureTheory
open scoped ComplexConjugate InnerProduct BigOperators ENNReal

noncomputable section

namespace SquareIce.Analysis.RowBandPhysicalResponse

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew
open SquareIce.TorusLimit SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.ReversibleSourceLargeMass

/-- Horizontal arrows are forward on rows zero and one and backward on rows
two and three; vertical arrows are all backward. -/
def rowBandConfiguration : Configuration 4 where
  arrow x i := if i = 0 then
      (if x.2 = 0 ∨ x.2 = 1 then .forward else .backward)
    else .backward

theorem ice_rowBandConfiguration : IceConfiguration rowBandConfiguration := by
  intro x
  simp [IceAt, rowBandConfiguration, Environment.Torus.step, Arrow.value]

def rowBandEnvironment : IceEnvironment 4 :=
  ⟨rowBandConfiguration, ice_rowBandConfiguration⟩

def rowSampleEnv (z : Vertex 4) : Environment :=
  periodicLift (z +ᵥ rowBandEnvironment)

/-- The row value, before coercion to the complex drift space. -/
def rowValue (r : ZMod 4) : ℤ :=
  if r = 0 ∨ r = 1 then 1 else -1

@[simp] theorem arrow_rowSampleEnv (z : Vertex 4) (i : Axis) (x : Lattice) :
    arrow i (rowSampleEnv z) x =
      if i = 0 then rowValue ((vertexMod 4 x + z).2) else -1 := by
  simp only [rowSampleEnv, periodicLift_arrow]
  rw [iceEnvironment_vadd_arrow]
  fin_cases i
  · simp [rowBandEnvironment, rowBandConfiguration, rowValue, arrowIntValue]
    split_ifs <;> rfl
  · simp [rowBandEnvironment, rowBandConfiguration, arrowIntValue]

@[simp] theorem translate_rowSampleEnv (w : Lattice) (z : Vertex 4) :
    translate w (rowSampleEnv z) = rowSampleEnv (vertexMod 4 w + z) := by
  simpa only [rowSampleEnv, add_vadd] using
    (periodicLift_translate 4 (z +ᵥ rowBandEnvironment) w).symm

@[simp] theorem drift_rowSampleEnv (z : Vertex 4) :
    drift 0 (rowSampleEnv z) = (rowValue z.2 : ℂ) := by
  simp [drift, vertexMod, InfiniteVolume.step, rowValue]

@[simp] theorem directSkewDrift_rowSampleEnv (z : Vertex 4) :
    directSkewDrift 0 (rowSampleEnv z) =
      ((rowValue (z.2 - 1) - rowValue (z.2 + 1) : ℤ) : ℂ) / 2 := by
  simp [directSkewDrift, iceArrowCoefficient, iceNeighborStep,
    Fin.sum_univ_four, vertexMod, InfiniteVolume.step, rowValue]
  ring_nf

theorem directSkewDrift_rowBandEnvironment :
    directSkewDrift 0 (rowSampleEnv 0) = -1 := by
  rw [directSkewDrift_rowSampleEnv]
  have hz : (0 : Vertex 4).2 = (0 : ZMod 4) := rfl
  have hm : (0 : ZMod 4) - 1 = 3 := by decide
  simp only [hz, zero_add, hm]
  rw [show rowValue (3 : ZMod 4) = -1 by
    unfold rowValue
    rw [if_neg (by decide)]]
  rw [show rowValue (1 : ZMod 4) = 1 by
    unfold rowValue
    rw [if_pos (by decide)]]
  norm_num

/-- The uniform measure on the finite torus of phase labels. -/
noncomputable def rowOrbitUniform : Measure (Vertex 4) :=
  (PMF.uniformOfFintype _).toMeasure

instance rowOrbitUniform_isProbability : IsProbabilityMeasure rowOrbitUniform := by
  unfold rowOrbitUniform
  infer_instance

lemma measurable_rowSampleEnv : Measurable rowSampleEnv :=
  (measurable_periodicLift 4).comp Measurable.of_discrete

/-- The actual pushforward of the uniform law on the translation orbit. -/
noncomputable def rowOrbitMeasure : Measure Environment :=
  Measure.map rowSampleEnv rowOrbitUniform

instance rowOrbitMeasure_isProbability : IsProbabilityMeasure rowOrbitMeasure :=
  Measure.isProbabilityMeasure_map measurable_rowSampleEnv.aemeasurable

lemma rowOrbitMeasure_map_translate (w : Lattice) :
    Measure.map (translate w) rowOrbitMeasure = rowOrbitMeasure := by
  unfold rowOrbitMeasure
  rw [Measure.map_map (InfiniteVolume.measurable_translate w) measurable_rowSampleEnv]
  simp only [Function.comp_def, translate_rowSampleEnv]
  calc
    Measure.map (fun z => rowSampleEnv (vertexMod 4 w + z)) rowOrbitUniform =
        Measure.map rowSampleEnv
          (Measure.map (fun z => vertexMod 4 w + z) rowOrbitUniform) := by
      rw [Measure.map_map measurable_rowSampleEnv Measurable.of_discrete]
      rfl
    _ = Measure.map rowSampleEnv rowOrbitUniform := by
      let e : Vertex 4 ≃ Vertex 4 :=
        { toFun := fun z => vertexMod 4 w + z
          invFun := fun z => -(vertexMod 4 w) + z
          left_inv := by intro z; dsimp; simp
          right_inv := by intro z; dsimp; simp }
      exact congrArg (Measure.map rowSampleEnv) (uniformPmfMeasure_map_equiv e)

/-- A concrete stationary full-plane square-ice model on the row-band orbit. -/
noncomputable def rowModel : StationaryModel where
  π := rowOrbitMeasure
  probability := rowOrbitMeasure_isProbability
  stationary w := ⟨InfiniteVolume.measurable_translate w, rowOrbitMeasure_map_translate w⟩

/-- Pointwise representative of the explicit symmetric generator applied to a
physical drift. -/
def directSymmetricDrift (i : Axis) (ω : Environment) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ j : Axis,
    (drift i (translate (InfiniteVolume.step j) ω) +
      drift i (translate (-InfiniteVolume.step j) ω) -
      (2 : ℂ) * drift i ω)

lemma measurable_directSymmetricDrift (i : Axis) :
    Measurable (directSymmetricDrift i) := by
  unfold directSymmetricDrift
  apply Measurable.mul measurable_const
  apply Finset.measurable_sum
  intro j _hj
  exact (((measurable_drift i).comp
    (InfiniteVolume.measurable_translate (InfiniteVolume.step j))).add
      ((measurable_drift i).comp
        (InfiniteVolume.measurable_translate (-InfiniteVolume.step j)))).sub
    (measurable_const.mul (measurable_drift i))

/-- Representative formula for the symmetric physical drift on every
stationary model. -/
lemma coeFn_symmetricPart_phi (D : StationaryModel) (i : Axis) :
    D.symmetricPart (D.phi i) =ᵐ[D.π] directSymmetricDrift i := by
  rw [D.symmetricPart_eq_explicit]
  filter_upwards [D.coeFn_explicitSymmetric (D.phi i), D.coeFn_phi i,
    D.ae_translate (InfiniteVolume.step 0) (D.coeFn_phi i),
    D.ae_translate (-InfiniteVolume.step 0) (D.coeFn_phi i),
    D.ae_translate (InfiniteVolume.step 1) (D.coeFn_phi i),
    D.ae_translate (-InfiniteVolume.step 1) (D.coeFn_phi i)]
      with ω hS h0 hxp hxm hyp hym
  rw [hS]
  simp only [directSymmetricDrift, Fin.sum_univ_two, h0, hxp, hxm, hyp, hym]

/-- Opposite next/previous rows cancel pointwise. -/
theorem rowValue_neighbour_cancel (r : ZMod 4) :
    rowValue (r + 1) + rowValue (r - 1) = 0 := by
  fin_cases r <;> decide

/-- The row-band drift is an eigenvector of the explicit symmetric generator,
with eigenvalue minus one. -/
theorem directSymmetricDrift_rowSampleEnv (z : Vertex 4) :
    directSymmetricDrift 0 (rowSampleEnv z) = -drift 0 (rowSampleEnv z) := by
  have h := rowValue_neighbour_cancel z.2
  have hc : ((rowValue (z.2 + 1) + rowValue (z.2 - 1) : ℤ) : ℂ) = 0 := by
    exact_mod_cast h
  simp only [directSymmetricDrift, Fin.sum_univ_two, translate_rowSampleEnv,
    drift_rowSampleEnv, vertexMod, InfiniteVolume.step,
    Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  norm_num only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
    zero_add, add_zero, zero_sub, sub_zero]
  push_cast at hc ⊢
  ring_nf at hc ⊢
  linear_combination (2 : ℂ)⁻¹ * hc

/-- The base row-band environment has positive mass in its translation orbit. -/
theorem rowOrbitMeasure_base_pos :
    0 < rowOrbitMeasure {rowSampleEnv 0} := by
  have hpos : 0 < rowOrbitUniform {0} := by
    rw [rowOrbitUniform,
      PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton (0 : Vertex 4))]
    simp
  rw [rowOrbitMeasure, Measure.map_apply measurable_rowSampleEnv
    (measurableSet_singleton (rowSampleEnv 0))]
  exact hpos.trans_le (measure_mono (by simp))

/-- The original horizontal physical drift has nonzero skew part on the
stationary row-band law. -/
theorem rowModel_skewPart_phi_zero_ne_zero :
    rowModel.skewPart (rowModel.phi 0) ≠ 0 := by
  intro hzero
  have hs : rowModel.skewPart (rowModel.phi 0) =ᵐ[rowModel.π]
      (fun _ => (0 : ℂ)) := by
    rw [hzero]
    exact Lp.coeFn_zero ℂ 2 rowModel.π
  have hae : directSkewDrift 0 =ᵐ[rowModel.π] 0 :=
    (coeFn_skewPart_phi rowModel 0).symm.trans hs
  change ∀ᵐ ω ∂rowOrbitMeasure, directSkewDrift 0 ω = 0 at hae
  rw [ae_iff] at hae
  have hsingleton : rowOrbitMeasure {rowSampleEnv 0} = 0 := by
    apply measure_mono_null (Set.singleton_subset_iff.mpr ?_) hae
    change directSkewDrift 0 (rowSampleEnv 0) ≠ 0
    rw [directSkewDrift_rowBandEnvironment]
    norm_num
  exact (ne_of_gt rowOrbitMeasure_base_pos) hsingleton

/-- The original horizontal drift is an eigenvector of the actual symmetric
part on the row-band model. -/
theorem rowModel_symmetricPart_phi_zero :
    rowModel.symmetricPart (rowModel.phi 0) = -rowModel.phi 0 := by
  have hdirect : (fun ω => directSymmetricDrift 0 ω) =ᵐ[rowOrbitMeasure]
      (fun ω => -drift 0 ω) := by
    have hmneg : Measurable (fun ω : Environment => -drift 0 ω) :=
      (measurable_drift 0).neg
    change ∀ᵐ ω ∂rowOrbitMeasure, directSymmetricDrift 0 ω = -drift 0 ω
    rw [rowOrbitMeasure, ae_map_iff measurable_rowSampleEnv.aemeasurable
      (measurableSet_eq_fun (measurable_directSymmetricDrift 0) hmneg)]
    exact ae_of_all _ directSymmetricDrift_rowSampleEnv
  apply Lp.ext
  filter_upwards [coeFn_symmetricPart_phi rowModel 0,
    Lp.coeFn_neg (rowModel.phi 0), rowModel.coeFn_phi 0, hdirect]
      with ω hS hneg hphi hd
  rw [hS, hneg]
  simp only [Pi.neg_apply]
  rw [hphi, hd]

/-- The symmetric resolvent of the original physical drift is explicit on the
row-band model. -/
theorem rowModel_hInverse_phi_zero {lambda : ℝ} (hlambda : 0 < lambda) :
    (rowModel.dissipativeSkewPair.hEquiv hlambda).symm (rowModel.phi 0) =
      (((lambda + 1 : ℝ) : ℂ)⁻¹) • rowModel.phi 0 := by
  have hH : rowModel.dissipativeSkewPair.H lambda (rowModel.phi 0) =
      ((lambda + 1 : ℝ) : ℂ) • rowModel.phi 0 := by
    change (lambda : ℂ) • rowModel.phi 0 - rowModel.symmetricPart (rowModel.phi 0) = _
    rw [rowModel_symmetricPart_phi_zero]
    push_cast
    module
  have hc : ((lambda + 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (add_pos_of_pos_of_nonneg hlambda zero_le_one))
  push_cast at hc
  apply (rowModel.dissipativeSkewPair.hEquiv hlambda).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change rowModel.phi 0 = rowModel.dissipativeSkewPair.H lambda
    ((((lambda + 1 : ℝ) : ℂ)⁻¹) • rowModel.phi 0)
  rw [map_smul, hH, smul_smul]
  simp [hc]

/-- The ordinary physical forcing is nonzero. -/
theorem rowModel_phi_zero_ne_zero : rowModel.phi 0 ≠ 0 := by
  intro hzero
  apply rowModel_skewPart_phi_zero_ne_zero
  rw [hzero, map_zero]

/-- The original reversible-minimizer source is nonzero at every positive
mass; this is not the skew-derived forcing `A(phi 0)`. -/
theorem rowModel_original_reversibleSource_ne_zero {lambda : ℝ}
    (hlambda : 0 < lambda) :
    rowModel.skewPart
      ((rowModel.dissipativeSkewPair.hEquiv hlambda).symm (rowModel.phi 0)) ≠ 0 := by
  rw [rowModel_hInverse_phi_zero hlambda, map_smul]
  have hc : ((lambda + 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (add_pos_of_pos_of_nonneg hlambda zero_le_one))
  exact smul_ne_zero (inv_ne_zero hc) rowModel_skewPart_phi_zero_ne_zero

/-- Strict dual-skew energy for the original drift at every positive mass. -/
theorem rowModel_original_dualSkewEnergy_pos {lambda : ℝ}
    (hlambda : 0 < lambda) :
    0 < rowModel.dissipativeSkewPair.dualSkewEnergy hlambda (rowModel.phi 0) :=
  (rowModel.dissipativeSkewPair.dualSkewEnergy_pos_iff_skew_reversibleMinimizer_ne_zero
    hlambda (rowModel.phi 0)).2 (rowModel_original_reversibleSource_ne_zero hlambda)

/-- The original physical normalized response amplitude is strictly positive
at every positive mass on the actual stationary row-band square-ice model. -/
theorem rowModel_original_responseAmplitude_pos {lambda : ℝ}
    (hlambda : 0 < lambda) :
    0 < 2 * rowModel.dissipativeSkewPair.hMinusEnergy hlambda (rowModel.phi 0) /
      rowModel.massiveResponse hlambda (rowModel.phi 0) - 1 :=
  rowModel.dualEnergy_responseAmplitude_pos_of_dualSkewEnergy_pos hlambda
    rowModel_phi_zero_ne_zero (rowModel_original_dualSkewEnergy_pos hlambda)

end SquareIce.Analysis.RowBandPhysicalResponse
