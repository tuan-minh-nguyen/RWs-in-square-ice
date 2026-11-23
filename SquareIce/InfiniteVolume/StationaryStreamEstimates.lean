import SquareIce.InfiniteVolume.PhaseStreamDictionary
import SquareIce.InfiniteVolume.ActualMassiveResponse
import SquareIce.Analysis.MassiveResponseComparison
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The two stream estimates on a stationary environment

This module uses the literal stationary face gradient and diagonal differences
from `main.tex`. A `StreamBoundedFace` is a real, bounded measurable stationary
observable. No independence assumption is used.

The dual norm is formulated through the positive massive energy and its exact
bounded inverse, rather than through an unformalized symbolic square root.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

open SquareIce SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel

noncomputable section
variable (D : StationaryModel)

/-- A bounded real observable on the stationary environment. -/
structure StreamBoundedFace (D : StationaryModel) where
  toFun : Environment → ℝ
  measurable_toFun : Measurable toFun
  bound : ℝ
  norm_le : ∀ ω, ‖toFun ω‖ ≤ bound

namespace StreamBoundedFace
variable {D} (ψ : StreamBoundedFace D)

def complex (ω : Environment) : ℂ := ψ.toFun ω

lemma measurable_complex : Measurable ψ.complex :=
  Complex.measurable_ofReal.comp ψ.measurable_toFun

lemma norm_complex_le (ω : Environment) : ‖ψ.complex ω‖ ≤ ψ.bound := by
  simpa only [complex, Complex.norm_real] using ψ.norm_le ω

lemma memLp (p : ℝ≥0∞) : MemLp ψ.complex p D.π :=
  MemLp.of_bound ψ.measurable_complex.aestronglyMeasurable ψ.bound
    (ae_of_all _ ψ.norm_complex_le)

noncomputable def toLp (p : ℝ≥0∞) : Lp ℂ p D.π := (ψ.memLp p).toLp ψ.complex

lemma coeFn_toLp (p : ℝ≥0∞) : ψ.toLp p =ᵐ[D.π] ψ.complex := MemLp.coeFn_toLp _

/-- Adding a real constant to a face observable. -/
def shift (c : ℝ) : StreamBoundedFace D where
  toFun ω := ψ.toFun ω + c
  measurable_toFun := ψ.measurable_toFun.add measurable_const
  bound := ψ.bound + ‖c‖
  norm_le ω := (norm_add_le _ _).trans (add_le_add (ψ.norm_le ω) le_rfl)

/-- Translation by the actual environment action. -/
def translate (z : Lattice) : StreamBoundedFace D where
  toFun ω := ψ.toFun (SquareIce.translate z ω)
  measurable_toFun := ψ.measurable_toFun.comp (measurable_translate z)
  bound := ψ.bound
  norm_le ω := ψ.norm_le _

/-- An explicitly specified increment, in particular a nearest-neighbor one. -/
def increment (z : Lattice) : StreamBoundedFace D where
  toFun ω := ψ.toFun (SquareIce.translate z ω) - ψ.toFun ω
  measurable_toFun := (ψ.measurable_toFun.comp (measurable_translate z)).sub ψ.measurable_toFun
  bound := 2 * ψ.bound
  norm_le ω := by
    change ‖ψ.toFun (SquareIce.translate z ω) - ψ.toFun ω‖ ≤ 2 * ψ.bound
    calc
      _ ≤ ‖ψ.toFun (SquareIce.translate z ω)‖ + ‖ψ.toFun ω‖ := norm_sub_le _ _
      _ ≤ ψ.bound + ψ.bound := add_le_add (ψ.norm_le _) (ψ.norm_le _)
      _ = 2 * ψ.bound := by ring

@[simp] lemma complex_shift (c : ℝ) (ω : Environment) :
    (ψ.shift c).complex ω = ψ.complex ω + (c : ℂ) := by
  simp only [complex, shift, Complex.ofReal_add]
@[simp] lemma complex_translate (z : Lattice) (ω : Environment) :
    (ψ.translate z).complex ω = ψ.complex (SquareIce.translate z ω) := by
  rfl
@[simp] lemma complex_increment (z : Lattice) (ω : Environment) :
    (ψ.increment z).complex ω = ψ.complex (SquareIce.translate z ω) - ψ.complex ω := by
  simp only [complex, increment, Complex.ofReal_sub]

end StreamBoundedFace

/-- Translation on every finite `Lᵖ` space of the stationary environment. -/
noncomputable def streamTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Lattice) :
    Lp ℂ p D.π →ₗᵢ[ℂ] Lp ℂ p D.π :=
  Lp.compMeasurePreservingₗᵢ ℂ (SquareIce.translate z) (D.stationary z)

lemma coeFn_streamTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Lattice)
    (v : Lp ℂ p D.π) :
    streamTranslateLp D p z v =ᵐ[D.π] fun ω => v (SquareIce.translate z ω) :=
  Lp.coeFn_compMeasurePreserving v (D.stationary z)

@[simp] lemma norm_streamTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Lattice)
    (v : Lp ℂ p D.π) : ‖streamTranslateLp D p z v‖ = ‖v‖ :=
  by
    exact Lp.norm_compMeasurePreserving v (D.stationary z)

lemma streamTranslateLp_two (z : Lattice) :
    (streamTranslateLp D 2 z).toContinuousLinearMap = D.translateL z := by
  apply ContinuousLinearMap.ext
  intro v
  change streamTranslateLp D 2 z v = D.translateL z v
  apply Lp.ext
  filter_upwards [coeFn_streamTranslateLp D 2 z v, D.coeFn_translateL z v] with ω h₁ h₂
  rw [h₁, h₂]

lemma streamTranslateLp_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] (z w : Lattice)
    (v : Lp ℂ p D.π) :
    streamTranslateLp D p z (streamTranslateLp D p w v) =
      streamTranslateLp D p (z + w) v := by
  apply Lp.ext
  filter_upwards [coeFn_streamTranslateLp D p z (streamTranslateLp D p w v),
    (D.stationary z).quasiMeasurePreserving.tendsto_ae.eventually
      (coeFn_streamTranslateLp D p w v),
    coeFn_streamTranslateLp D p (z + w) v] with ω hzw hw hsum
  rw [hzw, hw, hsum]
  simp only [translate_translate]
  rw [add_comm]

/-- The four literal components of the stationary face gradient in `Lᵖ`. -/
noncomputable def streamComponentLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Fin 4 → Lp ℂ p D.π →L[ℂ] Lp ℂ p D.π :=
  ![(SquareIce.Stream.faceScale : ℂ) •
      ((streamTranslateLp D p (step 0)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _),
    (SquareIce.Stream.faceScale : ℂ) •
      ((streamTranslateLp D p (step 0 + step 1)).toContinuousLinearMap -
        (streamTranslateLp D p (step 0)).toContinuousLinearMap),
    (-(SquareIce.Stream.faceScale : ℂ)) •
      ((streamTranslateLp D p (step 0 + step 1)).toContinuousLinearMap -
        (streamTranslateLp D p (step 1)).toContinuousLinearMap),
    (-(SquareIce.Stream.faceScale : ℂ)) •
      ((streamTranslateLp D p (step 1)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _)]

@[simp] lemma streamComponentLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) :
    streamComponentLp D p 0 v = (SquareIce.Stream.faceScale : ℂ) •
      (streamTranslateLp D p (step 0) v - v) := rfl

@[simp] lemma streamComponentLp_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) :
    streamComponentLp D p 1 v = (SquareIce.Stream.faceScale : ℂ) •
      (streamTranslateLp D p (step 0 + step 1) v - streamTranslateLp D p (step 0) v) := rfl

@[simp] lemma streamComponentLp_two (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) :
    streamComponentLp D p 2 v = (-(SquareIce.Stream.faceScale : ℂ)) •
      (streamTranslateLp D p (step 0 + step 1) v - streamTranslateLp D p (step 1) v) := rfl

@[simp] lemma streamComponentLp_three (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) :
    streamComponentLp D p 3 v = (-(SquareIce.Stream.faceScale : ℂ)) •
      (streamTranslateLp D p (step 1) v - v) := rfl

/-- The sum of the four component norms, convenient for the `L⁴` estimates. -/
def streamGradientNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) : ℝ :=
  ∑ k, ‖streamComponentLp D p k v‖

lemma streamGradientNorm_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) :
    0 ≤ streamGradientNorm D p v := by
  unfold streamGradientNorm
  positivity

/-- The two literal diagonal difference operators. -/
noncomputable def streamDplusLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p D.π →L[ℂ] Lp ℂ p D.π :=
  (streamTranslateLp D p (step 0 + step 1)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _
noncomputable def streamDminusLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p D.π →L[ℂ] Lp ℂ p D.π :=
  (streamTranslateLp D p (step 1)).toContinuousLinearMap -
    (streamTranslateLp D p (step 0)).toContinuousLinearMap

lemma faceScale_nonzero : (SquareIce.Stream.faceScale : ℂ) ≠ 0 := by
  have hs : SquareIce.Stream.faceScale ≠ 0 := by
    intro hs
    have h := SquareIce.Stream.faceScale_sq
    rw [hs] at h
    norm_num at h
  exact Complex.ofReal_ne_zero.mpr hs

lemma sqrtTwo_mul_faceScale :
    (Real.sqrt 2 : ℂ) * (SquareIce.Stream.faceScale : ℂ) = 1 := by
  rw [← Complex.ofReal_mul]
  norm_cast
  rw [SquareIce.Stream.faceScale]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]

/-- The diagonal plus difference is a fixed sum of the first two face components. -/
lemma streamDplus_eq_components (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) :
    streamDplusLp D p v = (Real.sqrt 2 : ℂ) •
      (streamComponentLp D p 0 v + streamComponentLp D p 1 v) := by
  simp only [streamDplusLp, streamComponentLp_zero, streamComponentLp_one,
    sub_apply, smul_sub, smul_add, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, smul_smul,
    ContinuousLinearMap.smul_apply, sqrtTwo_mul_faceScale, one_smul]
  rw [← streamTranslateLp_comp D p (step 0) (step 1) v]
  module

/-- The diagonal minus difference is a fixed sum of two signed face components. -/
lemma streamDminus_eq_components (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) :
    streamDminusLp D p v = (Real.sqrt 2 : ℂ) •
      (streamComponentLp D p 2 v + streamComponentLp D p 1 v) := by
  simp only [streamDminusLp, streamComponentLp_two, streamComponentLp_one,
    sub_apply, smul_sub, smul_add, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, smul_smul,
    ContinuousLinearMap.smul_apply, mul_neg, sqrtTwo_mul_faceScale, one_smul]
  rw [← streamTranslateLp_comp D p (step 0) (step 1) v]
  module

lemma norm_streamDplus_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) :
    ‖streamDplusLp D p v‖ ≤ Real.sqrt 2 * streamGradientNorm D p v := by
  rw [streamDplus_eq_components]
  calc
    _ ≤ ‖(Real.sqrt 2 : ℂ)‖ * ‖streamComponentLp D p 0 v + streamComponentLp D p 1 v‖ :=
      norm_smul_le _ _
    _ ≤ Real.sqrt 2 * (‖streamComponentLp D p 0 v‖ + ‖streamComponentLp D p 1 v‖) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      exact norm_add_le _ _
    _ ≤ Real.sqrt 2 * streamGradientNorm D p v := by
      gcongr
      rw [streamGradientNorm, Fin.sum_univ_four]
      linarith [norm_nonneg (streamComponentLp D p 2 v),
        norm_nonneg (streamComponentLp D p 3 v)]

lemma norm_streamDminus_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) :
    ‖streamDminusLp D p v‖ ≤ Real.sqrt 2 * streamGradientNorm D p v := by
  rw [streamDminus_eq_components]
  calc
    _ ≤ ‖(Real.sqrt 2 : ℂ)‖ * ‖streamComponentLp D p 2 v + streamComponentLp D p 1 v‖ :=
      norm_smul_le _ _
    _ ≤ Real.sqrt 2 * (‖streamComponentLp D p 2 v‖ + ‖streamComponentLp D p 1 v‖) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      exact norm_add_le _ _
    _ ≤ Real.sqrt 2 * streamGradientNorm D p v := by
      gcongr
      rw [streamGradientNorm, Fin.sum_univ_four]
      linarith [norm_nonneg (streamComponentLp D p 0 v),
        norm_nonneg (streamComponentLp D p 3 v)]

/-- The canonical `L²` representative of an `L⁴` observable on a probability space. -/
noncomputable def fourToTwo (u : Lp ℂ 4 D.π) : D.H :=
  ((Lp.memLp u).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).toLp u

lemma coeFn_fourToTwo (u : Lp ℂ 4 D.π) : fourToTwo D u =ᵐ[D.π] u := MemLp.coeFn_toLp _

end
end SquareIce.InfiniteVolume.StationaryModel.StreamEstimates


namespace SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
noncomputable section
variable (D : StationaryModel)

local instance streamFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance streamHolderFourFourTwo : ENNReal.HolderTriple 4 4 2 := by
  have h : NNReal.HolderTriple 4 4 2 := by
    rw [NNReal.holderTriple_iff]
    norm_num
  exact h.coe_ennreal (by norm_num)

/-- The adjoints of the literal diagonal differences. -/
lemma adjoint_streamDplus :
    (streamDplusLp D 2)† = D.translateL (-(step 0 + step 1)) - ContinuousLinearMap.id ℂ D.H := by
  simp only [streamDplusLp, streamTranslateLp_two, map_sub,
    D.adjoint_translateL, ContinuousLinearMap.adjoint_id]

lemma adjoint_streamDminus :
    (streamDminusLp D 2)† = D.translateL (-step 1) - D.translateL (-step 0) := by
  simp only [streamDminusLp, streamTranslateLp_two, map_sub, D.adjoint_translateL]

/-- The stationary form of `D_-^*D_+ = D_+^*D_-`. -/
theorem streamDiagonal_adjoint_comm :
    (streamDminusLp D 2)†.comp (streamDplusLp D 2) =
      (streamDplusLp D 2)†.comp (streamDminusLp D 2) := by
  rw [adjoint_streamDplus, adjoint_streamDminus]
  simp only [streamDplusLp, streamDminusLp, streamTranslateLp_two,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, D.translateL_comp]
  have h0 : -(step 0 + step 1) + step 0 = -step 1 := by abel
  have h1 : -(step 0 + step 1) + step 1 = -step 0 := by abel
  rw [show -step 1 + (step 0 + step 1) = step 0 by abel,
    show -step 0 + (step 0 + step 1) = step 1 by abel, h0, h1]
  module

lemma inner_mulFace_left (ψ : StreamBoundedFace D) (v w : D.H) :
    ⟪D.mulL (ψ.toLp ∞) v, w⟫_ℂ = ⟪v, D.mulL (ψ.toLp ∞) w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.coeFn_mulL (ψ.toLp ∞) v, D.coeFn_mulL (ψ.toLp ∞) w,
    ψ.coeFn_toLp ∞] with ω hv hw hψ
  rw [hψ] at hv hw
  simp only [RCLike.inner_apply, hv, hw, StreamBoundedFace.complex,
    map_mul, Complex.conj_ofReal]
  ring

/-- Multiplication by a real bounded face observable is self-adjoint. -/
theorem mulFace_selfAdjoint (ψ : StreamBoundedFace D) :
    IsSelfAdjoint (D.mulL (ψ.toLp ∞)) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [(D.mulL (ψ.toLp ∞)).adjoint_inner_right]
  exact inner_mulFace_left D ψ w v

/-- The literal `B_ψ = D_-^*(ψD_+) - D_+^*(ψD_-)`. -/
noncomputable def streamOperator (ψ : StreamBoundedFace D) : D.H →L[ℂ] D.H :=
  (streamDminusLp D 2)†.comp
      ((D.mulL (ψ.toLp ∞)).comp (streamDplusLp D 2)) -
    (streamDplusLp D 2)†.comp
      ((D.mulL (ψ.toLp ∞)).comp (streamDminusLp D 2))

/-- The weak diagonal (plaquette) form of the stream operator. -/
theorem inner_streamOperator (ψ : StreamBoundedFace D) (g u : D.H) :
    ⟪g, streamOperator D ψ u⟫_ℂ =
      ⟪streamDminusLp D 2 g, D.mulL (ψ.toLp ∞) (streamDplusLp D 2 u)⟫_ℂ -
      ⟪streamDplusLp D 2 g, D.mulL (ψ.toLp ∞) (streamDminusLp D 2 u)⟫_ℂ := by
  simp only [streamOperator, sub_apply, inner_sub_right,
    ContinuousLinearMap.comp_apply, (streamDminusLp D 2).adjoint_inner_right,
    (streamDplusLp D 2).adjoint_inner_right]

/-- `B_ψ` is bounded skew-adjoint for every bounded real face observable. -/
theorem streamOperator_skewAdjoint (ψ : StreamBoundedFace D) :
    (streamOperator D ψ)† = -streamOperator D ψ := by
  have hM := mulFace_selfAdjoint D ψ
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at hM
  simp only [streamOperator, map_sub, map_neg, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hM, ContinuousLinearMap.comp_assoc,
    neg_smul, one_smul]
  abel

lemma streamOperator_skew_inner (ψ : StreamBoundedFace D) (g u : D.H) :
    ⟪g, streamOperator D ψ u⟫_ℂ = -⟪streamOperator D ψ g, u⟫_ℂ := by
  rw [← (streamOperator D ψ).adjoint_inner_left, streamOperator_skewAdjoint]
  simp

lemma mulFace_shift (ψ : StreamBoundedFace D) (c : ℝ) :
    D.mulL ((ψ.shift c).toLp ∞) = D.mulL (ψ.toLp ∞) +
      (c : ℂ) • ContinuousLinearMap.id ℂ D.H := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [D.coeFn_mulL ((ψ.shift c).toLp ∞) v,
    D.coeFn_mulL (ψ.toLp ∞) v, (ψ.shift c).coeFn_toLp ∞, ψ.coeFn_toLp ∞,
    Lp.coeFn_add (D.mulL (ψ.toLp ∞) v) ((c : ℂ) • v), Lp.coeFn_smul (c : ℂ) v]
    with ω hleft hright hshift hψ hadd hsmul
  change D.mulL ((ψ.shift c).toLp ∞) v ω =
    (D.mulL (ψ.toLp ∞) v + (c : ℂ) • v) ω
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hleft, hright, hsmul, hshift, hψ]
  simp only [StreamBoundedFace.complex_shift, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply]
  ring

/-- Constant gauge invariance of the literal stationary stream. -/
theorem streamOperator_shift (ψ : StreamBoundedFace D) (c : ℝ) :
    streamOperator D (ψ.shift c) = streamOperator D ψ := by
  simp only [streamOperator, mulFace_shift, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_comp]
  rw [streamDiagonal_adjoint_comm]
  module

end
end SquareIce.InfiniteVolume.StationaryModel.StreamEstimates


namespace SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
noncomputable section
variable (D : StationaryModel)

local instance streamFactOneLeFour₂ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance streamHolderFourFourTwo₂ : ENNReal.HolderTriple 4 4 2 := by
  have h : NNReal.HolderTriple 4 4 2 := by
    rw [NNReal.holderTriple_iff]
    norm_num
  exact h.coe_ennreal (by norm_num)

lemma streamTranslateLp_two_apply (z : Lattice) (v : D.H) :
    streamTranslateLp D 2 z v = D.translateL z v :=
  congrArg (fun L : D.H →L[ℂ] D.H => L v) (streamTranslateLp_two D z)

lemma fourToTwo_translate (z : Lattice) (u : Lp ℂ 4 D.π) :
    fourToTwo D (streamTranslateLp D 4 z u) = D.translateL z (fourToTwo D u) := by
  apply Lp.ext
  filter_upwards [coeFn_fourToTwo D (streamTranslateLp D 4 z u),
    coeFn_streamTranslateLp D 4 z u, D.coeFn_translateL z (fourToTwo D u),
    D.ae_translate z (coeFn_fourToTwo D u)] with ω hleft htrans hright hbase
  rw [hleft, htrans, hright, hbase]

lemma fourToTwo_sub (u v : Lp ℂ 4 D.π) :
    fourToTwo D (u - v) = fourToTwo D u - fourToTwo D v := by
  apply Lp.ext
  filter_upwards [coeFn_fourToTwo D (u - v), coeFn_fourToTwo D u, coeFn_fourToTwo D v,
    Lp.coeFn_sub u v, Lp.coeFn_sub (fourToTwo D u) (fourToTwo D v)]
    with ω hleft hu hv hsub4 hsub2
  rw [hleft, hsub4, hsub2]
  simp only [Pi.sub_apply, hu, hv]

lemma fourToTwo_Dplus (u : Lp ℂ 4 D.π) :
    fourToTwo D (streamDplusLp D 4 u) = streamDplusLp D 2 (fourToTwo D u) := by
  simp only [streamDplusLp, sub_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  rw [fourToTwo_sub, fourToTwo_translate, streamTranslateLp_two_apply]

lemma fourToTwo_Dminus (u : Lp ℂ 4 D.π) :
    fourToTwo D (streamDminusLp D 4 u) = streamDminusLp D 2 (fourToTwo D u) := by
  simp only [streamDminusLp, sub_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [fourToTwo_sub, fourToTwo_translate, fourToTwo_translate,
    streamTranslateLp_two_apply, streamTranslateLp_two_apply]

lemma norm_continuousMultiplication_le_one : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
  intro y
  change ‖x * y‖ ≤ ‖x‖ * ‖y‖
  exact (norm_mul x y).le

/-- Product of two `L⁴` observables, viewed in `L²`. -/
noncomputable def streamProductFour (a b : Lp ℂ 4 D.π) : D.H :=
  (ContinuousLinearMap.mul ℂ ℂ).holder 2 a b

lemma coeFn_streamProductFour (a b : Lp ℂ 4 D.π) :
    streamProductFour D a b =ᵐ[D.π] fun ω => a ω * b ω :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder a b

lemma norm_streamProductFour_le (a b : Lp ℂ 4 D.π) :
    ‖streamProductFour D a b‖ ≤ ‖a‖ * ‖b‖ := by
  calc
    _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖a‖ * ‖b‖ :=
      (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le a b
    _ ≤ 1 * ‖a‖ * ‖b‖ := by
      gcongr
      exact norm_continuousMultiplication_le_one
    _ = ‖a‖ * ‖b‖ := by ring

lemma fourToTwo_mulFace (ψ : StreamBoundedFace D) (u : Lp ℂ 4 D.π) :
    D.mulL (ψ.toLp ∞) (fourToTwo D u) = streamProductFour D (ψ.toLp 4) u := by
  apply Lp.ext
  filter_upwards [D.coeFn_mulL (ψ.toLp ∞) (fourToTwo D u),
    ψ.coeFn_toLp ∞, ψ.coeFn_toLp 4, coeFn_fourToTwo D u,
    coeFn_streamProductFour D (ψ.toLp 4) u] with ω hmul hpsiInf hψ4 hu hprod
  rw [hmul, hpsiInf, hprod, hψ4, hu]

lemma mulFace_Dplus_four (ψ : StreamBoundedFace D) (u : Lp ℂ 4 D.π) :
    D.mulL (ψ.toLp ∞) (streamDplusLp D 2 (fourToTwo D u)) =
      streamProductFour D (ψ.toLp 4) (streamDplusLp D 4 u) := by
  rw [← fourToTwo_Dplus, fourToTwo_mulFace]

lemma mulFace_Dminus_four (ψ : StreamBoundedFace D) (u : Lp ℂ 4 D.π) :
    D.mulL (ψ.toLp ∞) (streamDminusLp D 2 (fourToTwo D u)) =
      streamProductFour D (ψ.toLp 4) (streamDminusLp D 4 u) := by
  rw [← fourToTwo_Dminus, fourToTwo_mulFace]

/-- Raw `L⁴×L⁴×L²` Hölder bound for the weak stream pairing. -/
theorem abs_re_inner_streamOperator_le_raw (ψ : StreamBoundedFace D)
    (u : Lp ℂ 4 D.π) (g : D.H) :
    |re ⟪g, streamOperator D ψ (fourToTwo D u)⟫_ℂ| ≤
      ‖streamDminusLp D 2 g‖ * (‖ψ.toLp 4‖ * ‖streamDplusLp D 4 u‖) +
      ‖streamDplusLp D 2 g‖ * (‖ψ.toLp 4‖ * ‖streamDminusLp D 4 u‖) := by
  rw [inner_streamOperator]
  have h₁ : ‖⟪streamDminusLp D 2 g,
      streamProductFour D (ψ.toLp 4) (streamDplusLp D 4 u)⟫_ℂ‖ ≤
      ‖streamDminusLp D 2 g‖ * (‖ψ.toLp 4‖ * ‖streamDplusLp D 4 u‖) := by
    calc
      _ ≤ ‖streamDminusLp D 2 g‖ *
          ‖streamProductFour D (ψ.toLp 4) (streamDplusLp D 4 u)‖ := norm_inner_le_norm _ _
      _ ≤ _ := by
        gcongr
        exact norm_streamProductFour_le D _ _
  have h₂ : ‖⟪streamDplusLp D 2 g,
      streamProductFour D (ψ.toLp 4) (streamDminusLp D 4 u)⟫_ℂ‖ ≤
      ‖streamDplusLp D 2 g‖ * (‖ψ.toLp 4‖ * ‖streamDminusLp D 4 u‖) := by
    calc
      _ ≤ ‖streamDplusLp D 2 g‖ *
          ‖streamProductFour D (ψ.toLp 4) (streamDminusLp D 4 u)‖ := norm_inner_le_norm _ _
      _ ≤ _ := by
        gcongr
        exact norm_streamProductFour_le D _ _
  rw [mulFace_Dplus_four, mulFace_Dminus_four]
  calc
    |re (⟪streamDminusLp D 2 g,
          streamProductFour D (ψ.toLp 4) (streamDplusLp D 4 u)⟫_ℂ -
        ⟪streamDplusLp D 2 g,
          streamProductFour D (ψ.toLp 4) (streamDminusLp D 4 u)⟫_ℂ)|
        ≤ ‖⟪streamDminusLp D 2 g,
          streamProductFour D (ψ.toLp 4) (streamDplusLp D 4 u)⟫_ℂ -
        ⟪streamDplusLp D 2 g,
          streamProductFour D (ψ.toLp 4) (streamDminusLp D 4 u)⟫_ℂ‖ :=
      RCLike.abs_re_le_norm _
    _ ≤ ‖⟪streamDminusLp D 2 g,
          streamProductFour D (ψ.toLp 4) (streamDplusLp D 4 u)⟫_ℂ‖ +
        ‖⟪streamDplusLp D 2 g,
          streamProductFour D (ψ.toLp 4) (streamDminusLp D 4 u)⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add h₁ h₂

lemma streamComponentLp_eq_stationary_component (k : Fin 4) (v : D.H) :
    streamComponentLp D 2 k v = D.component k v := by
  fin_cases k <;>
    simp [streamComponentLp, StationaryModel.component, StationaryModel.difference,
      streamTranslateLp_two, D.translateL_comp]

lemma faceMap_component_norm_le (k : Fin 4) (v : D.H) : ‖D.component k v‖ ≤ ‖D.faceMap v‖ := by
  simpa only [D.faceMap_apply] using PiLp.norm_apply_le (D.faceMap v) k

lemma streamGradientNorm_two_le_four_faceMap (v : D.H) :
    streamGradientNorm D 2 v ≤ 4 * ‖D.faceMap v‖ := by
  rw [streamGradientNorm, Fin.sum_univ_four]
  simp_rw [streamComponentLp_eq_stationary_component]
  linarith [faceMap_component_norm_le D 0 v, faceMap_component_norm_le D 1 v,
    faceMap_component_norm_le D 2 v, faceMap_component_norm_le D 3 v]

/-- First weak stream estimate, with explicit constants and no independence premise. -/
theorem abs_re_inner_streamOperator_le_first (ψ : StreamBoundedFace D)
    (u : Lp ℂ 4 D.π) (g : D.H) :
    |re ⟪g, streamOperator D ψ (fourToTwo D u)⟫_ℂ| ≤
      16 * ‖ψ.toLp 4‖ * streamGradientNorm D 4 u * ‖D.faceMap g‖ := by
  have hraw := abs_re_inner_streamOperator_le_raw D ψ u g
  have hp4 := norm_streamDplus_le D 4 u
  have hm4 := norm_streamDminus_le D 4 u
  have hp2 := norm_streamDplus_le D 2 g
  have hm2 := norm_streamDminus_le D 2 g
  have hgrad := streamGradientNorm_two_le_four_faceMap D g
  have hψ : 0 ≤ ‖ψ.toLp 4‖ := norm_nonneg _
  have hG4 : 0 ≤ streamGradientNorm D 4 u := streamGradientNorm_nonneg D 4 u
  have hf : 0 ≤ ‖D.faceMap g‖ := norm_nonneg _
  calc
    _ ≤ _ := hraw
    _ ≤ (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) *
          (‖ψ.toLp 4‖ * (Real.sqrt 2 * streamGradientNorm D 4 u)) +
        (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) *
          (‖ψ.toLp 4‖ * (Real.sqrt 2 * streamGradientNorm D 4 u)) := by
      have hpsqrt : ‖streamDplusLp D 4 u‖ ≤ Real.sqrt 2 * streamGradientNorm D 4 u := hp4
      have hmsqrt : ‖streamDminusLp D 4 u‖ ≤ Real.sqrt 2 * streamGradientNorm D 4 u := hm4
      have hpleft : ‖streamDplusLp D 2 g‖ ≤ Real.sqrt 2 * (4 * ‖D.faceMap g‖) :=
        hp2.trans (mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _))
      have hmleft : ‖streamDminusLp D 2 g‖ ≤ Real.sqrt 2 * (4 * ‖D.faceMap g‖) :=
        hm2.trans (mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _))
      gcongr <;> positivity
    _ = 8 * (Real.sqrt 2 * Real.sqrt 2) *
          (‖ψ.toLp 4‖ * streamGradientNorm D 4 u * ‖D.faceMap g‖) := by ring
    _ = 16 * ‖ψ.toLp 4‖ * streamGradientNorm D 4 u * ‖D.faceMap g‖ := by
      rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring

end
end SquareIce.InfiniteVolume.StationaryModel.StreamEstimates


namespace SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
noncomputable section
variable (D : StationaryModel)

local instance streamFactOneLeFour₃ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance streamHolderFourFourTwo₃ : ENNReal.HolderTriple 4 4 2 := by
  have h : NNReal.HolderTriple 4 4 2 := by
    rw [NNReal.holderTriple_iff]
    norm_num
  exact h.coe_ennreal (by norm_num)

/-- Translation covariance of multiplication by a face observable. -/
theorem streamTranslate_mulFace (z : Lattice) (ψ : StreamBoundedFace D) :
    (D.translateL z).comp (D.mulL (ψ.toLp ∞)) =
      (D.mulL ((ψ.translate z).toLp ∞)).comp (D.translateL z) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply]
  apply Lp.ext
  filter_upwards [D.coeFn_translateL z (D.mulL (ψ.toLp ∞) v),
    D.ae_translate z (D.coeFn_mulL (ψ.toLp ∞) v),
    D.ae_translate z (ψ.coeFn_toLp ∞),
    D.coeFn_mulL ((ψ.translate z).toLp ∞) (D.translateL z v),
    (ψ.translate z).coeFn_toLp ∞, D.coeFn_translateL z v]
    with ω hleft hmul hψ hright htransψ hv
  rw [hleft, hmul, hψ, hright, htransψ, hv]
  rfl

lemma mulFace_increment (z : Lattice) (ψ : StreamBoundedFace D) :
    D.mulL ((ψ.increment z).toLp ∞) =
      D.mulL ((ψ.translate z).toLp ∞) - D.mulL (ψ.toLp ∞) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [D.coeFn_mulL ((ψ.increment z).toLp ∞) v,
    D.coeFn_mulL ((ψ.translate z).toLp ∞) v, D.coeFn_mulL (ψ.toLp ∞) v,
    (ψ.increment z).coeFn_toLp ∞, (ψ.translate z).coeFn_toLp ∞, ψ.coeFn_toLp ∞,
    Lp.coeFn_sub (D.mulL ((ψ.translate z).toLp ∞) v) (D.mulL (ψ.toLp ∞) v)]
    with ω hinc htrans horig hδ htransψ hψ hsub
  change D.mulL ((ψ.increment z).toLp ∞) v ω =
    (D.mulL ((ψ.translate z).toLp ∞) v - D.mulL (ψ.toLp ∞) v) ω
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hinc, htrans, horig, hδ, htransψ, hψ]
  simp only [StreamBoundedFace.complex_increment,
    StreamBoundedFace.complex_translate]
  ring

/-- One translated increment in the strong residual decomposition. -/
noncomputable def streamIncrementOperator (z : Lattice) (ψ : StreamBoundedFace D) :
    D.H →L[ℂ] D.H :=
  (D.mulL ((ψ.increment z).toLp ∞)).comp (D.translateL z)

theorem streamOperator_eq_adjoint_commutators (ψ : StreamBoundedFace D) :
    streamOperator D ψ =
      (((streamDminusLp D 2)†.comp (D.mulL (ψ.toLp ∞)) -
        (D.mulL (ψ.toLp ∞)).comp ((streamDminusLp D 2)†)).comp (streamDplusLp D 2)) -
      (((streamDplusLp D 2)†.comp (D.mulL (ψ.toLp ∞)) -
        (D.mulL (ψ.toLp ∞)).comp ((streamDplusLp D 2)†)).comp (streamDminusLp D 2)) := by
  simp only [streamOperator, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_assoc]
  rw [streamDiagonal_adjoint_comm]
  abel

/-- The exact strong three-term increment identity used in `eq:flx2`. -/
theorem streamOperator_eq_increments (ψ : StreamBoundedFace D) :
    streamOperator D ψ =
      (streamIncrementOperator D (-step 1) ψ).comp (streamDplusLp D 2) -
      (streamIncrementOperator D (-step 0) ψ).comp (streamDplusLp D 2) -
      (streamIncrementOperator D (-(step 0 + step 1)) ψ).comp (streamDminusLp D 2) := by
  rw [streamOperator_eq_adjoint_commutators]
  simp only [streamIncrementOperator, mulFace_increment,
    ContinuousLinearMap.sub_comp, ← streamTranslate_mulFace,
    adjoint_streamDplus, adjoint_streamDminus,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_assoc]
  abel

/-- The four coordinate directions in the manuscript's `𝒰`. -/
def streamNeighborStep : Fin 4 → Lattice := ![step 0, -step 0, step 1, -step 1]

/-- Additive nearest-neighbor `L⁴` norm of the face gradient. -/
def streamDFaceNorm (ψ : StreamBoundedFace D) : ℝ :=
  ∑ k, ‖(ψ.increment (streamNeighborStep k)).toLp 4‖

lemma streamDFaceNorm_nonneg (ψ : StreamBoundedFace D) : 0 ≤ streamDFaceNorm D ψ := by
  unfold streamDFaceNorm
  positivity

lemma norm_increment_le_streamDFaceNorm (ψ : StreamBoundedFace D) {z : Lattice}
    (k : Fin 4) (hz : z = streamNeighborStep k) :
    ‖(ψ.increment z).toLp 4‖ ≤ streamDFaceNorm D ψ := by
  subst z
  exact Finset.single_le_sum
    (s := Finset.univ) (f := fun k : Fin 4 => ‖(ψ.increment (streamNeighborStep k)).toLp 4‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ k)

lemma norm_increment_diagonal_le_two (ψ : StreamBoundedFace D) :
    ‖(ψ.increment (-(step 0 + step 1))).toLp 4‖ ≤ 2 * streamDFaceNorm D ψ := by
  let a := (ψ.increment (-step 1)).toLp 4
  let b := (ψ.increment (-step 0)).toLp 4
  have hid : (ψ.increment (-(step 0 + step 1))).toLp 4 =
      streamTranslateLp D 4 (-step 0) a + b := by
    apply Lp.ext
    filter_upwards [(ψ.increment (-(step 0 + step 1))).coeFn_toLp 4,
      coeFn_streamTranslateLp D 4 (-step 0) a,
      D.ae_translate (-step 0) ((ψ.increment (-step 1)).coeFn_toLp 4),
      (ψ.increment (-step 0)).coeFn_toLp 4,
      Lp.coeFn_add (streamTranslateLp D 4 (-step 0) a) b]
      with ω hdiag htrans hprev hb hadd
    change (ψ.increment (-(step 0 + step 1))).toLp 4 ω =
      (streamTranslateLp D 4 (-step 0) a + b) ω
    rw [hadd]
    simp only [Pi.add_apply]
    rw [hdiag, htrans, hprev, hb]
    simp only [StreamBoundedFace.complex_increment]
    have harg : -step 1 + -step 0 = -(step 0 + step 1) := by abel
    rw [SquareIce.translate_translate, harg]
    ring
  have hnorm : ‖(ψ.increment (-(step 0 + step 1))).toLp 4‖ ≤ ‖a‖ + ‖b‖ := by
    rw [hid]
    calc
      _ ≤ ‖streamTranslateLp D 4 (-step 0) a‖ + ‖b‖ := norm_add_le _ _
      _ = ‖a‖ + ‖b‖ := by rw [norm_streamTranslateLp]
  have ha : ‖a‖ ≤ streamDFaceNorm D ψ := by
    dsimp [a]
    exact norm_increment_le_streamDFaceNorm D ψ 3 (by rfl)
  have hb' : ‖b‖ ≤ streamDFaceNorm D ψ := by
    dsimp [b]
    exact norm_increment_le_streamDFaceNorm D ψ 1 (by rfl)
  linarith

/-- One summand in the residual estimate after moving the real increment onto `u`. -/
theorem abs_re_inner_incrementOperator_le (ψ : StreamBoundedFace D) (z : Lattice)
    (u : Lp ℂ 4 D.π) (v : D.H) :
    |re ⟪fourToTwo D u, streamIncrementOperator D z ψ v⟫_ℂ| ≤
      ‖(ψ.increment z).toLp 4‖ * ‖u‖ * ‖v‖ := by
  have hself := inner_mulFace_left D (ψ.increment z) (fourToTwo D u) (D.translateL z v)
  have heq : ⟪fourToTwo D u, streamIncrementOperator D z ψ v⟫_ℂ =
      ⟪streamProductFour D ((ψ.increment z).toLp 4) u, D.translateL z v⟫_ℂ := by
    simp only [streamIncrementOperator, ContinuousLinearMap.comp_apply]
    rw [← hself, fourToTwo_mulFace]
  rw [heq]
  calc
    _ ≤ ‖⟪streamProductFour D ((ψ.increment z).toLp 4) u, D.translateL z v⟫_ℂ‖ :=
      RCLike.abs_re_le_norm _
    _ ≤ ‖streamProductFour D ((ψ.increment z).toLp 4) u‖ * ‖D.translateL z v‖ :=
      norm_inner_le_norm _ _
    _ ≤ (‖(ψ.increment z).toLp 4‖ * ‖u‖) * ‖v‖ := by
      rw [D.norm_translateL]
      gcongr
      exact norm_streamProductFour_le D _ _
    _ = ‖(ψ.increment z).toLp 4‖ * ‖u‖ * ‖v‖ := rfl

/-- Raw three-summand bound after skew-adjointness and plaquette summation. -/
theorem abs_re_inner_streamOperator_le_second_raw (ψ : StreamBoundedFace D)
    (u : Lp ℂ 4 D.π) (g : D.H) :
    |re ⟪g, streamOperator D ψ (fourToTwo D u)⟫_ℂ| ≤
      ‖(ψ.increment (-step 1)).toLp 4‖ * ‖u‖ * ‖streamDplusLp D 2 g‖ +
      ‖(ψ.increment (-step 0)).toLp 4‖ * ‖u‖ * ‖streamDplusLp D 2 g‖ +
      ‖(ψ.increment (-(step 0 + step 1))).toLp 4‖ * ‖u‖ * ‖streamDminusLp D 2 g‖ := by
  have hskew := streamOperator_skew_inner D ψ g (fourToTwo D u)
  have hsymm : re ⟪fourToTwo D u, streamOperator D ψ g⟫_ℂ =
      re ⟪streamOperator D ψ g, fourToTwo D u⟫_ℂ := inner_re_symm _ _
  rw [hskew, map_neg, abs_neg, ← hsymm, streamOperator_eq_increments]
  have h1 := abs_re_inner_incrementOperator_le D ψ (-step 1) u (streamDplusLp D 2 g)
  have h2 := abs_re_inner_incrementOperator_le D ψ (-step 0) u (streamDplusLp D 2 g)
  have h3 := abs_re_inner_incrementOperator_le D ψ (-(step 0 + step 1)) u
    (streamDminusLp D 2 g)
  simp only [sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right, map_sub]
  have htri (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [← Real.norm_eq_abs] using norm_sub_le x y
  calc
    _ ≤ |re ⟪fourToTwo D u,
          streamIncrementOperator D (-step 1) ψ (streamDplusLp D 2 g)⟫_ℂ -
        re ⟪fourToTwo D u,
          streamIncrementOperator D (-step 0) ψ (streamDplusLp D 2 g)⟫_ℂ| +
        |re ⟪fourToTwo D u,
          streamIncrementOperator D (-(step 0 + step 1)) ψ
            (streamDminusLp D 2 g)⟫_ℂ| := htri _ _
    _ ≤ (|re ⟪fourToTwo D u,
          streamIncrementOperator D (-step 1) ψ (streamDplusLp D 2 g)⟫_ℂ| +
        |re ⟪fourToTwo D u,
          streamIncrementOperator D (-step 0) ψ (streamDplusLp D 2 g)⟫_ℂ|) +
        |re ⟪fourToTwo D u,
          streamIncrementOperator D (-(step 0 + step 1)) ψ
            (streamDminusLp D 2 g)⟫_ℂ| := add_le_add (htri _ _) le_rfl
    _ ≤ _ := by linarith

/-- Second weak stream estimate, with the explicit nearest-neighbor increment norm. -/
theorem abs_re_inner_streamOperator_le_second (ψ : StreamBoundedFace D)
    (u : Lp ℂ 4 D.π) (g : D.H) :
    |re ⟪g, streamOperator D ψ (fourToTwo D u)⟫_ℂ| ≤
      16 * Real.sqrt 2 * streamDFaceNorm D ψ * ‖u‖ * ‖D.faceMap g‖ := by
  have hraw := abs_re_inner_streamOperator_le_second_raw D ψ u g
  have h1 : ‖(ψ.increment (-step 1)).toLp 4‖ ≤ streamDFaceNorm D ψ :=
    norm_increment_le_streamDFaceNorm D ψ 3 (by rfl)
  have h0 : ‖(ψ.increment (-step 0)).toLp 4‖ ≤ streamDFaceNorm D ψ :=
    norm_increment_le_streamDFaceNorm D ψ 1 (by rfl)
  have hd := norm_increment_diagonal_le_two D ψ
  have hp2 := norm_streamDplus_le D 2 g
  have hm2 := norm_streamDminus_le D 2 g
  have hgrad := streamGradientNorm_two_le_four_faceMap D g
  have hp : ‖streamDplusLp D 2 g‖ ≤ Real.sqrt 2 * (4 * ‖D.faceMap g‖) :=
    hp2.trans (mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _))
  have hm : ‖streamDminusLp D 2 g‖ ≤ Real.sqrt 2 * (4 * ‖D.faceMap g‖) :=
    hm2.trans (mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _))
  have hu : 0 ≤ ‖u‖ := norm_nonneg _
  have hdψ : 0 ≤ streamDFaceNorm D ψ := streamDFaceNorm_nonneg D ψ
  have hf : 0 ≤ ‖D.faceMap g‖ := norm_nonneg _
  calc
    _ ≤ _ := hraw
    _ ≤ streamDFaceNorm D ψ * ‖u‖ * (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) +
        streamDFaceNorm D ψ * ‖u‖ * (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) +
        (2 * streamDFaceNorm D ψ) * ‖u‖ * (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) := by
      gcongr <;> positivity
    _ = 16 * Real.sqrt 2 * streamDFaceNorm D ψ * ‖u‖ * ‖D.faceMap g‖ := by ring

end
end SquareIce.InfiniteVolume.StationaryModel.StreamEstimates


namespace SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
noncomputable section
variable (D : StationaryModel)

local instance streamFactOneLeFour₄ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The literal massive operator `mI + D*D`. -/
noncomputable def streamMassiveLaplace (m : ℝ) : D.H →L[ℂ] D.H :=
  (m : ℂ) • ContinuousLinearMap.id ℂ D.H + (D.faceMap)†.comp D.faceMap

/-- Primal massive energy with exactly the manuscript's normalization. -/
def streamMassiveEnergy (m : ℝ) (g : D.H) : ℝ := m * ‖g‖ ^ 2 + ‖D.faceMap g‖ ^ 2

lemma streamMassiveEnergy_nonneg {m : ℝ} (hm : 0 ≤ m) (g : D.H) :
    0 ≤ streamMassiveEnergy D m g := by
  unfold streamMassiveEnergy
  positivity

lemma two_hEnergy_half_mass (m : ℝ) (g : D.H) :
    2 * D.dissipativeSkewPair.hEnergy (m / 2) g = streamMassiveEnergy D m g := by
  rw [D.dissipativeSkewPair_hEnergy, streamMassiveEnergy, D.faceMap_norm_sq]
  ring

lemma hEnergy_half_mass_face_lower {m : ℝ} (hm : 0 < m) (g : D.H) :
    (1 / 2 : ℝ) * ‖D.faceMap g‖ ^ 2 ≤ D.dissipativeSkewPair.hEnergy (m / 2) g := by
  have h := two_hEnergy_half_mass D m g
  have hm0 : 0 ≤ m * ‖g‖ ^ 2 := mul_nonneg hm.le (sq_nonneg _)
  unfold streamMassiveEnergy at h
  nlinarith [sq_nonneg ‖D.faceMap g‖]

lemma streamMassiveLaplace_eq_two_H (m : ℝ) :
    streamMassiveLaplace D m = (2 : ℂ) • D.dissipativeSkewPair.H (m / 2) := by
  unfold streamMassiveLaplace Analysis.DissipativeSkewPair.H
  rw [D.faceMap_adjoint_comp_eq_neg_two_symmetricPart]
  rw [show D.dissipativeSkewPair.S = D.symmetricPart from rfl,
    show ((m / 2 : ℝ) : ℂ) = (m : ℂ) / 2 by push_cast; rfl]
  module

/-- The bounded inverse of the literal massive operator. -/
noncomputable def streamMassiveInverse {m : ℝ} (hm : 0 < m) : D.H →L[ℂ] D.H :=
  (2 : ℂ)⁻¹ • (D.dissipativeSkewPair.hEquiv (half_pos hm)).symm.toContinuousLinearMap

lemma streamMassiveInverse_spec {m : ℝ} (hm : 0 < m) (F : D.H) :
    streamMassiveLaplace D m (streamMassiveInverse D hm F) = F := by
  rw [streamMassiveLaplace_eq_two_H]
  simp only [streamMassiveInverse, smul_apply, map_smul, smul_smul,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rw [D.dissipativeSkewPair.H_apply_inverse]
  norm_num

/-- `re <F,L_m⁻¹F>`, the squared dual massive norm. -/
def streamDualEnergy {m : ℝ} (hm : 0 < m) (F : D.H) : ℝ :=
  re ⟪F, streamMassiveInverse D hm F⟫_ℂ

lemma hMinusEnergy_eq_two_streamDualEnergy {m : ℝ} (hm : 0 < m) (F : D.H) :
    D.dissipativeSkewPair.hMinusEnergy (half_pos hm) F =
      2 * streamDualEnergy D hm F := by
  unfold Analysis.DissipativeSkewPair.hMinusEnergy streamDualEnergy streamMassiveInverse
  simp only [smul_apply]
  rw [inner_smul_right]
  norm_num
  ring

lemma streamDualEnergy_nonneg {m : ℝ} (hm : 0 < m) (F : D.H) :
    0 ≤ streamDualEnergy D hm F := by
  have h := D.dissipativeSkewPair.hMinusEnergy_nonneg (half_pos hm) F
  rw [hMinusEnergy_eq_two_streamDualEnergy D hm F] at h
  linarith

/-- The dual norm, defined by its genuine positive quadratic form. -/
noncomputable def streamDualNorm {m : ℝ} (hm : 0 < m) (F : D.H) : ℝ :=
  Real.sqrt (streamDualEnergy D hm F)

/-- Optimizer-free dual estimate from the standard weak `L²`-gradient bound. -/
theorem streamDualEnergy_le_of_face_weak {m : ℝ} (hm : 0 < m) (F : D.H)
    {K : ℝ} (hK : 0 ≤ K)
    (hweak : ∀ g : D.H, |re ⟪F, g⟫_ℂ| ≤ K * ‖D.faceMap g‖) :
    streamDualEnergy D hm F ≤ K ^ 2 := by
  let P := D.dissipativeSkewPair
  let x : D.H := (P.hEquiv (half_pos hm)).symm F
  have hobj : P.hDualObjective (m / 2) F x = P.hMinusEnergy (half_pos hm) F :=
    P.hDualObjective_inverse (half_pos hm) F
  have hrel : P.hMinusEnergy (half_pos hm) F = 2 * streamDualEnergy D hm F :=
    hMinusEnergy_eq_two_streamDualEnergy D hm F
  rw [hrel] at hobj
  have hw := hweak x
  have hwre : re ⟪F, x⟫_ℂ ≤ K * ‖D.faceMap x‖ := (le_abs_self _).trans hw
  have hE := hEnergy_half_mass_face_lower D hm x
  have hE0 : 0 ≤ P.hEnergy (m / 2) x := P.hEnergy_nonneg (half_pos hm).le x
  unfold Analysis.DissipativeSkewPair.hDualObjective at hobj
  change 2 * re ⟪F, x⟫_ℂ - P.hEnergy (m / 2) x = 2 * streamDualEnergy D hm F at hobj
  nlinarith [sq_nonneg (‖D.faceMap x‖ - 2 * K)]

/-- `eq:flx1` in dual-energy form. -/
theorem streamDualEnergy_streamOperator_first (ψ : StreamBoundedFace D)
    {m : ℝ} (hm : 0 < m) (u : Lp ℂ 4 D.π) :
    streamDualEnergy D hm (streamOperator D ψ (fourToTwo D u)) ≤
      (16 * ‖ψ.toLp 4‖ * streamGradientNorm D 4 u) ^ 2 := by
  apply streamDualEnergy_le_of_face_weak D hm _
    (by have hgrad := streamGradientNorm_nonneg D 4 u; positivity)
  intro g
  rw [inner_re_symm]
  have h := abs_re_inner_streamOperator_le_first D ψ u g
  simpa only [mul_assoc] using h

/-- `eq:flx2` in dual-energy form. -/
theorem streamDualEnergy_streamOperator_second (ψ : StreamBoundedFace D)
    {m : ℝ} (hm : 0 < m) (u : Lp ℂ 4 D.π) :
    streamDualEnergy D hm (streamOperator D ψ (fourToTwo D u)) ≤
      (16 * Real.sqrt 2 * streamDFaceNorm D ψ * ‖u‖) ^ 2 := by
  apply streamDualEnergy_le_of_face_weak D hm _
    (by have hdψ := streamDFaceNorm_nonneg D ψ; positivity)
  intro g
  rw [inner_re_symm]
  have h := abs_re_inner_streamOperator_le_second D ψ u g
  simpa only [mul_assoc] using h

/-- `eq:flx1`: the massive dual norm is controlled by `‖ψ‖₄ ‖Du‖₄`. -/
theorem flx1 (ψ : StreamBoundedFace D) {m : ℝ} (hm : 0 < m) (u : Lp ℂ 4 D.π) :
    streamDualNorm D hm (streamOperator D ψ (fourToTwo D u)) ≤
      16 * ‖ψ.toLp 4‖ * streamGradientNorm D 4 u := by
  unfold streamDualNorm
  calc
    _ ≤ Real.sqrt ((16 * ‖ψ.toLp 4‖ * streamGradientNorm D 4 u) ^ 2) :=
      Real.sqrt_le_sqrt (streamDualEnergy_streamOperator_first D ψ hm u)
    _ = _ := Real.sqrt_sq (by
      have hgrad := streamGradientNorm_nonneg D 4 u
      positivity)

/-- `eq:flx1` with the manuscript's arbitrary real gauge `c`. -/
theorem flx1_centered (ψ : StreamBoundedFace D) (c : ℝ) {m : ℝ} (hm : 0 < m)
    (u : Lp ℂ 4 D.π) :
    streamDualNorm D hm (streamOperator D ψ (fourToTwo D u)) ≤
      16 * ‖(ψ.shift (-c)).toLp 4‖ * streamGradientNorm D 4 u := by
  rw [← streamOperator_shift D ψ (-c)]
  exact flx1 D (ψ.shift (-c)) hm u

/-- `eq:flx2`: the massive dual norm is controlled by `‖dψ‖₄ ‖u‖₄`. -/
theorem flx2 (ψ : StreamBoundedFace D) {m : ℝ} (hm : 0 < m) (u : Lp ℂ 4 D.π) :
    streamDualNorm D hm (streamOperator D ψ (fourToTwo D u)) ≤
      16 * Real.sqrt 2 * streamDFaceNorm D ψ * ‖u‖ := by
  unfold streamDualNorm
  calc
    _ ≤ Real.sqrt ((16 * Real.sqrt 2 * streamDFaceNorm D ψ * ‖u‖) ^ 2) :=
      Real.sqrt_le_sqrt (streamDualEnergy_streamOperator_second D ψ hm u)
    _ = _ := Real.sqrt_sq (by
      have hdψ := streamDFaceNorm_nonneg D ψ
      positivity)

#print axioms inner_streamOperator
#print axioms streamOperator_skewAdjoint
#print axioms streamOperator_shift
#print axioms streamOperator_eq_increments
#print axioms abs_re_inner_streamOperator_le_first
#print axioms abs_re_inner_streamOperator_le_second
#print axioms streamMassiveInverse_spec
#print axioms streamDualEnergy_le_of_face_weak
#print axioms flx1
#print axioms flx1_centered
#print axioms flx2

end
end SquareIce.InfiniteVolume.StationaryModel.StreamEstimates


namespace SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
noncomputable section
variable (D : StationaryModel)

open scoped ComplexOrder

local instance streamFactOneLeFour₅ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance streamNonUnitalCFC :
    NonUnitalContinuousFunctionalCalculus ℝ (D.H →L[ℂ] D.H) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus

lemma streamMassiveH_isPositive {m : ℝ} (hm : 0 < m) :
    (D.dissipativeSkewPair.H (m / 2)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨D.dissipativeSkewPair.H_selfAdjoint (m / 2), fun x => ?_⟩
  exact D.dissipativeSkewPair.hEnergy_nonneg (half_pos hm).le x

lemma streamMassiveInverse_isPositive {m : ℝ} (hm : 0 < m) :
    (streamMassiveInverse D hm).IsPositive := by
  have hlin : ((D.dissipativeSkewPair.hEquiv (half_pos hm)).toLinearEquiv :
      D.H →ₗ[ℂ] D.H).IsPositive := streamMassiveH_isPositive D hm
  have hinv := LinearMap.IsPositive.toLinearMap_symm hlin
  unfold streamMassiveInverse
  exact hinv.smul_of_nonneg (by positivity : (0 : ℂ) ≤ (2 : ℂ)⁻¹)

lemma streamMassiveInverse_nonneg {m : ℝ} (hm : 0 < m) :
    0 ≤ streamMassiveInverse D hm :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).2 (streamMassiveInverse_isPositive D hm)

/-- The genuine positive square root of `L_m⁻¹`, by continuous functional calculus. -/
noncomputable def streamMassiveSqrtInverse {m : ℝ} (hm : 0 < m) : D.H →L[ℂ] D.H :=
  CFC.sqrt (streamMassiveInverse D hm)

lemma streamMassiveSqrtInverse_adjoint {m : ℝ} (hm : 0 < m) :
    (streamMassiveSqrtInverse D hm)† = streamMassiveSqrtInverse D hm :=
  (CFC.sqrt_nonneg (streamMassiveInverse D hm)).isSelfAdjoint.star_eq

lemma streamMassiveSqrtInverse_sq {m : ℝ} (hm : 0 < m) :
    (streamMassiveSqrtInverse D hm).comp (streamMassiveSqrtInverse D hm) =
      streamMassiveInverse D hm := by
  exact CFC.sqrt_mul_sqrt_self _ (streamMassiveInverse_nonneg D hm)

/-- Exact Hilbert-norm identity for the functional-calculus inverse square root. -/
theorem norm_streamMassiveSqrtInverse_sq {m : ℝ} (hm : 0 < m) (F : D.H) :
    ‖streamMassiveSqrtInverse D hm F‖ ^ 2 = streamDualEnergy D hm F := by
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right,
    streamMassiveSqrtInverse_adjoint, streamMassiveSqrtInverse_sq]
  rfl

/-- The dual norm is the literal norm of the positive inverse square root. -/
theorem streamDualNorm_eq_streamMassiveSqrtInverse_norm {m : ℝ} (hm : 0 < m) (F : D.H) :
    streamDualNorm D hm F = ‖streamMassiveSqrtInverse D hm F‖ := by
  unfold streamDualNorm
  rw [← norm_streamMassiveSqrtInverse_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Literal functional-calculus form of `eq:flx1`. -/
theorem flx1_inverseSqrt (ψ : StreamBoundedFace D) {m : ℝ} (hm : 0 < m)
    (u : Lp ℂ 4 D.π) :
    ‖streamMassiveSqrtInverse D hm (streamOperator D ψ (fourToTwo D u))‖ ≤
      16 * ‖ψ.toLp 4‖ * streamGradientNorm D 4 u := by
  rw [← streamDualNorm_eq_streamMassiveSqrtInverse_norm]
  exact flx1 D ψ hm u

/-- Literal centered functional-calculus form of `eq:flx1`. -/
theorem flx1_centered_inverseSqrt (ψ : StreamBoundedFace D) (c : ℝ) {m : ℝ}
    (hm : 0 < m) (u : Lp ℂ 4 D.π) :
    ‖streamMassiveSqrtInverse D hm (streamOperator D ψ (fourToTwo D u))‖ ≤
      16 * ‖(ψ.shift (-c)).toLp 4‖ * streamGradientNorm D 4 u := by
  rw [← streamDualNorm_eq_streamMassiveSqrtInverse_norm]
  exact flx1_centered D ψ c hm u

/-- Literal functional-calculus form of `eq:flx2`. -/
theorem flx2_inverseSqrt (ψ : StreamBoundedFace D) {m : ℝ} (hm : 0 < m)
    (u : Lp ℂ 4 D.π) :
    ‖streamMassiveSqrtInverse D hm (streamOperator D ψ (fourToTwo D u))‖ ≤
      16 * Real.sqrt 2 * streamDFaceNorm D ψ * ‖u‖ := by
  rw [← streamDualNorm_eq_streamMassiveSqrtInverse_norm]
  exact flx2 D ψ hm u

#print axioms streamMassiveInverse_isPositive
#print axioms streamMassiveSqrtInverse_sq
#print axioms norm_streamMassiveSqrtInverse_sq
#print axioms streamDualNorm_eq_streamMassiveSqrtInverse_norm
#print axioms flx1_inverseSqrt
#print axioms flx1_centered_inverseSqrt
#print axioms flx2_inverseSqrt

end
end SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
