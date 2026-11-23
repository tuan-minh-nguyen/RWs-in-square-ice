import SquareIce.InfiniteVolume.GreenKubo
import SquareIce.Analysis.MassiveResponseComparison

/-!
# Dissipative/skew decomposition of the actual full-plane generator

For an arbitrary supplied `StationaryModel`, this module constructs the
Hilbert-space adjoint of the actual square-ice environment generator and its
explicit symmetric and skew parts.  The ice rule is used only in the algebraic
simplification of the adjoint.  No stationary law is constructed and no
finite-volume limit is invoked.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce
namespace InfiniteVolume
namespace StationaryModel

noncomputable section

variable (D : StationaryModel)

/-- Translation on observables is a group action on the Hilbert space. -/
@[simp] lemma translateL_zero (v : D.H) : D.translateL 0 v = v := by
  apply Lp.ext
  filter_upwards [D.coeFn_translateL 0 v] with ω hω
  simpa using hω

lemma translateL_apply_translateL (z w : Lattice) (v : D.H) :
    D.translateL z (D.translateL w v) = D.translateL (z + w) v := by
  apply Lp.ext
  filter_upwards [D.coeFn_translateL z (D.translateL w v),
    D.ae_translate z (D.coeFn_translateL w v),
    D.coeFn_translateL (z + w) v] with ω hz hw hzw
  rw [hz, hw, hzw, translate_translate, add_comm w z]

@[simp] lemma translateL_apply_neg (z : Lattice) (v : D.H) :
    D.translateL z (D.translateL (-z) v) = v := by
  rw [translateL_apply_translateL, add_neg_cancel, translateL_zero]

@[simp] lemma translateL_neg_apply (z : Lattice) (v : D.H) :
    D.translateL (-z) (D.translateL z v) = v := by
  rw [translateL_apply_translateL, neg_add_cancel, translateL_zero]

lemma translateL_surjective (z : Lattice) :
    Function.Surjective (D.translateL z) := by
  intro v
  exact ⟨D.translateL (-z) v, D.translateL_apply_neg z v⟩

/-- Spatial translation as a unitary equivalence. -/
noncomputable def translateUnitary (z : Lattice) : D.H ≃ₗᵢ[ℂ] D.H :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ (translate z) (D.stationary z))
    (D.translateL_surjective z)

@[simp] lemma adjoint_translateL (z : Lattice) :
    (D.translateL z)† = D.translateL (-z) := by
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg (fun T : D.H →L[ℂ] D.H => T v)
    (D.translateUnitary z).adjoint_eq_symm
  have hsymm : (D.translateUnitary z).symm v = D.translateL (-z) v := by
    apply (D.translateUnitary z).injective
    rw [(D.translateUnitary z).apply_symm_apply]
    symm
    change D.translateL z (D.translateL (-z) v) = v
    exact D.translateL_apply_neg z v
  change ((D.translateL z)†) v = D.translateL (-z) v
  rw [← hsymm]
  change ((D.translateL z)†) v = (D.translateUnitary z).symm v at h
  exact h

/-- A multiplier with a real-valued representative is self-adjoint. -/
lemma mulL_selfAdjoint (a : Lp ℂ ∞ D.π)
    (ha : ∀ᵐ ω ∂D.π, starRingEnd ℂ (a ω) = a ω) :
    IsSelfAdjoint (D.mulL a) := by
  rw [IsSelfAdjoint]
  change (D.mulL a)† = D.mulL a
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [(D.mulL a).adjoint_inner_right]
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.coeFn_mulL a u, D.coeFn_mulL a v, ha] with ω hu hv haω
  simp only [RCLike.inner_apply, hu, hv, map_mul, haω]
  ring

lemma forwardMultiplier_selfAdjoint (i : Axis) :
    IsSelfAdjoint (D.mulL (D.forwardMultiplier i)) := by
  apply D.mulL_selfAdjoint
  filter_upwards [D.coeFn_boundedLp ∞ (measurable_forwardRate i) 1
    (norm_forwardRate i)] with ω hω
  rw [show D.forwardMultiplier i ω = forwardRate i ω from hω]
  unfold forwardRate
  rw [map_div₀, map_add, Complex.conj_ofNat, map_intCast]
  simp

lemma backwardMultiplier_selfAdjoint (i : Axis) :
    IsSelfAdjoint (D.mulL (D.backwardMultiplier i)) := by
  apply D.mulL_selfAdjoint
  filter_upwards [D.coeFn_boundedLp ∞ (measurable_backwardRate i) 1
    (norm_backwardRate i)] with ω hω
  rw [show D.backwardMultiplier i ω = backwardRate i ω from hω]
  unfold backwardRate
  rw [map_div₀, map_sub, Complex.conj_ofNat, map_intCast]
  simp

/-- The adjoint of the actual forward jump, before collecting its diagonal
terms with the ice rule. -/
noncomputable def adjointB (i : Axis) : D.H →L[ℂ] D.H :=
  (D.translateL (-step i)).comp (D.mulL (D.forwardMultiplier i))

/-- The adjoint of the actual backward jump, before collecting its diagonal
terms with the ice rule. -/
noncomputable def adjointC (i : Axis) : D.H →L[ℂ] D.H :=
  (D.translateL (step i)).comp (D.mulL (D.backwardMultiplier i))

/-- The literal adjoint generator, with uncompensated diagonal terms. -/
noncomputable def Gadjoint : D.H →L[ℂ] D.H :=
  ∑ i : Axis,
    ((D.adjointB i - D.mulL (D.forwardMultiplier i)) +
      (D.adjointC i - D.mulL (D.backwardMultiplier i)))

lemma adjoint_B (i : Axis) : (D.B i)† = D.adjointB i := by
  rw [B, ContinuousLinearMap.adjoint_comp, D.adjoint_translateL,
    (D.forwardMultiplier_selfAdjoint i).adjoint_eq]
  rfl

lemma adjoint_C (i : Axis) : (D.C i)† = D.adjointC i := by
  rw [C, ContinuousLinearMap.adjoint_comp, D.adjoint_translateL,
    (D.backwardMultiplier_selfAdjoint i).adjoint_eq]
  simp only [neg_neg]
  rfl

/-- The bounded operator `Gadjoint` is exactly the Hilbert-space adjoint of
`D.G`; this is an operator equality, not merely a formal pairing identity. -/
lemma adjoint_G : (D.G)† = D.Gadjoint := by
  unfold G Gadjoint
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add, map_sub, map_sub, D.adjoint_B, D.adjoint_C,
    (D.forwardMultiplier_selfAdjoint i).adjoint_eq,
    (D.backwardMultiplier_selfAdjoint i).adjoint_eq]

lemma coeFn_adjointB (i : Axis) (v : D.H) :
    D.adjointB i v =ᵐ[D.π] fun ω =>
      forwardRate i (translate (-step i) ω) * v (translate (-step i) ω) := by
  filter_upwards [D.coeFn_translateL (-step i) (D.mulL (D.forwardMultiplier i) v),
    D.ae_translate (-step i) (D.coeFn_forwardMultiplier i v)] with ω htrans hmul
  change (D.translateL (-step i) (D.mulL (D.forwardMultiplier i) v)) ω = _
  rw [htrans, hmul]

lemma coeFn_adjointC (i : Axis) (v : D.H) :
    D.adjointC i v =ᵐ[D.π] fun ω =>
      backwardRate i (translate (step i) ω) * v (translate (step i) ω) := by
  filter_upwards [D.coeFn_translateL (step i) (D.mulL (D.backwardMultiplier i) v),
    D.ae_translate (step i) (D.coeFn_backwardMultiplier i v)] with ω htrans hmul
  change (D.translateL (step i) (D.mulL (D.backwardMultiplier i) v)) ω = _
  rw [htrans, hmul]

lemma coeFn_Gadjoint_coordinate (i : Axis) (v : D.H) :
    (((D.adjointB i - D.mulL (D.forwardMultiplier i)) +
      (D.adjointC i - D.mulL (D.backwardMultiplier i))) v : D.H) =ᵐ[D.π] fun ω =>
      (forwardRate i (translate (-step i) ω) * v (translate (-step i) ω) -
          forwardRate i ω * v ω) +
        (backwardRate i (translate (step i) ω) * v (translate (step i) ω) -
          backwardRate i ω * v ω) := by
  filter_upwards [
    Lp.coeFn_add
      ((D.adjointB i - D.mulL (D.forwardMultiplier i)) v)
      ((D.adjointC i - D.mulL (D.backwardMultiplier i)) v),
    Lp.coeFn_sub (D.adjointB i v) (D.mulL (D.forwardMultiplier i) v),
    Lp.coeFn_sub (D.adjointC i v) (D.mulL (D.backwardMultiplier i) v),
    D.coeFn_adjointB i v, D.coeFn_forwardMultiplier i v,
    D.coeFn_adjointC i v, D.coeFn_backwardMultiplier i v]
      with ω hadd hfsub hcsub hb hf hc hbw
  change (((D.adjointB i - D.mulL (D.forwardMultiplier i)) v +
    (D.adjointC i - D.mulL (D.backwardMultiplier i)) v : D.H) ω) = _
  rw [hadd]
  simp only [Pi.add_apply, sub_apply]
  rw [hfsub, hcsub]
  simp only [Pi.sub_apply]
  rw [hb, hf, hc, hbw]

/-- Pointwise action of the literal adjoint generator. -/
lemma coeFn_Gadjoint (v : D.H) : D.Gadjoint v =ᵐ[D.π] fun ω =>
    ∑ i : Axis,
      ((forwardRate i (translate (-step i) ω) * v (translate (-step i) ω) -
          forwardRate i ω * v ω) +
        (backwardRate i (translate (step i) ω) * v (translate (step i) ω) -
          backwardRate i ω * v ω)) := by
  unfold Gadjoint
  rw [Fin.sum_univ_two]
  simp only [add_apply]
  filter_upwards [Lp.coeFn_add
      (((D.adjointB 0 - D.mulL (D.forwardMultiplier 0)) +
        (D.adjointC 0 - D.mulL (D.backwardMultiplier 0))) v)
      (((D.adjointB 1 - D.mulL (D.forwardMultiplier 1)) +
        (D.adjointC 1 - D.mulL (D.backwardMultiplier 1))) v),
    D.coeFn_Gadjoint_coordinate 0 v, D.coeFn_Gadjoint_coordinate 1 v]
      with ω hadd hzero hone
  change (((((D.adjointB 0 - D.mulL (D.forwardMultiplier 0)) +
        (D.adjointC 0 - D.mulL (D.backwardMultiplier 0))) v) +
      (((D.adjointB 1 - D.mulL (D.forwardMultiplier 1)) +
        (D.adjointC 1 - D.mulL (D.backwardMultiplier 1))) v) : D.H) ω) = _
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hzero, hone, Fin.sum_univ_two]

/-- The symmetric part `(G + G*)/2` of the actual generator. -/
noncomputable def symmetricPart : D.H →L[ℂ] D.H :=
  (2 : ℂ)⁻¹ • (D.G + D.Gadjoint)

/-- The skew part `(G - G*)/2` of the actual generator. -/
noncomputable def skewPart : D.H →L[ℂ] D.H :=
  (2 : ℂ)⁻¹ • (D.G - D.Gadjoint)

/-- The explicit nearest-neighbor symmetric generator in `eq:def.S`. -/
noncomputable def explicitSymmetric : D.H →L[ℂ] D.H :=
  (2 : ℂ)⁻¹ • ∑ i : Axis,
    (D.translateL (step i) + D.translateL (-step i) -
      (2 : ℂ) • ContinuousLinearMap.id ℂ D.H)

@[simp] lemma symmetricPart_add_skewPart :
    D.symmetricPart + D.skewPart = D.G := by
  unfold symmetricPart skewPart
  module

@[simp] lemma adjoint_Gadjoint : (D.Gadjoint)† = D.G := by
  rw [← D.adjoint_G, ContinuousLinearMap.adjoint_adjoint]

lemma isSelfAdjoint_symmetricPart : IsSelfAdjoint D.symmetricPart := by
  rw [IsSelfAdjoint]
  change D.symmetricPart† = D.symmetricPart
  simp only [symmetricPart, map_smulₛₗ _, map_add, D.adjoint_G,
    D.adjoint_Gadjoint, map_inv₀, Complex.conj_ofNat, starRingEnd_apply,
    star_ofNat]
  module

lemma skewAdjoint_skewPart : D.skewPart† = -D.skewPart := by
  simp only [skewPart, map_smulₛₗ _, map_sub, D.adjoint_G, D.adjoint_Gadjoint,
    map_inv₀, Complex.conj_ofNat, starRingEnd_apply, map_neg, star_ofNat]
  module

lemma coeFn_axisSymmetric (z : Lattice) (v : D.H) :
    (((D.translateL z + D.translateL (-z) -
      (2 : ℂ) • ContinuousLinearMap.id ℂ D.H) v : D.H)) =ᵐ[D.π] fun ω =>
        v (translate z ω) + v (translate (-z) ω) - (2 : ℂ) * v ω := by
  filter_upwards [
    Lp.coeFn_sub ((D.translateL z + D.translateL (-z)) v)
      (((2 : ℂ) • ContinuousLinearMap.id ℂ D.H) v),
    Lp.coeFn_add (D.translateL z v) (D.translateL (-z) v),
    D.coeFn_translateL z v, D.coeFn_translateL (-z) v,
    Lp.coeFn_smul (2 : ℂ) v] with ω hsub hadd hz hnz htwo
  change (((D.translateL z + D.translateL (-z)) v -
    ((2 : ℂ) • ContinuousLinearMap.id ℂ D.H) v : D.H) ω) = _
  rw [hsub]
  simp only [Pi.sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply]
  rw [hadd, htwo]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hz, hnz]

lemma coeFn_explicitSymmetric (v : D.H) : D.explicitSymmetric v =ᵐ[D.π] fun ω =>
    (2 : ℂ)⁻¹ * ∑ i : Axis,
      (v (translate (step i) ω) + v (translate (-step i) ω) - (2 : ℂ) * v ω) := by
  unfold explicitSymmetric
  rw [Fin.sum_univ_two]
  filter_upwards [
    Lp.coeFn_smul (2 : ℂ)⁻¹
      (((D.translateL (step 0) + D.translateL (-step 0) -
        (2 : ℂ) • ContinuousLinearMap.id ℂ D.H) v) +
       ((D.translateL (step 1) + D.translateL (-step 1) -
        (2 : ℂ) • ContinuousLinearMap.id ℂ D.H) v)),
    Lp.coeFn_add
      ((D.translateL (step 0) + D.translateL (-step 0) -
        (2 : ℂ) • ContinuousLinearMap.id ℂ D.H) v)
      ((D.translateL (step 1) + D.translateL (-step 1) -
        (2 : ℂ) • ContinuousLinearMap.id ℂ D.H) v),
    D.coeFn_axisSymmetric (step 0) v, D.coeFn_axisSymmetric (step 1) v]
      with ω hsmul hadd hzero hone
  change (((2 : ℂ)⁻¹ •
    (((D.translateL (step 0) + D.translateL (-step 0) -
      (2 : ℂ) • ContinuousLinearMap.id ℂ D.H) v) +
     ((D.translateL (step 1) + D.translateL (-step 1) -
      (2 : ℂ) • ContinuousLinearMap.id ℂ D.H) v)) : D.H) ω) = _
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hzero, hone, Fin.sum_univ_two]

/-- `eq:def.S`: the symmetric part of the actual generator is the explicit
nearest-neighbor Laplacian. -/
lemma symmetricPart_eq_explicit (v : D.H) :
    D.symmetricPart v = D.explicitSymmetric v := by
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_smul (2 : ℂ)⁻¹ (D.G v + D.Gadjoint v),
    Lp.coeFn_add (D.G v) (D.Gadjoint v), D.coeFn_G v, D.coeFn_Gadjoint v,
    D.coeFn_explicitSymmetric v] with ω hsmul hadd hG hGa hS
  change (((2 : ℂ)⁻¹ • (D.G v + D.Gadjoint v) : D.H) ω) = D.explicitSymmetric v ω
  rw [hS, hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hG, hGa]
  simp only [Fin.sum_univ_two, forwardRate, backwardRate, arrow_translate,
    zero_add, neg_add_cancel, add_neg_cancel]
  have h := sum_arrowDivergence ω
  simp only [Fin.sum_univ_two] at h
  linear_combination (v ω * h) / 2

end
end StationaryModel
end InfiniteVolume
end SquareIce
