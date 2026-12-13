import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2

set_option maxHeartbeats 800000

/-!
# Exact finite-dimensional cell duality

This file formalizes the linear-algebra part of `(celmin)`, `(celfree)`, and
`(celj)`. The edge space is a genuine finite-dimensional real inner-product
space. The small geometric interface needed from the rectangular grid is
recorded explicitly: constants and means are adjoint, the two zero-mean
variation spaces are the stated orthocomplements, and constants have the
expected mean and gradient memberships. No boundary or stream estimate is
assumed.
-/

namespace SquareIce
namespace FiniteCell

noncomputable section

open scoped BigOperators InnerProductSpace

/-- The `L²` direct sum, rather than the default sup-norm product. -/
abbrev PairSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  WithLp 2 (E × E)

/-- Package two fields in the `L²` direct sum. -/
def pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F J : E) : PairSpace E := WithLp.toLp 2 (F, J)

@[simp] lemma pair_fst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F J : E) : (WithLp.ofLp (pair F J)).1 = F := rfl

@[simp] lemma pair_snd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F J : E) : (WithLp.ofLp (pair F J)).2 = J := rfl

@[simp] lemma withLp_fst_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F J : E) : WithLp.fst (pair F J) = F := rfl

@[simp] lemma withLp_snd_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F J : E) : WithLp.snd (pair F J) = J := rfl

@[simp] lemma inner_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F J f j : E) :
    inner ℝ (pair F J) (pair f j) = inner ℝ F f + inner ℝ J j := rfl

@[simp] lemma inner_pair_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F J : E) (x : PairSpace E) :
    inner ℝ (pair F J) x =
      inner ℝ F (WithLp.ofLp x).1 + inner ℝ J (WithLp.ofLp x).2 := rfl

@[simp] lemma inner_pair_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PairSpace E) (F J : E) :
    inner ℝ x (pair F J) =
      inner ℝ (WithLp.ofLp x).1 F + inner ℝ (WithLp.ofLp x).2 J := rfl

@[simp] lemma norm_pair_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F J : E) :
    ‖pair F J‖ ^ 2 = ‖F‖ ^ 2 + ‖J‖ ^ 2 := by
  exact WithLp.prod_norm_sq_eq_of_L2 (pair F J)

/-- Product of two edge subspaces in the `L²` pair space. -/
def pairSubspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U S : Submodule ℝ E) : Submodule ℝ (PairSpace E) where
  carrier := {x | (WithLp.ofLp x).1 ∈ U ∧ (WithLp.ofLp x).2 ∈ S}
  zero_mem' := ⟨U.zero_mem, S.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hxU, hxS⟩ ⟨hyU, hyS⟩
    exact ⟨U.add_mem hxU hyU, S.add_mem hxS hyS⟩
  smul_mem' := by
    rintro c x ⟨hxU, hxS⟩
    exact ⟨U.smul_mem c hxU, S.smul_mem c hxS⟩

@[simp] lemma mem_pairSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U S : Submodule ℝ E} (x : PairSpace E) :
    x ∈ pairSubspace U S ↔ (WithLp.ofLp x).1 ∈ U ∧ (WithLp.ofLp x).2 ∈ S := Iff.rfl

@[simp] lemma pair_mem_pairSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U S : Submodule ℝ E} (F J : E) :
    pair F J ∈ pairSubspace U S ↔ F ∈ U ∧ J ∈ S := Iff.rfl

/-- Orthogonal complements are taken componentwise in the `L²` direct sum. -/
lemma pairSubspace_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U S : Submodule ℝ E) :
    (pairSubspace U S)ᗮ = pairSubspace Uᗮ Sᗮ := by
  ext x
  constructor
  · intro hx
    have hx1 : (WithLp.ofLp x).1 ∈ Uᗮ := by
      intro u hu
      have h := hx (pair u 0) (by simp [hu])
      simpa using h
    have hx2 : (WithLp.ofLp x).2 ∈ Sᗮ := by
      intro j hj
      have h := hx (pair 0 j) (by simp [hj])
      simpa using h
    exact ⟨hx1, hx2⟩
  · rintro ⟨hx1, hx2⟩ y hy
    have hyU : (WithLp.ofLp y).1 ∈ U := hy.1
    have hyS : (WithLp.ofLp y).2 ∈ S := hy.2
    have h1 := hx1 _ hyU
    have h2 := hx2 _ hyS
    change inner ℝ (WithLp.ofLp y).1 (WithLp.ofLp x).1 +
      inner ℝ (WithLp.ofLp y).2 (WithLp.ofLp x).2 = 0
    rw [h1, h2, add_zero]

/-- The orthogonal projection minimizer on an affine subspace, transported by
an arbitrary linear equivalence. Its definition is explicit and therefore
also gives a linear coarse-matrix construction. -/
def transportedMinimizer {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (T : H ≃ₗ[ℝ] G) (V : Submodule ℝ H) (q : H) : H :=
  q - T.symm ((V.map T.toLinearMap).starProjection (T q))

lemma transportedMinimizer_sub_mem {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (T : H ≃ₗ[ℝ] G) (V : Submodule ℝ H) (q : H) :
    q - transportedMinimizer T V q ∈ V := by
  unfold transportedMinimizer
  have hsub : q - (q - T.symm ((V.map T.toLinearMap).starProjection (T q))) =
      T.symm ((V.map T.toLinearMap).starProjection (T q)) := by abel
  rw [hsub]
  obtain ⟨v, hv, heq⟩ := (V.map T.toLinearMap).starProjection_apply_mem (T q)
  rw [← heq]
  simpa using hv

lemma transportedMinimizer_euler {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (T : H ≃ₗ[ℝ] G) (V : Submodule ℝ H) (q : H)
    (v : H) (hv : v ∈ V) :
    inner ℝ (T (transportedMinimizer T V q)) (T v) = 0 := by
  have hmem : T (transportedMinimizer T V q) ∈ (V.map T.toLinearMap)ᗮ := by
    unfold transportedMinimizer
    rw [map_sub, T.apply_symm_apply]
    exact (V.map T.toLinearMap).sub_starProjection_mem_orthogonal (T q)
  rw [real_inner_comm]
  exact hmem (T v) ⟨v, hv, rfl⟩

lemma transportedMinimizer_energy_le {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (T : H ≃ₗ[ℝ] G) (V : Submodule ℝ H) (q : H)
    (v : H) (hv : v ∈ V) :
    ‖T (transportedMinimizer T V q)‖ ^ 2 ≤ ‖T (q + v)‖ ^ 2 := by
  let m := transportedMinimizer T V q
  have hd : q + v - m ∈ V := by
    have hqm : q - m ∈ V := transportedMinimizer_sub_mem T V q
    have heq : q + v - m = (q - m) + v := by abel
    rw [heq]
    exact V.add_mem hqm hv
  have ho := transportedMinimizer_euler T V q (q + v - m) hd
  have heq : q + v = m + (q + v - m) := by abel
  rw [heq, map_add, norm_add_sq_real, ho]
  simp only [mul_zero, add_zero]
  have hn : 0 ≤ ‖T (q + v - m)‖ ^ 2 := sq_nonneg _
  change ‖T m‖ ^ 2 ≤ ‖T m‖ ^ 2 + ‖T (q + v - m)‖ ^ 2
  linarith

lemma transportedMinimizer_unique {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (T : H ≃ₗ[ℝ] G) (V : Submodule ℝ H) (q : H)
    (v : H) (hv : v ∈ V)
    (heq : ‖T (q + v)‖ ^ 2 = ‖T (transportedMinimizer T V q)‖ ^ 2) :
    q + v = transportedMinimizer T V q := by
  let m := transportedMinimizer T V q
  have hd : q + v - m ∈ V := by
    have hqm : q - m ∈ V := transportedMinimizer_sub_mem T V q
    have heq' : q + v - m = (q - m) + v := by abel
    rw [heq']
    exact V.add_mem hqm hv
  have ho := transportedMinimizer_euler T V q (q + v - m) hd
  have heq' : q + v = m + (q + v - m) := by abel
  rw [heq', map_add, norm_add_sq_real, ho] at heq
  simp only [mul_zero, add_zero] at heq
  have hz : ‖T (q + v - m)‖ ^ 2 = 0 := by linarith
  have hz' : T (q + v - m) = 0 := by
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have hz'' : q + v - m = 0 := T.injective (by simpa using hz')
  exact sub_eq_zero.mp hz''

/-- The affine minimizer depends linearly on the constant datum. -/
def transportedMinimizerMap {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (T : H ≃ₗ[ℝ] G) (V : Submodule ℝ H) : H →ₗ[ℝ] H :=
  LinearMap.id - T.symm.toLinearMap.comp
    ((V.map T.toLinearMap).starProjection.toLinearMap.comp T.toLinearMap)

@[simp] lemma transportedMinimizerMap_apply {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (T : H ≃ₗ[ℝ] G) (V : Submodule ℝ H) (q : H) :
    transportedMinimizerMap T V q = transportedMinimizer T V q := rfl

end
end FiniteCell
end SquareIce


namespace SquareIce
namespace FiniteCell
noncomputable section
open scoped BigOperators InnerProductSpace

/-- Extensionality through the two components of an `L²` pair. -/
@[ext] lemma pair_ext {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : PairSpace E}
    (h1 : WithLp.fst x = WithLp.fst y) (h2 : WithLp.snd x = WithLp.snd y) : x = y :=
  (WithLp.ext_iff 2).mpr (Prod.ext h1 h2)

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- The residual `R = ν⁻¹(J-KF)` with the normalization in `(celmin)`. -/
def residual (ν : ℝ) (K : E →ₗ[ℝ] E) (x : PairSpace E) : E :=
  ν⁻¹ • (WithLp.snd x - K (WithLp.fst x))

/-- The cell energy, before dividing by two in `celj`. -/
def streamEnergy (ν : ℝ) (K : E →ₗ[ℝ] E) (x : PairSpace E) : ℝ :=
  ν * ‖WithLp.fst x‖ ^ 2 + ν⁻¹ * ‖WithLp.snd x - K (WithLp.fst x)‖ ^ 2

/-- The residual-space linear equivalence. The square roots make its squared
norm literally equal to `streamEnergy`; this avoids any hidden normalization
in the coarse Gram matrix. -/
def residualTransform (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) :
    PairSpace E ≃ₗ[ℝ] PairSpace E where
  toFun x := pair (Real.sqrt ν • WithLp.fst x)
    (Real.sqrt ν⁻¹ • (WithLp.snd x - K (WithLp.fst x)))
  invFun y := pair ((Real.sqrt ν)⁻¹ • WithLp.fst y)
    (K ((Real.sqrt ν)⁻¹ • WithLp.fst y) + (Real.sqrt ν⁻¹)⁻¹ • WithLp.snd y)
  left_inv x := by
    have hs : Real.sqrt ν ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hν)
    have hsi : Real.sqrt ν⁻¹ ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (inv_pos.mpr hν))
    apply pair_ext
    · simp only [withLp_fst_pair, smul_smul]
      rw [inv_mul_cancel₀ hs, one_smul]
    · simp only [withLp_fst_pair, withLp_snd_pair, smul_smul, map_smul]
      rw [inv_mul_cancel₀ hs, inv_mul_cancel₀ hsi, one_smul, one_smul]
      abel
  right_inv y := by
    have hs : Real.sqrt ν ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hν)
    have hsi : Real.sqrt ν⁻¹ ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (inv_pos.mpr hν))
    apply pair_ext
    · simp only [withLp_fst_pair, smul_smul]
      rw [mul_inv_cancel₀ hs, one_smul]
    · simp only [withLp_fst_pair, withLp_snd_pair, map_smul,
        smul_add, smul_sub, smul_smul]
      rw [mul_inv_cancel₀ hsi, one_smul]
      module
  map_add' x y := by
    apply pair_ext <;> simp [pair, map_add, smul_add]
    module
  map_smul' c x := by
    apply pair_ext <;> simp [pair, map_smul, smul_smul, mul_comm]
    module

omit [FiniteDimensional ℝ E] in
@[simp] lemma residualTransform_apply_fst [FiniteDimensional ℝ E]
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (x : PairSpace E) :
    WithLp.fst (residualTransform ν hν K x) = Real.sqrt ν • WithLp.fst x := rfl

omit [FiniteDimensional ℝ E] in
@[simp] lemma residualTransform_apply_snd [FiniteDimensional ℝ E]
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (x : PairSpace E) :
    WithLp.snd (residualTransform ν hν K x) =
      Real.sqrt ν⁻¹ • (WithLp.snd x - K (WithLp.fst x)) := rfl

omit [FiniteDimensional ℝ E] in
lemma norm_residualTransform_sq [FiniteDimensional ℝ E] (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (x : PairSpace E) :
    ‖residualTransform ν hν K x‖ ^ 2 = streamEnergy ν K x := by
  rw [show residualTransform ν hν K x =
    pair (Real.sqrt ν • WithLp.fst x)
      (Real.sqrt ν⁻¹ • (WithLp.snd x - K (WithLp.fst x))) from rfl]
  rw [norm_pair_sq]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt hν.le, Real.sq_sqrt (inv_nonneg.mpr hν.le)]
  rfl

/-- The self-adjoint block operator whose quadratic form is `streamEnergy`.
This is precisely the block matrix displayed above `(celmin)`. -/
def cellOperator (ν : ℝ) (K : E →ₗ[ℝ] E) : PairSpace E →ₗ[ℝ] PairSpace E where
  toFun x := pair
    (ν • WithLp.fst x - ν⁻¹ • K.adjoint
      (WithLp.snd x - K (WithLp.fst x)))
    (ν⁻¹ • (WithLp.snd x - K (WithLp.fst x)))
  map_add' x y := by
    apply pair_ext <;> simp [map_add, smul_add, sub_eq_add_neg]
    · module
    · module
  map_smul' c x := by
    apply pair_ext <;> simp [map_smul, smul_smul]
    · module
    · module

/-- Exchange of potential and flux, as a linear equivalence. -/
def exchange (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    PairSpace E ≃ₗ[ℝ] PairSpace E where
  toFun x := pair (WithLp.snd x) (WithLp.fst x)
  invFun x := pair (WithLp.snd x) (WithLp.fst x)
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := by apply pair_ext <;> rfl
  map_smul' c x := by apply pair_ext <;> rfl

omit [FiniteDimensional ℝ E] in
@[simp] lemma exchange_apply_fst [FiniteDimensional ℝ E] (x : PairSpace E) :
    WithLp.fst (exchange E x) = WithLp.snd x := rfl
omit [FiniteDimensional ℝ E] in
@[simp] lemma exchange_apply_snd [FiniteDimensional ℝ E] (x : PairSpace E) :
    WithLp.snd (exchange E x) = WithLp.fst x := rfl
omit [FiniteDimensional ℝ E] in
@[simp] lemma exchange_exchange [FiniteDimensional ℝ E]
    (x : PairSpace E) : exchange E (exchange E x) = x := rfl

omit [FiniteDimensional ℝ E] in
@[simp] lemma inner_exchange [FiniteDimensional ℝ E] (x y : PairSpace E) :
    inner ℝ (exchange E x) (exchange E y) = inner ℝ x y := by
  change inner ℝ (WithLp.snd x) (WithLp.snd y) +
    inner ℝ (WithLp.fst x) (WithLp.fst y) =
    inner ℝ (WithLp.fst x) (WithLp.fst y) + inner ℝ (WithLp.snd x) (WithLp.snd y)
  ring

lemma inner_exchange_left (x y : PairSpace E) :
    inner ℝ (exchange E x) y = inner ℝ x (exchange E y) := by
  rw [← inner_exchange x (exchange E y), exchange_exchange]

/-- The transformed energy pairing is the inner product against `cellOperator`. -/
lemma inner_cellOperator (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (x y : PairSpace E) :
    inner ℝ (residualTransform ν hν K x) (residualTransform ν hν K y) =
      inner ℝ x (cellOperator ν K y) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have hsqrt : Real.sqrt ν * Real.sqrt ν = ν := Real.mul_self_sqrt hν.le
  have hsqrti : Real.sqrt ν⁻¹ * Real.sqrt ν⁻¹ = ν⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr hν.le)
  change inner ℝ (Real.sqrt ν • WithLp.fst x) (Real.sqrt ν • WithLp.fst y) +
    inner ℝ (Real.sqrt ν⁻¹ • (WithLp.snd x - K (WithLp.fst x)))
      (Real.sqrt ν⁻¹ • (WithLp.snd y - K (WithLp.fst y))) =
    inner ℝ (WithLp.fst x)
      (ν • WithLp.fst y - ν⁻¹ • K.adjoint (WithLp.snd y - K (WithLp.fst y))) +
    inner ℝ (WithLp.snd x) (ν⁻¹ • (WithLp.snd y - K (WithLp.fst y)))
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, map_sub]
  simp_rw [LinearMap.adjoint_inner_right]
  linear_combination
    (inner ℝ (WithLp.fst x) (WithLp.fst y)) * hsqrt +
      (inner ℝ (WithLp.snd x) (WithLp.snd y) -
        inner ℝ (K (WithLp.fst x)) (WithLp.snd y) -
        inner ℝ (WithLp.snd x) (K (WithLp.fst y)) +
        inner ℝ (K (WithLp.fst x)) (K (WithLp.fst y))) * hsqrti

end
end FiniteCell
end SquareIce


namespace SquareIce
namespace FiniteCell
noncomputable section
open scoped BigOperators InnerProductSpace

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- Skew-adjointness in the real finite-dimensional edge inner product. -/
def SkewAdjoint (K : E →ₗ[ℝ] E) : Prop := K.adjoint = -K

lemma SkewAdjoint.inner_self {K : E →ₗ[ℝ] E} (hK : SkewAdjoint K) (F : E) :
    inner ℝ (K F) F = 0 := by
  have h := LinearMap.adjoint_inner_right K F F
  rw [hK] at h
  simp only [LinearMap.neg_apply, inner_neg_right] at h
  rw [real_inner_comm F (K F)] at h ⊢
  linarith

lemma cellOperator_isSymmetric (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) :
    (cellOperator ν K).IsSymmetric := by
  intro x y
  calc
    inner ℝ (cellOperator ν K x) y = inner ℝ y (cellOperator ν K x) := real_inner_comm _ _
    _ = inner ℝ (residualTransform ν hν K y) (residualTransform ν hν K x) :=
      (inner_cellOperator ν hν K y x).symm
    _ = inner ℝ (residualTransform ν hν K x) (residualTransform ν hν K y) :=
      real_inner_comm _ _
    _ = inner ℝ x (cellOperator ν K y) := inner_cellOperator ν hν K x y

/-- Exact block-inverse identity `A⁻¹ = S A S`, stated without using a
chosen inverse: composing `A S A S` is the identity. -/
lemma cellOperator_exchange_inverse (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (x : PairSpace E) :
    cellOperator ν K (exchange E (cellOperator ν K (exchange E x))) = x := by
  have hν0 : ν ≠ 0 := hν.ne'
  apply pair_ext
  · change ν • (ν⁻¹ • (WithLp.fst x - K (WithLp.snd x))) -
      ν⁻¹ • K.adjoint
        (ν • WithLp.snd x - ν⁻¹ • K.adjoint (WithLp.fst x - K (WithLp.snd x)) -
          K (ν⁻¹ • (WithLp.fst x - K (WithLp.snd x)))) = WithLp.fst x
    rw [hK]
    simp only [LinearMap.neg_apply, map_sub, map_smul, map_neg,
      smul_sub, smul_smul, neg_neg]
    simp only [mul_inv_cancel₀ hν0, inv_mul_cancel₀ hν0, one_smul]
    module
  · change ν⁻¹ • ((ν • WithLp.snd x -
        ν⁻¹ • K.adjoint (WithLp.fst x - K (WithLp.snd x))) -
        K (ν⁻¹ • (WithLp.fst x - K (WithLp.snd x)))) = WithLp.snd x
    rw [hK]
    simp only [LinearMap.neg_apply, map_sub, map_smul, smul_sub, smul_smul]
    simp only [inv_mul_cancel₀ hν0, one_smul]
    module

/-- Constant pairs embedded in the edge pair space. -/
def constantMap (c : D →ₗ[ℝ] E) : PairSpace D →ₗ[ℝ] PairSpace E where
  toFun P := pair (c (WithLp.fst P)) (c (WithLp.snd P))
  map_add' P Q := by apply pair_ext <;> simp
  map_smul' a P := by apply pair_ext <;> simp

/-- Componentwise weighted edge means. -/
def meanMap (m : E →ₗ[ℝ] D) : PairSpace E →ₗ[ℝ] PairSpace D where
  toFun x := pair (m (WithLp.fst x)) (m (WithLp.snd x))
  map_add' x y := by apply pair_ext <;> simp
  map_smul' a x := by apply pair_ext <;> simp

@[simp] lemma constantMap_fst {E D : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    (c : D →ₗ[ℝ] E) (P : PairSpace D) :
    WithLp.fst (constantMap c P) = c (WithLp.fst P) := rfl
@[simp] lemma constantMap_snd {E D : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    (c : D →ₗ[ℝ] E) (P : PairSpace D) :
    WithLp.snd (constantMap c P) = c (WithLp.snd P) := rfl
@[simp] lemma meanMap_fst {E D : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    (m : E →ₗ[ℝ] D) (x : PairSpace E) :
    WithLp.fst (meanMap m x) = m (WithLp.fst x) := rfl
@[simp] lemma meanMap_snd {E D : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    (m : E →ₗ[ℝ] D) (x : PairSpace E) :
    WithLp.snd (meanMap m x) = m (WithLp.snd x) := rfl

/-- Adjointness of constant extension and weighted averaging. This is the only
inner-product compatibility needed for the abstract `Wᗮ` decomposition. -/
lemma constantMap_eq_adjoint_meanMap (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x)) :
    constantMap c = (meanMap m).adjoint := by
  apply (LinearMap.eq_adjoint_iff _ _).2
  intro P x
  change inner ℝ (c (WithLp.fst P)) (WithLp.fst x) +
    inner ℝ (c (WithLp.snd P)) (WithLp.snd x) =
    inner ℝ (WithLp.fst P) (m (WithLp.fst x)) +
    inner ℝ (WithLp.snd P) (m (WithLp.snd x))
  rw [hcm, hcm]

/-- The affine `celfree` variation space at zero datum. -/
def freeVariation (Pot Sol : Submodule ℝ E) (m : E →ₗ[ℝ] D) :
    Submodule ℝ (PairSpace E) := pairSubspace Pot Sol ⊓ (meanMap m).ker

omit [FiniteDimensional ℝ D] in
/-- Generic finite-dimensional orthogonal-complement formula for an
intersection with a kernel. -/
lemma inf_ker_orthogonal [FiniteDimensional ℝ D] (B : Submodule ℝ (PairSpace E)) (m : E →ₗ[ℝ] D) :
    (B ⊓ (meanMap m).ker)ᗮ = Bᗮ ⊔ (meanMap m).kerᗮ := by
  calc
    (B ⊓ (meanMap m).ker)ᗮ =
        (Bᗮᗮ ⊓ (meanMap m).kerᗮᗮ)ᗮ := by
      rw [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal]
    _ = ((Bᗮ ⊔ (meanMap m).kerᗮ)ᗮ)ᗮ := by rw [Submodule.inf_orthogonal]
    _ = Bᗮ ⊔ (meanMap m).kerᗮ := Submodule.orthogonal_orthogonal _

lemma map_exchange_pairSubspace (U S : Submodule ℝ E) :
    (pairSubspace U S).map (exchange E).toLinearMap = pairSubspace S U := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.2, hy.1⟩
  · intro hx
    exact ⟨exchange E x, ⟨hx.2, hx.1⟩, exchange_exchange x⟩

lemma exchange_constantMap {E D : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    (c : D →ₗ[ℝ] E) (P : PairSpace D) :
    exchange E (constantMap c P) = constantMap c (exchange D P) := rfl

lemma map_exchange_constants (c : D →ₗ[ℝ] E) :
    (constantMap c).range.map (exchange E).toLinearMap = (constantMap c).range := by
  ext x
  constructor
  · rintro ⟨y, ⟨P, rfl⟩, rfl⟩
    exact ⟨exchange D P, rfl⟩
  · rintro ⟨P, rfl⟩
    refine ⟨constantMap c (exchange D P), ⟨exchange D P, rfl⟩, ?_⟩
    calc
      (exchange E) (constantMap c (exchange D P)) =
          constantMap c (exchange D (exchange D P)) := exchange_constantMap c _
      _ = constantMap c P := by rw [exchange_exchange]

/-- The exact orthogonal-decomposition identity in the proof of `celdual`:
`Wᗮ = S(C+V)`, with `V = L²_pot,0 × L²_sol,0` and `S = L²_potᗮ`. -/
lemma freeVariation_orthogonal (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (Pot U : Submodule ℝ E) :
    (freeVariation Pot Uᗮ m)ᗮ =
      ((constantMap c).range ⊔ pairSubspace U Potᗮ).map (exchange E).toLinearMap := by
  calc
    (freeVariation Pot Uᗮ m)ᗮ =
        (pairSubspace Pot Uᗮ)ᗮ ⊔ (meanMap m).kerᗮ :=
      inf_ker_orthogonal _ _
    _ = pairSubspace Potᗮ U ⊔ (constantMap c).range := by
      rw [pairSubspace_orthogonal, Submodule.orthogonal_orthogonal,
        LinearMap.orthogonal_ker, ← constantMap_eq_adjoint_meanMap c m hcm]
    _ = ((constantMap c).range ⊔ pairSubspace U Potᗮ).map
        (exchange E).toLinearMap := by
      rw [Submodule.map_sup, map_exchange_constants, map_exchange_pairSubspace]
      exact sup_comm _ _

end
end FiniteCell
end SquareIce


namespace SquareIce
namespace FiniteCell
noncomputable section
open scoped BigOperators InnerProductSpace

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- The unique `(celmin)` minimizer, specialized to the residual transform. -/
def primalMinimizer (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) : PairSpace E :=
  transportedMinimizer (residualTransform ν hν K) (pairSubspace U S) (constantMap c Q)

/-- The linear map from constant data to `(celmin)` minimizers. -/
def primalMinimizerMap (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) : PairSpace D →ₗ[ℝ] PairSpace E :=
  (transportedMinimizerMap (residualTransform ν hν K) (pairSubspace U S)).comp
    (constantMap c)

omit [FiniteDimensional ℝ D] in
@[simp] lemma primalMinimizerMap_apply [FiniteDimensional ℝ D] (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) :
    primalMinimizerMap ν hν K c U S Q = primalMinimizer ν hν K c U S Q := rfl

omit [FiniteDimensional ℝ D] in
lemma constant_sub_primalMinimizer_mem [FiniteDimensional ℝ D] (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) :
    constantMap c Q - primalMinimizer ν hν K c U S Q ∈ pairSubspace U S :=
  transportedMinimizer_sub_mem _ _ _

omit [FiniteDimensional ℝ D] in
lemma primalMinimizer_euler [FiniteDimensional ℝ D] (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D)
    (v : PairSpace E) (hv : v ∈ pairSubspace U S) :
    inner ℝ (residualTransform ν hν K (primalMinimizer ν hν K c U S Q))
      (residualTransform ν hν K v) = 0 :=
  transportedMinimizer_euler _ _ _ _ hv

lemma primalMinimizer_euler_operator (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D)
    (v : PairSpace E) (hv : v ∈ pairSubspace U S) :
    inner ℝ v (cellOperator ν K (primalMinimizer ν hν K c U S Q)) = 0 := by
  rw [← inner_cellOperator ν hν K, real_inner_comm]
  exact primalMinimizer_euler ν hν K c U S Q v hv

omit [FiniteDimensional ℝ D] in
lemma primalMinimizer_energy_le [FiniteDimensional ℝ D] (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D)
    (v : PairSpace E) (hv : v ∈ pairSubspace U S) :
    streamEnergy ν K (primalMinimizer ν hν K c U S Q) ≤
      streamEnergy ν K (constantMap c Q + v) := by
  rw [← norm_residualTransform_sq, ← norm_residualTransform_sq]
  exact transportedMinimizer_energy_le _ _ _ _ hv

/-- The coarse operator on normalized constant data. Its matrix in any
orthonormal datum basis is the paper's `4×4` coarse matrix; no additional
factor of two occurs. -/
def coarseOperator (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) : PairSpace D →ₗ[ℝ] PairSpace D :=
  (primalMinimizerMap ν hν K c U S).adjoint.comp
    ((cellOperator ν K).comp (primalMinimizerMap ν hν K c U S))

lemma coarseOperator_inner (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q Q' : PairSpace D) :
    inner ℝ Q' (coarseOperator ν hν K c U S Q) =
      inner ℝ (primalMinimizer ν hν K c U S Q')
        (cellOperator ν K (primalMinimizer ν hν K c U S Q)) := by
  change inner ℝ Q' ((primalMinimizerMap ν hν K c U S).adjoint
    (cellOperator ν K (primalMinimizerMap ν hν K c U S Q))) = _
  rw [LinearMap.adjoint_inner_right]
  rfl

lemma coarseOperator_energy (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) :
    inner ℝ Q (coarseOperator ν hν K c U S Q) =
      streamEnergy ν K (primalMinimizer ν hν K c U S Q) := by
  rw [coarseOperator_inner ν hν K c U S,
    ← inner_cellOperator ν hν K (primalMinimizer ν hν K c U S Q)
      (primalMinimizer ν hν K c U S Q),
    real_inner_self_eq_norm_sq, norm_residualTransform_sq]

/-- Energies of the `(celmin)` affine class at constant datum `Q`. -/
def primalEnergies (ν : ℝ) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) : Set ℝ :=
  {e | ∃ v : PairSpace E, v ∈ pairSubspace U S ∧
    e = streamEnergy ν K (constantMap c Q + v)}

/-- Full `(celmin)`: the coarse quadratic form is the unique projected
minimum, with the same admissible affine class as the paper. -/
theorem celmin (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) :
    IsLeast (primalEnergies ν K c U S Q)
      (inner ℝ Q (coarseOperator ν hν K c U S Q)) := by
  constructor
  · let X := primalMinimizer ν hν K c U S Q
    have hd := constant_sub_primalMinimizer_mem ν hν K c U S Q
    have hv : X - constantMap c Q ∈ pairSubspace U S := by
      have heq : X - constantMap c Q = -(constantMap c Q - X) := by abel
      rw [heq]
      exact (pairSubspace U S).neg_mem hd
    refine ⟨X - constantMap c Q, hv, ?_⟩
    rw [coarseOperator_energy]
    have heq : constantMap c Q + (X - constantMap c Q) = X := by abel
    rw [heq]
  · rintro e ⟨v, hv, rfl⟩
    rw [coarseOperator_energy]
    exact primalMinimizer_energy_le ν hν K c U S Q v hv

/-- Differentiating in a constant direction only sees the constant, since the
primal Euler equation annihilates every zero-boundary variation. -/
lemma coarseOperator_inner_constant (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q Q' : PairSpace D) :
    inner ℝ Q' (coarseOperator ν hν K c U S Q) =
      inner ℝ (constantMap c Q')
        (cellOperator ν K (primalMinimizer ν hν K c U S Q)) := by
  rw [coarseOperator_inner]
  have hd := constant_sub_primalMinimizer_mem ν hν K c U S Q'
  have he := primalMinimizer_euler_operator ν hν K c U S Q
    (constantMap c Q' - primalMinimizer ν hν K c U S Q') hd
  rw [inner_sub_left] at he
  linarith

lemma meanMap_constantMap {E D : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (hmc : ∀ d, m (c d) = d) (P : PairSpace D) :
    meanMap m (constantMap c P) = P := by
  apply pair_ext <;> simp [hmc]

lemma meanMap_eq_zero_of_mem_zeroVariation {E D : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    (m : E →ₗ[ℝ] D)
    (U S : Submodule ℝ E) (hmU : ∀ u ∈ U, m u = 0) (hmS : ∀ j ∈ S, m j = 0)
    (x : PairSpace E) (hx : x ∈ pairSubspace U S) : meanMap m x = 0 := by
  apply pair_ext
  · exact hmU _ hx.1
  · exact hmS _ hx.2

lemma meanMap_primalMinimizer (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (U S : Submodule ℝ E)
    (hmc : ∀ d, m (c d) = d) (hmU : ∀ u ∈ U, m u = 0)
    (hmS : ∀ j ∈ S, m j = 0) (Q : PairSpace D) :
    meanMap m (primalMinimizer ν hν K c U S Q) = Q := by
  have hd := constant_sub_primalMinimizer_mem ν hν K c U S Q
  have hz := meanMap_eq_zero_of_mem_zeroVariation m U S hmU hmS _ hd
  rw [map_sub, meanMap_constantMap c m hmc, sub_eq_zero] at hz
  exact hz.symm

lemma primalMinimizerMap_injective (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (U S : Submodule ℝ E)
    (hmc : ∀ d, m (c d) = d) (hmU : ∀ u ∈ U, m u = 0)
    (hmS : ∀ j ∈ S, m j = 0) :
    Function.Injective (primalMinimizerMap ν hν K c U S) := by
  intro Q Q' heq
  have hm := congrArg (meanMap m) heq
  simpa only [primalMinimizerMap_apply, meanMap_primalMinimizer ν hν K c m U S
    hmc hmU hmS] using hm

lemma coarseOperator_injective (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (U S : Submodule ℝ E)
    (hmc : ∀ d, m (c d) = d) (hmU : ∀ u ∈ U, m u = 0)
    (hmS : ∀ j ∈ S, m j = 0) :
    Function.Injective (coarseOperator ν hν K c U S) := by
  have hM := primalMinimizerMap_injective ν hν K c m U S hmc hmU hmS
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro Q hQ
  have he : streamEnergy ν K (primalMinimizer ν hν K c U S Q) = 0 := by
    rw [← coarseOperator_energy ν hν K c U S, hQ]
    simp
  have hn : ‖residualTransform ν hν K (primalMinimizer ν hν K c U S Q)‖ ^ 2 = 0 := by
    rw [norm_residualTransform_sq]
    exact he
  have hz : primalMinimizer ν hν K c U S Q = 0 := by
    apply (residualTransform ν hν K).injective
    have hz' : residualTransform ν hν K (primalMinimizer ν hν K c U S Q) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    simpa using hz'
  apply hM
  simp only [map_zero, primalMinimizerMap_apply, hz]

/-- The coarse operator as a linear equivalence. This is the actual matrix
inverse used in `A_* = S A⁻¹ S`. -/
def coarseEquiv (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (U S : Submodule ℝ E)
    (hmc : ∀ d, m (c d) = d) (hmU : ∀ u ∈ U, m u = 0)
    (hmS : ∀ j ∈ S, m j = 0) : PairSpace D ≃ₗ[ℝ] PairSpace D :=
  LinearEquiv.ofBijective (coarseOperator ν hν K c U S)
    ⟨coarseOperator_injective ν hν K c m U S hmc hmU hmS,
      LinearMap.injective_iff_surjective.mp
        (coarseOperator_injective ν hν K c m U S hmc hmU hmS)⟩

@[simp] lemma coarseEquiv_apply (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (U S : Submodule ℝ E)
    (hmc : ∀ d, m (c d) = d) (hmU : ∀ u ∈ U, m u = 0)
    (hmS : ∀ j ∈ S, m j = 0) (Q : PairSpace D) :
    coarseEquiv ν hν K c m U S hmc hmU hmS Q = coarseOperator ν hν K c U S Q := rfl

/-- The dual coarse operator `S A(U)⁻¹ S`. -/
def dualCoarseOperator (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (U S : Submodule ℝ E)
    (hmc : ∀ d, m (c d) = d) (hmU : ∀ u ∈ U, m u = 0)
    (hmS : ∀ j ∈ S, m j = 0) : PairSpace D →ₗ[ℝ] PairSpace D :=
  (exchange D).toLinearMap.comp
    ((coarseEquiv ν hν K c m U S hmc hmU hmS).symm.toLinearMap.comp
      (exchange D).toLinearMap)

end
end FiniteCell
end SquareIce


namespace SquareIce
namespace FiniteCell
noncomputable section
open scoped BigOperators InnerProductSpace

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

@[simp] lemma cellOperator_fst (ν : ℝ) (K : E →ₗ[ℝ] E) (x : PairSpace E) :
    WithLp.fst (cellOperator ν K x) =
      ν • WithLp.fst x - ν⁻¹ • K.adjoint
        (WithLp.snd x - K (WithLp.fst x)) := rfl

@[simp] lemma cellOperator_snd (ν : ℝ) (K : E →ₗ[ℝ] E) (x : PairSpace E) :
    WithLp.snd (cellOperator ν K x) =
      ν⁻¹ • (WithLp.snd x - K (WithLp.fst x)) := rfl

/-- The candidate free minimizer `Y = S A X` in the proof of `celdual`. -/
def dualRepresentative (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) : PairSpace E :=
  exchange E (cellOperator ν K (primalMinimizer ν hν K c U S Q))

lemma dualRepresentative_mem (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) :
    dualRepresentative ν hν K c U S Q ∈ pairSubspace Sᗮ Uᗮ := by
  constructor
  · intro j hj
    have he := primalMinimizer_euler_operator ν hν K c U S Q (pair 0 j)
      (by simp [hj])
    change inner ℝ j (WithLp.ofLp (cellOperator ν K
      (primalMinimizer ν hν K c U S Q))).2 = 0
    simpa only [inner_pair_left, inner_zero_left, zero_add] using he
  · intro u hu
    have he := primalMinimizer_euler_operator ν hν K c U S Q (pair u 0)
      (by simp [hu])
    change inner ℝ u (WithLp.ofLp (cellOperator ν K
      (primalMinimizer ν hν K c U S Q))).1 = 0
    simpa only [inner_pair_left, inner_zero_left, zero_add, add_zero] using he

lemma meanMap_dualRepresentative (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (U S : Submodule ℝ E)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x)) (Q : PairSpace D) :
    meanMap m (dualRepresentative ν hν K c U S Q) =
      exchange D (coarseOperator ν hν K c U S Q) := by
  apply ext_inner_left ℝ
  intro P
  let X := primalMinimizer ν hν K c U S Q
  calc
    inner ℝ P (meanMap m (dualRepresentative ν hν K c U S Q)) =
        inner ℝ (constantMap c P) (exchange E (cellOperator ν K X)) := by
      change inner ℝ P (meanMap m (exchange E (cellOperator ν K X))) = _
      change inner ℝ (WithLp.fst P) (m (WithLp.snd (cellOperator ν K X))) +
        inner ℝ (WithLp.snd P) (m (WithLp.fst (cellOperator ν K X))) =
        inner ℝ (c (WithLp.fst P)) (WithLp.snd (cellOperator ν K X)) +
        inner ℝ (c (WithLp.snd P)) (WithLp.fst (cellOperator ν K X))
      rw [hcm, hcm]
    _ = inner ℝ (exchange E (constantMap c P)) (cellOperator ν K X) :=
      (inner_exchange_left _ _).symm
    _ = inner ℝ (constantMap c (exchange D P)) (cellOperator ν K X) := by
      rw [exchange_constantMap]
    _ = inner ℝ (exchange D P) (coarseOperator ν hν K c U S Q) :=
      (coarseOperator_inner_constant ν hν K c U S Q (exchange D P)).symm
    _ = inner ℝ P (exchange D (coarseOperator ν hν K c U S Q)) :=
      inner_exchange_left _ _

omit [FiniteDimensional ℝ D] in
lemma cellOperator_dualRepresentative [FiniteDimensional ℝ D] (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    (Q : PairSpace D) :
    cellOperator ν K (dualRepresentative ν hν K c U S Q) =
      exchange E (primalMinimizer ν hν K c U S Q) := by
  have h := cellOperator_exchange_inverse ν hν K hK
    (exchange E (primalMinimizer ν hν K c U S Q))
  simpa only [dualRepresentative, exchange_exchange] using h

lemma dualCoarseOperator_exchange_coarseOperator (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (U S : Submodule ℝ E)
    (hmc : ∀ d, m (c d) = d) (hmU : ∀ u ∈ U, m u = 0)
    (hmS : ∀ j ∈ S, m j = 0) (Q : PairSpace D) :
    dualCoarseOperator ν hν K c m U S hmc hmU hmS
      (exchange D (coarseOperator ν hν K c U S Q)) = exchange D Q := by
  change exchange D ((coarseEquiv ν hν K c m U S hmc hmU hmS).symm
    (exchange D (exchange D (coarseOperator ν hν K c U S Q)))) = exchange D Q
  rw [exchange_exchange]
  change exchange D ((coarseEquiv ν hν K c m U S hmc hmU hmS).symm
    (coarseEquiv ν hν K c m U S hmc hmU hmS Q)) = exchange D Q
  rw [LinearEquiv.symm_apply_apply]

lemma dualCoarseOperator_quadratic_on_range (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (U S : Submodule ℝ E)
    (hmc : ∀ d, m (c d) = d) (hmU : ∀ u ∈ U, m u = 0)
    (hmS : ∀ j ∈ S, m j = 0) (Q : PairSpace D) :
    inner ℝ (exchange D (coarseOperator ν hν K c U S Q))
      (dualCoarseOperator ν hν K c m U S hmc hmU hmS
        (exchange D (coarseOperator ν hν K c U S Q))) =
      inner ℝ Q (coarseOperator ν hν K c U S Q) := by
  rw [dualCoarseOperator_exchange_coarseOperator ν hν K c m U S hmc hmU hmS,
    inner_exchange, real_inner_comm]

/-- Energies of the `celfree` admissible class at datum `P`. -/
def freeEnergies (ν : ℝ) (K : E →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (Pot Sol : Submodule ℝ E) (P : PairSpace D) : Set ℝ :=
  {e | ∃ Y : PairSpace E, Y ∈ pairSubspace Pot Sol ∧ meanMap m Y = P ∧
    e = streamEnergy ν K Y}

end
end FiniteCell
end SquareIce


namespace SquareIce
namespace FiniteCell
noncomputable section
open scoped BigOperators InnerProductSpace

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

lemma primalMinimizer_mem_constants_sup_zeroVariation (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) :
    primalMinimizer ν hν K c U S Q ∈ (constantMap c).range ⊔ pairSubspace U S := by
  have hd := constant_sub_primalMinimizer_mem ν hν K c U S Q
  have heq : primalMinimizer ν hν K c U S Q =
      constantMap c Q - (constantMap c Q - primalMinimizer ν hν K c U S Q) := by abel
  rw [heq]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨Q, rfl⟩)
    (Submodule.mem_sup_right hd)

lemma sub_constant_mem_freeVariation (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (Pot U : Submodule ℝ E) (Y : PairSpace E) (P : PairSpace D)
    (hmc : ∀ d, m (c d) = d) (hcPot : ∀ d, c d ∈ Pot) (hcSol : ∀ d, c d ∈ Uᗮ)
    (hY : Y ∈ pairSubspace Pot Uᗮ) (hmean : meanMap m Y = P) :
    Y - constantMap c P ∈ freeVariation Pot Uᗮ m := by
  constructor
  · exact (pairSubspace Pot Uᗮ).sub_mem hY
      (by simp [hcPot, hcSol])
  · change meanMap m (Y - constantMap c P) = 0
    rw [map_sub, hmean, meanMap_constantMap c m hmc, sub_self]

lemma dualRepresentative_energy (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    (Q : PairSpace D) :
    streamEnergy ν K (dualRepresentative ν hν K c U S Q) =
      inner ℝ Q (coarseOperator ν hν K c U S Q) := by
  let X := primalMinimizer ν hν K c U S Q
  let Y := dualRepresentative ν hν K c U S Q
  calc
    streamEnergy ν K Y = ‖residualTransform ν hν K Y‖ ^ 2 :=
      (norm_residualTransform_sq ν hν K Y).symm
    _ = inner ℝ (residualTransform ν hν K Y) (residualTransform ν hν K Y) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ Y (cellOperator ν K Y) := inner_cellOperator ν hν K Y Y
    _ = inner ℝ (exchange E (cellOperator ν K X)) (exchange E X) := by
      change inner ℝ (dualRepresentative ν hν K c U S Q)
        (cellOperator ν K (dualRepresentative ν hν K c U S Q)) = _
      rw [cellOperator_dualRepresentative ν hν K hK c U S Q]
      rfl
    _ = inner ℝ (cellOperator ν K X) X := inner_exchange _ _
    _ = inner ℝ X (cellOperator ν K X) := real_inner_comm _ _
    _ = inner ℝ (residualTransform ν hν K X) (residualTransform ν hν K X) :=
      (inner_cellOperator ν hν K X X).symm
    _ = ‖residualTransform ν hν K X‖ ^ 2 := real_inner_self_eq_norm_sq _
    _ = streamEnergy ν K X := norm_residualTransform_sq ν hν K X
    _ = inner ℝ Q (coarseOperator ν hν K c U S Q) :=
      (coarseOperator_energy ν hν K c U S Q).symm

/-- Minimality of `Y = S A X` in the free mean-constrained class. -/
lemma dualRepresentative_energy_le (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (Pot U : Submodule ℝ E)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (hmc : ∀ d, m (c d) = d) (hcPot : ∀ d, c d ∈ Pot) (hcSol : ∀ d, c d ∈ Uᗮ)
    (Q : PairSpace D) (Z : PairSpace E) (hZ : Z ∈ pairSubspace Pot Uᗮ)
    (hZmean : meanMap m Z = exchange D (coarseOperator ν hν K c U Potᗮ Q)) :
    streamEnergy ν K (dualRepresentative ν hν K c U Potᗮ Q) ≤ streamEnergy ν K Z := by
  let P := exchange D (coarseOperator ν hν K c U Potᗮ Q)
  let Y := dualRepresentative ν hν K c U Potᗮ Q
  have hYmem0 := dualRepresentative_mem ν hν K c U Potᗮ Q
  rw [Submodule.orthogonal_orthogonal] at hYmem0
  have hYmem : Y ∈ pairSubspace Pot Uᗮ := hYmem0
  have hYmean : meanMap m Y = P := meanMap_dualRepresentative ν hν K c m U Potᗮ hcm Q
  have hY0 : Y - constantMap c P ∈ freeVariation Pot Uᗮ m :=
    sub_constant_mem_freeVariation c m Pot U Y P hmc hcPot hcSol hYmem hYmean
  have hZ0 : Z - constantMap c P ∈ freeVariation Pot Uᗮ m :=
    sub_constant_mem_freeVariation c m Pot U Z P hmc hcPot hcSol hZ hZmean
  have hd : Z - Y ∈ freeVariation Pot Uᗮ m := by
    have heq : Z - Y = (Z - constantMap c P) - (Y - constantMap c P) := by abel
    rw [heq]
    exact (freeVariation Pot Uᗮ m).sub_mem hZ0 hY0
  have hAY : cellOperator ν K Y ∈ (freeVariation Pot Uᗮ m)ᗮ := by
    rw [freeVariation_orthogonal c m hcm Pot U,
      cellOperator_dualRepresentative ν hν K hK c U Potᗮ Q]
    exact ⟨primalMinimizer ν hν K c U Potᗮ Q,
      primalMinimizer_mem_constants_sup_zeroVariation ν hν K c U Potᗮ Q, rfl⟩
  have ho : inner ℝ (residualTransform ν hν K Y)
      (residualTransform ν hν K (Z - Y)) = 0 := by
    calc
      inner ℝ (residualTransform ν hν K Y) (residualTransform ν hν K (Z - Y)) =
          inner ℝ (residualTransform ν hν K (Z - Y)) (residualTransform ν hν K Y) :=
        real_inner_comm _ _
      _ = inner ℝ (Z - Y) (cellOperator ν K Y) := inner_cellOperator ν hν K _ _
      _ = 0 := hAY (Z - Y) hd
  have heq : Z = Y + (Z - Y) := by abel
  rw [← norm_residualTransform_sq, ← norm_residualTransform_sq, heq,
    map_add, norm_add_sq_real, ho]
  simp only [mul_zero, add_zero]
  change ‖residualTransform ν hν K Y‖ ^ 2 ≤
    ‖residualTransform ν hν K Y‖ ^ 2 + ‖residualTransform ν hν K (Z - Y)‖ ^ 2
  have hn := sq_nonneg ‖residualTransform ν hν K (Z - Y)‖
  linarith

/-- Exact `celfree` on the range of `S A(U)`, with the value written as the
primal coarse quadratic form. -/
lemma celfree_on_range (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (Pot U : Submodule ℝ E)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (hmc : ∀ d, m (c d) = d) (hcPot : ∀ d, c d ∈ Pot) (hcSol : ∀ d, c d ∈ Uᗮ)
    (Q : PairSpace D) :
    IsLeast
      (freeEnergies ν K m Pot Uᗮ (exchange D (coarseOperator ν hν K c U Potᗮ Q)))
      (inner ℝ Q (coarseOperator ν hν K c U Potᗮ Q)) := by
  have hYmem0 := dualRepresentative_mem ν hν K c U Potᗮ Q
  rw [Submodule.orthogonal_orthogonal] at hYmem0
  constructor
  · refine ⟨dualRepresentative ν hν K c U Potᗮ Q, hYmem0,
      meanMap_dualRepresentative ν hν K c m U Potᗮ hcm Q, ?_⟩
    exact (dualRepresentative_energy ν hν K hK c U Potᗮ Q).symm
  · rintro e ⟨Z, hZ, hZmean, rfl⟩
    rw [← dualRepresentative_energy ν hν K hK c U Potᗮ Q]
    exact dualRepresentative_energy_le ν hν K hK c m Pot U hcm hmc hcPot hcSol
      Q Z hZ hZmean

/-- Full `celfree`: the dual coarse quadratic form is exactly the minimum over
potential/solenoidal fields of prescribed means. -/
theorem celfree (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (Pot U : Submodule ℝ E)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (hmc : ∀ d, m (c d) = d) (hcPot : ∀ d, c d ∈ Pot) (hcSol : ∀ d, c d ∈ Uᗮ)
    (hmU : ∀ u ∈ U, m u = 0) (hmS : ∀ j ∈ Potᗮ, m j = 0)
    (P : PairSpace D) :
    IsLeast (freeEnergies ν K m Pot Uᗮ P)
      (inner ℝ P (dualCoarseOperator ν hν K c m U Potᗮ hmc hmU hmS P)) := by
  let Q := (coarseEquiv ν hν K c m U Potᗮ hmc hmU hmS).symm (exchange D P)
  have hP : exchange D (coarseOperator ν hν K c U Potᗮ Q) = P := by
    change exchange D (coarseEquiv ν hν K c m U Potᗮ hmc hmU hmS
      ((coarseEquiv ν hν K c m U Potᗮ hmc hmU hmS).symm (exchange D P))) = P
    rw [LinearEquiv.apply_symm_apply, exchange_exchange]
  have h := celfree_on_range ν hν K hK c m Pot U hcm hmc hcPot hcSol Q
  rw [hP] at h
  have hvalue : inner ℝ P (dualCoarseOperator ν hν K c m U Potᗮ hmc hmU hmS P) =
      inner ℝ Q (coarseOperator ν hν K c U Potᗮ Q) := by
    rw [← hP]
    exact dualCoarseOperator_quadratic_on_range ν hν K c m U Potᗮ hmc hmU hmS Q
  rwa [hvalue]

end
end FiniteCell
end SquareIce


namespace SquareIce
namespace FiniteCell
noncomputable section
open scoped BigOperators InnerProductSpace

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- The adjoint coefficient `aᵗ = νI + Kᵗ`, evaluated on a gradient. -/
def adjointFlux (ν : ℝ) (K : E →ₗ[ℝ] E) (w : E) : E := ν • w + K.adjoint w

/-- Adjoint-harmonic gradients in the finite edge space. -/
def adjointHarmonic (ν : ℝ) (K : E →ₗ[ℝ] E) (Pot U : Submodule ℝ E) :
    Submodule ℝ E where
  carrier := {w | w ∈ Pot ∧ adjointFlux ν K w ∈ Uᗮ}
  zero_mem' := ⟨Pot.zero_mem, by simp [adjointFlux]⟩
  add_mem' := by
    rintro w z ⟨hwP, hwS⟩ ⟨hzP, hzS⟩
    exact ⟨Pot.add_mem hwP hzP, by
      rw [show adjointFlux ν K (w + z) = adjointFlux ν K w + adjointFlux ν K z by
        simp only [adjointFlux, map_add, smul_add]
        abel]
      exact Uᗮ.add_mem hwS hzS⟩
  smul_mem' := by
    rintro a w ⟨hwP, hwS⟩
    exact ⟨Pot.smul_mem a hwP, by
      rw [show adjointFlux ν K (a • w) = a • adjointFlux ν K w by
        simp [adjointFlux, smul_add, smul_smul, mul_comm]]
      exact Uᗮ.smul_mem a hwS⟩

@[simp] lemma mem_adjointHarmonic (ν : ℝ) (K : E →ₗ[ℝ] E)
    (Pot U : Submodule ℝ E) (w : E) :
    w ∈ adjointHarmonic ν K Pot U ↔ w ∈ Pot ∧ adjointFlux ν K w ∈ Uᗮ := Iff.rfl

lemma adjointFlux_residual_sub (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (X : PairSpace E) :
    adjointFlux ν K (residual ν K X - WithLp.fst X) =
      WithLp.snd X - WithLp.fst (cellOperator ν K X) := by
  have hν0 : ν ≠ 0 := hν.ne'
  unfold adjointFlux residual
  rw [cellOperator_fst, hK]
  simp only [LinearMap.neg_apply, map_sub, map_smul,
    smul_sub, smul_smul]
  simp only [mul_inv_cancel₀ hν0, one_smul]
  module

lemma primalMinimizer_fst_mem_pot (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (Pot U : Submodule ℝ E) (hUP : U ≤ Pot)
    (hcPot : ∀ d, c d ∈ Pot) (Q : PairSpace D) :
    WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q) ∈ Pot := by
  have hd := (constant_sub_primalMinimizer_mem ν hν K c U Potᗮ Q).1
  have heq : WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q) =
      c (WithLp.fst Q) - WithLp.fst
        (constantMap c Q - primalMinimizer ν hν K c U Potᗮ Q) := by
    change WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q) =
      c (WithLp.fst Q) - (c (WithLp.fst Q) -
        WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q))
    abel
  rw [heq]
  exact Pot.sub_mem (hcPot _) (hUP hd)

lemma primalMinimizer_snd_mem_sol (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (Pot U : Submodule ℝ E) (hUP : U ≤ Pot)
    (hcSol : ∀ d, c d ∈ Uᗮ) (Q : PairSpace D) :
    WithLp.snd (primalMinimizer ν hν K c U Potᗮ Q) ∈ Uᗮ := by
  have hd := (constant_sub_primalMinimizer_mem ν hν K c U Potᗮ Q).2
  have hanti : Potᗮ ≤ Uᗮ := Submodule.orthogonal_le hUP
  have heq : WithLp.snd (primalMinimizer ν hν K c U Potᗮ Q) =
      c (WithLp.snd Q) - WithLp.snd
        (constantMap c Q - primalMinimizer ν hν K c U Potᗮ Q) := by
    change WithLp.snd (primalMinimizer ν hν K c U Potᗮ Q) =
      c (WithLp.snd Q) - (c (WithLp.snd Q) -
        WithLp.snd (primalMinimizer ν hν K c U Potᗮ Q))
    abel
  rw [heq]
  exact Uᗮ.sub_mem (hcSol _) (hanti hd)

lemma residual_mem_pot (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (Pot U : Submodule ℝ E) (Q : PairSpace D) :
    residual ν K (primalMinimizer ν hν K c U Potᗮ Q) ∈ Pot := by
  have h := (dualRepresentative_mem ν hν K c U Potᗮ Q).1
  rw [Submodule.orthogonal_orthogonal] at h
  exact h

lemma dualGradient_mem_adjointHarmonic (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (c : D →ₗ[ℝ] E) (Pot U : Submodule ℝ E)
    (hUP : U ≤ Pot) (hcPot : ∀ d, c d ∈ Pot) (hcSol : ∀ d, c d ∈ Uᗮ)
    (Q : PairSpace D) :
    residual ν K (primalMinimizer ν hν K c U Potᗮ Q) -
      WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q) ∈
        adjointHarmonic ν K Pot U := by
  constructor
  · exact Pot.sub_mem (residual_mem_pot ν hν K c Pot U Q)
      (primalMinimizer_fst_mem_pot ν hν K c Pot U hUP hcPot Q)
  · rw [adjointFlux_residual_sub ν hν K hK]
    exact Uᗮ.sub_mem (primalMinimizer_snd_mem_sol ν hν K c Pot U hUP hcSol Q)
      (dualRepresentative_mem ν hν K c U Potᗮ Q).2

/-- The linear coefficient in the discrete dual problem, containing the two
unhalved weighted means exactly as in `(celj)`. -/
def dualRuntimeObjective (ν : ℝ) (K : E →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (Q : PairSpace D) (w : E) : ℝ :=
  -(ν / 2) * ‖w‖ ^ 2 - inner ℝ (WithLp.fst Q) (m (adjointFlux ν K w)) +
    inner ℝ (WithLp.snd Q) (m w)

lemma dual_pairing_identity (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (Pot U : Submodule ℝ E)
    (_hUP : U ≤ Pot) (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (Q : PairSpace D) (w : E) (hw : w ∈ adjointHarmonic ν K Pot U) :
    ν * inner ℝ w
      (residual ν K (primalMinimizer ν hν K c U Potᗮ Q) -
        WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q)) =
      inner ℝ (WithLp.snd Q) (m w) -
        inner ℝ (WithLp.fst Q) (m (adjointFlux ν K w)) := by
  let X := primalMinimizer ν hν K c U Potᗮ Q
  let F := WithLp.fst X
  let J := WithLp.snd X
  let u := F - c (WithLp.fst Q)
  let j := J - c (WithLp.snd Q)
  have hd := constant_sub_primalMinimizer_mem ν hν K c U Potᗮ Q
  have hu : u ∈ U := by
    have h := hd.1
    change c (WithLp.fst Q) - F ∈ U at h
    simpa only [u, neg_sub] using U.neg_mem h
  have hj : j ∈ Potᗮ := by
    have h := hd.2
    change c (WithLp.snd Q) - J ∈ Potᗮ at h
    simpa only [j, neg_sub] using Potᗮ.neg_mem h
  have hF : F = c (WithLp.fst Q) + u := by dsimp [u]; abel
  have hJ : J = c (WithLp.snd Q) + j := by dsimp [j]; abel
  have hνR : ν • residual ν K X = J - K F := by
    simp only [residual, smul_smul]
    rw [mul_inv_cancel₀ hν.ne', one_smul]
  have hwJ : inner ℝ w J = inner ℝ (WithLp.snd Q) (m w) := by
    have hz : inner ℝ w j = 0 := hj w hw.1
    rw [hJ, inner_add_right, real_inner_comm (c (WithLp.snd Q)) w, hcm,
      hz, add_zero]
  have hwF : inner ℝ (adjointFlux ν K w) F =
      inner ℝ (WithLp.fst Q) (m (adjointFlux ν K w)) := by
    rw [hF, inner_add_right]
    have hz : inner ℝ (adjointFlux ν K w) u = 0 := by
      rw [real_inner_comm]
      exact hw.2 u hu
    rw [hz, add_zero, real_inner_comm, hcm]
  have ha : inner ℝ w (ν • F + K F) = inner ℝ (adjointFlux ν K w) F := by
    simp only [adjointFlux, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, LinearMap.adjoint_inner_left]
  calc
    ν * inner ℝ w (residual ν K X - F) = inner ℝ w (ν • (residual ν K X - F)) := by
      rw [real_inner_smul_right]
    _ = inner ℝ w (ν • residual ν K X - ν • F) := by rw [smul_sub]
    _ = inner ℝ w ((J - K F) - ν • F) := by rw [hνR]
    _ = inner ℝ w J - inner ℝ w (ν • F + K F) := by
      simp only [inner_sub_right, inner_add_right]
      ring
    _ = inner ℝ w J - inner ℝ (adjointFlux ν K w) F := by rw [ha]
    _ = inner ℝ (WithLp.snd Q) (m w) -
        inner ℝ (WithLp.fst Q) (m (adjointFlux ν K w)) := by rw [hwJ, hwF]

end
end FiniteCell
end SquareIce


namespace SquareIce
namespace FiniteCell
noncomputable section
open scoped BigOperators InnerProductSpace

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

lemma dualRuntimeObjective_eq (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (Pot U : Submodule ℝ E)
    (hUP : U ≤ Pot) (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (Q : PairSpace D) (w : E) (hw : w ∈ adjointHarmonic ν K Pot U) :
    dualRuntimeObjective ν K m Q w =
      -(ν / 2) * ‖w‖ ^ 2 + ν * inner ℝ
        (residual ν K (primalMinimizer ν hν K c U Potᗮ Q) -
          WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q)) w := by
  have h := dual_pairing_identity ν hν K c m Pot U hUP hcm Q w hw
  rw [real_inner_comm (residual ν K (primalMinimizer ν hν K c U Potᗮ Q) -
    WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q)) w] at h
  unfold dualRuntimeObjective
  linarith

/-- Elementary completing-the-square maximum, stated on any real
inner-product space so it can be used on the adjoint-harmonic subtype. -/
lemma isGreatest_dualQuadratic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ν : ℝ} (hν : 0 < ν) (v : H) :
    IsGreatest
      (Set.range (fun w : H => -(ν / 2) * ‖w‖ ^ 2 + ν * inner ℝ v w))
      ((ν / 2) * ‖v‖ ^ 2) := by
  constructor
  · refine ⟨v, ?_⟩
    change -(ν / 2) * ‖v‖ ^ 2 + ν * inner ℝ v v = (ν / 2) * ‖v‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
    ring
  · rintro e ⟨w, rfl⟩
    have h := mul_nonneg hν.le (sq_nonneg ‖w - v‖)
    rw [norm_sub_sq_real, real_inner_comm v w] at h
    nlinarith

/-- The full dual maximizer is `R-F`; this is the adjoint-harmonic `v*` in
`(celj)`. -/
theorem celj_peak (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (Pot U : Submodule ℝ E) (hUP : U ≤ Pot)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (hcPot : ∀ d, c d ∈ Pot) (hcSol : ∀ d, c d ∈ Uᗮ) (Q : PairSpace D) :
    IsGreatest
      (Set.range (fun w : adjointHarmonic ν K Pot U =>
        dualRuntimeObjective ν K m Q (w : E)))
      ((ν / 2) * ‖residual ν K (primalMinimizer ν hν K c U Potᗮ Q) -
        WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q)‖ ^ 2) := by
  let v : adjointHarmonic ν K Pot U :=
    ⟨residual ν K (primalMinimizer ν hν K c U Potᗮ Q) -
      WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q),
      dualGradient_mem_adjointHarmonic ν hν K hK c Pot U hUP hcPot hcSol Q⟩
  have hg := isGreatest_dualQuadratic hν v
  constructor
  · obtain ⟨w, hw⟩ := hg.1
    refine ⟨w, ?_⟩
    change dualRuntimeObjective ν K m Q (w : E) = _
    rw [dualRuntimeObjective_eq ν hν K c m Pot U hUP hcm Q (w : E) w.property]
    exact hw
  · rintro e ⟨w, rfl⟩
    have hb := hg.2 ⟨w, rfl⟩
    change dualRuntimeObjective ν K m Q (w : E) ≤ _
    rw [dualRuntimeObjective_eq ν hν K c m Pot U hUP hcm Q (w : E) w.property]
    exact hb

lemma primal_inner_fst_snd (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (Pot U : Submodule ℝ E)
    (hUP : U ≤ Pot) (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (hmc : ∀ d, m (c d) = d) (hcPot : ∀ d, c d ∈ Pot)
    (hcSol : ∀ d, c d ∈ Uᗮ) (Q : PairSpace D) :
    inner ℝ (WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q))
      (WithLp.snd (primalMinimizer ν hν K c U Potᗮ Q)) =
        inner ℝ (WithLp.fst Q) (WithLp.snd Q) := by
  let X := primalMinimizer ν hν K c U Potᗮ Q
  let F := WithLp.fst X
  let J := WithLp.snd X
  let u := F - c (WithLp.fst Q)
  let j := J - c (WithLp.snd Q)
  have hd := constant_sub_primalMinimizer_mem ν hν K c U Potᗮ Q
  have hu : u ∈ U := by
    have h := hd.1
    change c (WithLp.fst Q) - F ∈ U at h
    simpa only [u, neg_sub] using U.neg_mem h
  have hj : j ∈ Potᗮ := by
    have h := hd.2
    change c (WithLp.snd Q) - J ∈ Potᗮ at h
    simpa only [j, neg_sub] using Potᗮ.neg_mem h
  have hF : F = c (WithLp.fst Q) + u := by dsimp [u]; abel
  have hJ : J = c (WithLp.snd Q) + j := by dsimp [j]; abel
  have hcc : inner ℝ (c (WithLp.fst Q)) (c (WithLp.snd Q)) =
      inner ℝ (WithLp.fst Q) (WithLp.snd Q) := by rw [hcm, hmc]
  have hcj : inner ℝ (c (WithLp.fst Q)) j = 0 := hj _ (hcPot _)
  have huc : inner ℝ u (c (WithLp.snd Q)) = 0 := (hcSol _) u hu
  have huj : inner ℝ u j = 0 := hj u (hUP hu)
  change inner ℝ F J = inner ℝ (WithLp.fst Q) (WithLp.snd Q)
  rw [hF, hJ]
  simp only [inner_add_left, inner_add_right, hcc, hcj, huc, huj, add_zero]

lemma residual_sub_streamEnergy (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (X : PairSpace E) :
    ν * ‖residual ν K X - WithLp.fst X‖ ^ 2 =
      streamEnergy ν K X - 2 * inner ℝ (WithLp.fst X) (WithLp.snd X) := by
  have hnorm : ν * ‖residual ν K X‖ ^ 2 =
      ν⁻¹ * ‖WithLp.snd X - K (WithLp.fst X)‖ ^ 2 := by
    simp only [residual, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow]
    field_simp
    simp [sq_abs]
  have hpair : ν * inner ℝ (residual ν K X) (WithLp.fst X) =
      inner ℝ (WithLp.snd X) (WithLp.fst X) := by
    simp only [residual, real_inner_smul_left, inner_sub_left, hK.inner_self,
      sub_zero]
    field_simp
  rw [norm_sub_sq_real]
  calc
    _ = ν * ‖WithLp.fst X‖ ^ 2 + ν * ‖residual ν K X‖ ^ 2 -
        2 * (ν * inner ℝ (residual ν K X) (WithLp.fst X)) := by ring
    _ = streamEnergy ν K X - 2 * inner ℝ (WithLp.fst X) (WithLp.snd X) := by
      rw [hnorm, hpair, real_inner_comm (WithLp.snd X) (WithLp.fst X)]
      rfl

lemma celj_peak_value (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (Pot U : Submodule ℝ E) (hUP : U ≤ Pot)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (hmc : ∀ d, m (c d) = d) (hcPot : ∀ d, c d ∈ Pot)
    (hcSol : ∀ d, c d ∈ Uᗮ) (Q : PairSpace D) :
    (ν / 2) * ‖residual ν K (primalMinimizer ν hν K c U Potᗮ Q) -
      WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q)‖ ^ 2 =
      (inner ℝ Q (coarseOperator ν hν K c U Potᗮ Q)) / 2 -
        inner ℝ (WithLp.fst Q) (WithLp.snd Q) := by
  have hr := residual_sub_streamEnergy ν hν K hK (primalMinimizer ν hν K c U Potᗮ Q)
  rw [coarseOperator_energy ν hν K c U Potᗮ Q]
  rw [primal_inner_fst_snd ν hν K c m Pot U hUP hcm hmc hcPot hcSol Q] at hr
  linarith

/-- Full `(celj)` runtime statement: the supremum of the displayed discrete
adjoint-harmonic quadratic is exactly half the cell energy minus `p·q`. -/
theorem celj (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (Pot U : Submodule ℝ E) (hUP : U ≤ Pot)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (hmc : ∀ d, m (c d) = d) (hcPot : ∀ d, c d ∈ Pot)
    (hcSol : ∀ d, c d ∈ Uᗮ) (Q : PairSpace D) :
    IsGreatest
      (Set.range (fun w : adjointHarmonic ν K Pot U =>
        dualRuntimeObjective ν K m Q (w : E)))
      ((inner ℝ Q (coarseOperator ν hν K c U Potᗮ Q)) / 2 -
        inner ℝ (WithLp.fst Q) (WithLp.snd Q)) := by
  have h := celj_peak ν hν K hK c m Pot U hUP hcm hcPot hcSol Q
  rw [celj_peak_value ν hν K hK c m Pot U hUP hcm hmc hcPot hcSol Q] at h
  exact h

end
end FiniteCell
end SquareIce


namespace SquareIce
namespace FiniteCell
noncomputable section
open scoped BigOperators InnerProductSpace

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- The matrix order in `celdual`, in quadratic-form form. -/
theorem dualCoarse_le_coarse (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (Pot U : Submodule ℝ E) (hUP : U ≤ Pot)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (hmc : ∀ d, m (c d) = d) (hcPot : ∀ d, c d ∈ Pot)
    (hcSol : ∀ d, c d ∈ Uᗮ)
    (hmU : ∀ u ∈ U, m u = 0) (hmS : ∀ j ∈ Potᗮ, m j = 0)
    (P : PairSpace D) :
    inner ℝ P (dualCoarseOperator ν hν K c m U Potᗮ hmc hmU hmS P) ≤
      inner ℝ P (coarseOperator ν hν K c U Potᗮ P) := by
  let X := primalMinimizer ν hν K c U Potᗮ P
  have hd := constant_sub_primalMinimizer_mem ν hν K c U Potᗮ P
  have hanti : Potᗮ ≤ Uᗮ := Submodule.orthogonal_le hUP
  have hXmem : X ∈ pairSubspace Pot Uᗮ := by
    have heq : X = constantMap c P - (constantMap c P - X) := by abel
    rw [heq]
    exact (pairSubspace Pot Uᗮ).sub_mem (by simp [hcPot, hcSol])
      ⟨hUP hd.1, hanti hd.2⟩
  have hfree : inner ℝ P (coarseOperator ν hν K c U Potᗮ P) ∈
      freeEnergies ν K m Pot Uᗮ P := by
    refine ⟨X, hXmem, meanMap_primalMinimizer ν hν K c m U Potᗮ hmc hmU hmS P, ?_⟩
    exact coarseOperator_energy ν hν K c U Potᗮ P
  exact (celfree ν hν K hK c m Pot U hcm hmc hcPot hcSol hmU hmS P).2 hfree

/-- Coarse matrix entries in any orthonormal basis of the normalized datum
space. -/
def coarseMatrix {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (PairSpace D))
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) : Matrix ι ι ℝ :=
  fun i j => inner ℝ (b i) (coarseOperator ν hν K c U S (b j))

lemma coarseMatrix_eq_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (PairSpace D)) (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) :
    coarseMatrix b ν hν K c U S =
      LinearMap.toMatrix b.toBasis b.toBasis (coarseOperator ν hν K c U S) := by
  ext i j
  simp only [coarseMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

lemma coarseOperator_apply_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (PairSpace D)) (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) :
    coarseOperator ν hν K c U S Q =
      ∑ j, (b.repr Q) j • coarseOperator ν hν K c U S (b j) := by
  calc
    coarseOperator ν hν K c U S Q = coarseOperator ν hν K c U S
        (∑ j, (b.repr Q) j • b j) := by rw [b.sum_repr]
    _ = _ := by simp

/-- Exact quadratic-form normalization: this is `P · A(U) P`, with no hidden
`|U|` or factor of two. -/
lemma coarseMatrix_quadratic {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (PairSpace D)) (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) :
    inner ℝ Q (coarseOperator ν hν K c U S Q) =
      ∑ i, ∑ j, (b.repr Q) i * coarseMatrix b ν hν K c U S i j * (b.repr Q) j := by
  calc
    inner ℝ Q (coarseOperator ν hν K c U S Q) =
        ∑ j, (b.repr Q) j * inner ℝ Q (coarseOperator ν hν K c U S (b j)) := by
      rw [coarseOperator_apply_eq_sum b ν hν K c U S Q, inner_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [real_inner_smul_right]
    _ = ∑ j, ∑ i, (b.repr Q) i * coarseMatrix b ν hν K c U S i j *
        (b.repr Q) j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show inner ℝ Q (coarseOperator ν hν K c U S (b j)) =
          inner ℝ (∑ i, (b.repr Q) i • b i) (coarseOperator ν hν K c U S (b j)) by
            rw [b.sum_repr]]
      rw [sum_inner, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_smul_left]
      unfold coarseMatrix
      ring
    _ = ∑ i, ∑ j, (b.repr Q) i * coarseMatrix b ν hν K c U S i j *
        (b.repr Q) j := Finset.sum_comm

/-- The physical two-component datum space. -/
abbrev Datum2 := PairSpace (EuclideanSpace ℝ (Fin 2))

/-- Canonical orthonormal basis `e₁,e₂` in each of the potential and flux
components. -/
def datum2Basis : OrthonormalBasis (Fin 2 ⊕ Fin 2) ℝ Datum2 :=
  OrthonormalBasis.prod (EuclideanSpace.basisFun (Fin 2) ℝ)
    (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- The literal `4×4` matrix, indexed by `Fin 4` through `finSumFinEquiv`. -/
def coarseMatrix4 (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E) (U S : Submodule ℝ E) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (coarseMatrix datum2Basis ν hν K c U S)

@[simp] lemma coarseMatrix4_apply (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E) (U S : Submodule ℝ E) (i j : Fin 4) :
    coarseMatrix4 ν hν K c U S i j =
      inner ℝ (datum2Basis (finSumFinEquiv.symm i))
        (coarseOperator ν hν K c U S (datum2Basis (finSumFinEquiv.symm j))) := rfl

end
end FiniteCell
end SquareIce


namespace SquareIce
namespace FiniteCell
noncomputable section
open scoped BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The `Fin 4` form of `P · A(U) P`; coordinates are pulled back along
`finSumFinEquiv`, so the first two coordinates are potential and the last two
are flux. -/
lemma coarseMatrix4_quadratic (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : Datum2) :
    inner ℝ Q (coarseOperator ν hν K c U S Q) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (datum2Basis.repr Q) (finSumFinEquiv.symm i) * coarseMatrix4 ν hν K c U S i j *
          (datum2Basis.repr Q) (finSumFinEquiv.symm j) := by
  classical
  rw [coarseMatrix_quadratic datum2Basis ν hν K c U S Q]
  apply Fintype.sum_equiv finSumFinEquiv
  intro i
  apply Fintype.sum_equiv finSumFinEquiv
  intro j
  simp [coarseMatrix4, Matrix.reindex_apply]

end
end FiniteCell
end SquareIce
