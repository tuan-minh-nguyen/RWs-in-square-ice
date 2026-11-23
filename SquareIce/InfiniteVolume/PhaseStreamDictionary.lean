import SquareIce.InfiniteVolume.DirichletEnergy
import SquareIce.Stream

/-!
# Actual full-height stream dictionary on stationary full-plane `L²`

The face gradient is the stationary four-edge gradient from the manuscript.
The full-height stream is defined only through nearest-neighbor differences of
`normalizedHeight`; the unanchored height itself is never asserted to be an
`L²` observable.  Thus the bounded stream operator uses the actual arrows but
keeps its genuine local-height-difference form.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel
noncomputable section
variable (D : StationaryModel)

noncomputable def difference (z : Lattice) : D.H →L[ℂ] D.H :=
  D.translateL z - ContinuousLinearMap.id ℂ D.H

noncomputable def component : Fin 4 → D.H →L[ℂ] D.H :=
  ![((SquareIce.Stream.faceScale : ℂ) • D.difference (step 0)),
    ((SquareIce.Stream.faceScale : ℂ) • (D.translateL (step 0)).comp (D.difference (step 1))),
    (-(SquareIce.Stream.faceScale : ℂ) • (D.translateL (step 1)).comp (D.difference (step 0))),
    (-(SquareIce.Stream.faceScale : ℂ) • D.difference (step 1))]

noncomputable def faceMap : D.H →L[ℂ] PiLp 2 (fun _ : Fin 4 => D.H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => D.H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi D.component)

@[simp] lemma faceMap_apply (v : D.H) (k : Fin 4) : D.faceMap v k = D.component k v := by
  rfl

lemma adjoint_faceMap (w : PiLp 2 (fun _ : Fin 4 => D.H)) :
    ((D.faceMap)†) w = ∑ k, (((D.component k)†) (w k)) := by
  apply ext_inner_left ℂ
  intro v
  rw [D.faceMap.adjoint_inner_right]
  rw [PiLp.inner_apply]
  simp only [faceMap_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [(D.component k).adjoint_inner_right]


lemma translateL_comp (z w : Lattice) :
    (D.translateL z).comp (D.translateL w) = D.translateL (z + w) := by
  apply ContinuousLinearMap.ext
  intro v
  exact D.translateL_apply_translateL z w v

@[simp] lemma translateL_zero_operator :
    D.translateL 0 = ContinuousLinearMap.id ℂ D.H := by
  apply ContinuousLinearMap.ext
  intro v
  exact D.translateL_zero v

noncomputable def gram (L : D.H →L[ℂ] D.H) : D.H →L[ℂ] D.H := L†.comp L

lemma adjoint_difference (z : Lattice) :
    (D.difference z)† = D.difference (-z) := by
  simp [difference, D.adjoint_translateL, ContinuousLinearMap.adjoint_id]

lemma gram_difference (z : Lattice) :
    D.gram (D.difference z) =
      (2 : ℂ) • ContinuousLinearMap.id ℂ D.H - D.translateL z - D.translateL (-z) := by
  unfold gram
  rw [adjoint_difference]
  simp only [difference, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, translateL_comp]
  simp only [neg_add_cancel, translateL_zero_operator]
  module

lemma faceScaleComplex_mul_self :
    (SquareIce.Stream.faceScale : ℂ) * (SquareIce.Stream.faceScale : ℂ) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, SquareIce.Stream.faceScale_sq]

lemma gram_neg (L : D.H →L[ℂ] D.H) : D.gram (-L) = D.gram L := by
  unfold gram
  simp

lemma gram_real_smul (c : ℝ) (L : D.H →L[ℂ] D.H) :
    D.gram ((c : ℂ) • L) = (((c * c : ℝ) : ℂ) • D.gram L) := by
  unfold gram
  rw [map_smulₛₗ]
  simp only [Complex.conj_ofReal,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  rw [Complex.ofReal_mul]

lemma gram_translate_difference (a z : Lattice) :
    D.gram ((D.translateL a).comp (D.difference z)) = D.gram (D.difference z) := by
  unfold gram
  rw [ContinuousLinearMap.adjoint_comp, D.adjoint_translateL, adjoint_difference]
  change ((D.difference (-z)).comp
    ((D.translateL (-a)).comp (D.translateL a))).comp (D.difference z) = _
  rw [translateL_comp, neg_add_cancel, translateL_zero_operator,
    ContinuousLinearMap.comp_id]

lemma faceMap_adjoint_comp :
    (D.faceMap)†.comp D.faceMap = ∑ k, D.gram (D.component k) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, sum_apply]
  rw [adjoint_faceMap]
  rfl

/-- `D*D = -2S` for the literal stationary face gradient. -/
theorem faceMap_adjoint_comp_eq_neg_two_explicitSymmetric :
    (D.faceMap)†.comp D.faceMap = -(2 : ℂ) • D.explicitSymmetric := by
  rw [faceMap_adjoint_comp, Fin.sum_univ_four]
  change D.gram ((SquareIce.Stream.faceScale : ℂ) • D.difference (step 0)) +
    D.gram ((SquareIce.Stream.faceScale : ℂ) •
      (D.translateL (step 0)).comp (D.difference (step 1))) +
    D.gram ((-(SquareIce.Stream.faceScale : ℂ)) •
      (D.translateL (step 1)).comp (D.difference (step 0))) +
    D.gram ((-(SquareIce.Stream.faceScale : ℂ)) • D.difference (step 1)) = _
  simp only [neg_smul]
  simp_rw [gram_neg]
  simp_rw [gram_real_smul]
  simp_rw [gram_translate_difference]
  rw [show ((SquareIce.Stream.faceScale * SquareIce.Stream.faceScale : ℝ) : ℂ) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) from congrArg (fun r : ℝ => (r : ℂ))
        SquareIce.Stream.faceScale_sq]
  simp only [gram_difference]
  unfold explicitSymmetric
  rw [Fin.sum_univ_two]
  module

end
end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.InfiniteVolume.StationaryModel
noncomputable section
variable (D : StationaryModel)

/-- Horizontal nearest-neighbor increment of the actual normalized square-ice
height, cast to a complex scalar. -/
def heightStepX (x : Lattice) (ω : Environment) : ℂ :=
  (normalizedHeight ω (x + step 0) : ℂ) - normalizedHeight ω x

/-- Vertical nearest-neighbor increment of the actual normalized height. -/
def heightStepY (x : Lattice) (ω : Environment) : ℂ :=
  (normalizedHeight ω (x + step 1) : ℂ) - normalizedHeight ω x

lemma heightStepX_eq_arrow (x : Lattice) (ω : Environment) :
    heightStepX x ω = -(arrow 1 ω (x + step 0) : ℂ) := by
  have h := (normalizedHeight_rep ω (x + step 0)).2
  have hx : x + step 0 - (1, 0) = x := by abel
  rw [hx] at h
  have hc : (arrow 1 ω (x + step 0) : ℂ) =
      (normalizedHeight ω x : ℂ) - normalizedHeight ω (x + step 0) := by
    exact_mod_cast h
  unfold heightStepX
  linear_combination hc

lemma heightStepY_eq_arrow (x : Lattice) (ω : Environment) :
    heightStepY x ω = (arrow 0 ω (x + step 1) : ℂ) := by
  have h := (normalizedHeight_rep ω (x + step 1)).1
  have hx : x + step 1 - (0, 1) = x := by abel
  rw [hx] at h
  unfold heightStepY
  exact_mod_cast h.symm

lemma measurable_heightStepX (x : Lattice) : Measurable (heightStepX x) := by
  rw [show heightStepX x = fun ω => -(arrow 1 ω (x + step 0) : ℂ) from
    funext (fun ω => heightStepX_eq_arrow x ω)]
  exact (measurable_arrowComplex 1 (x + step 0)).neg

lemma measurable_heightStepY (x : Lattice) : Measurable (heightStepY x) := by
  rw [show heightStepY x = fun ω => (arrow 0 ω (x + step 1) : ℂ) from
    funext (fun ω => heightStepY_eq_arrow x ω)]
  exact measurable_arrowComplex 0 (x + step 1)

lemma norm_heightStepX_le (x : Lattice) (ω : Environment) : ‖heightStepX x ω‖ ≤ 1 := by
  rw [heightStepX_eq_arrow, norm_neg, norm_arrowComplex]

lemma norm_heightStepY_le (x : Lattice) (ω : Environment) : ‖heightStepY x ω‖ ≤ 1 := by
  rw [heightStepY_eq_arrow, norm_arrowComplex]

/-- A nearest-neighbor height increment as a bounded multiplier. -/
noncomputable def heightStepMultiplierX (x : Lattice) : Lp ℂ ∞ D.π :=
  D.boundedLp ∞ (measurable_heightStepX x) 1 (norm_heightStepX_le x)

/-- A nearest-neighbor vertical height increment as a bounded multiplier. -/
noncomputable def heightStepMultiplierY (x : Lattice) : Lp ℂ ∞ D.π :=
  D.boundedLp ∞ (measurable_heightStepY x) 1 (norm_heightStepY_le x)

lemma coeFn_heightStepMultiplierX (x : Lattice) :
    D.heightStepMultiplierX x =ᵐ[D.π] heightStepX x :=
  D.coeFn_boundedLp ∞ (measurable_heightStepX x) 1 (norm_heightStepX_le x)

lemma coeFn_heightStepMultiplierY (x : Lattice) :
    D.heightStepMultiplierY x =ᵐ[D.π] heightStepY x :=
  D.coeFn_boundedLp ∞ (measurable_heightStepY x) 1 (norm_heightStepY_le x)


lemma coeFn_mul_heightStepX_translate (x z : Lattice) (v : D.H) :
    ((D.mulL (D.heightStepMultiplierX x)).comp (D.translateL z)) v =ᵐ[D.π]
      fun ω => heightStepX x ω * v (translate z ω) := by
  filter_upwards [D.coeFn_mulL (D.heightStepMultiplierX x) (D.translateL z v),
    D.coeFn_heightStepMultiplierX x, D.coeFn_translateL z v] with ω hmul hstep htrans
  change D.mulL (D.heightStepMultiplierX x) (D.translateL z v) ω = _
  rw [hmul, show D.heightStepMultiplierX x ω = heightStepX x ω from hstep, htrans]

lemma coeFn_mul_heightStepY_translate (x z : Lattice) (v : D.H) :
    ((D.mulL (D.heightStepMultiplierY x)).comp (D.translateL z)) v =ᵐ[D.π]
      fun ω => heightStepY x ω * v (translate z ω) := by
  filter_upwards [D.coeFn_mulL (D.heightStepMultiplierY x) (D.translateL z v),
    D.coeFn_heightStepMultiplierY x, D.coeFn_translateL z v] with ω hmul hstep htrans
  change D.mulL (D.heightStepMultiplierY x) (D.translateL z v) ω = _
  rw [hmul, show D.heightStepMultiplierY x ω = heightStepY x ω from hstep, htrans]

lemma coeFn_neg_mul_heightStepY_translate (x z : Lattice) (v : D.H) :
    ((-D.mulL (D.heightStepMultiplierY x)).comp (D.translateL z)) v =ᵐ[D.π]
      fun ω => -heightStepY x ω * v (translate z ω) := by
  filter_upwards [Lp.coeFn_neg (D.mulL (D.heightStepMultiplierY x) (D.translateL z v)),
    D.coeFn_mul_heightStepY_translate x z v] with ω hneg hpos
  change D.mulL (D.heightStepMultiplierY x) (D.translateL z v) ω = _ at hpos
  change (-D.mulL (D.heightStepMultiplierY x) (D.translateL z v)) ω = _
  rw [hneg]
  simp only [Pi.neg_apply]
  rw [hpos]
  ring_nf

/-- The bounded full-height stream operator, in the expanded local-difference
formula for `D_-^*(h D_+u) - D_+^*(h D_-u)`.  No `L∞` multiplier by the
unanchored height is used. -/
noncomputable def fullStream : D.H →L[ℂ] D.H :=
  ((-D.mulL (D.heightStepMultiplierY (-step 1))).comp (D.translateL (step 0))) +
    ((D.mulL (D.heightStepMultiplierX (-step 0))).comp (D.translateL (step 1))) -
    ((D.mulL (D.heightStepMultiplierX (-(step 0 + step 1)))).comp
      (D.translateL (-step 1))) +
    ((D.mulL (D.heightStepMultiplierY (-(step 0 + step 1)))).comp
      (D.translateL (-step 0)))

lemma coeFn_fullStream (v : D.H) : D.fullStream v =ᵐ[D.π] fun ω =>
    -(arrow 0 ω 0 : ℂ) * v (translate (step 0) ω) -
      (arrow 1 ω 0 : ℂ) * v (translate (step 1) ω) +
      (arrow 1 ω (-step 1) : ℂ) * v (translate (-step 1) ω) +
      (arrow 0 ω (-step 0) : ℂ) * v (translate (-step 0) ω) := by
  have harg0 : -step 1 + step 1 = (0 : Lattice) := by abel
  have harg1 : -step 0 + step 0 = (0 : Lattice) := by abel
  have harg2 : -(step 0 + step 1) + step 0 = -step 1 := by abel
  have harg3 : -(step 0 + step 1) + step 1 = -step 0 := by abel
  unfold fullStream
  simp only [add_apply, sub_apply]
  filter_upwards [
    Lp.coeFn_add
      (((-D.mulL (D.heightStepMultiplierY (-step 1))).comp (D.translateL (step 0))) v +
        ((D.mulL (D.heightStepMultiplierX (-step 0))).comp (D.translateL (step 1))) v -
        ((D.mulL (D.heightStepMultiplierX (-(step 0 + step 1)))).comp
          (D.translateL (-step 1))) v)
      (((D.mulL (D.heightStepMultiplierY (-(step 0 + step 1)))).comp
        (D.translateL (-step 0))) v),
    Lp.coeFn_sub
      (((-D.mulL (D.heightStepMultiplierY (-step 1))).comp (D.translateL (step 0))) v +
        ((D.mulL (D.heightStepMultiplierX (-step 0))).comp (D.translateL (step 1))) v)
      (((D.mulL (D.heightStepMultiplierX (-(step 0 + step 1)))).comp
        (D.translateL (-step 1))) v),
    Lp.coeFn_add
      (((-D.mulL (D.heightStepMultiplierY (-step 1))).comp (D.translateL (step 0))) v)
      (((D.mulL (D.heightStepMultiplierX (-step 0))).comp (D.translateL (step 1))) v),
    D.coeFn_neg_mul_heightStepY_translate (-step 1) (step 0) v,
    D.coeFn_mul_heightStepX_translate (-step 0) (step 1) v,
    D.coeFn_mul_heightStepX_translate (-(step 0 + step 1)) (-step 1) v,
    D.coeFn_mul_heightStepY_translate (-(step 0 + step 1)) (-step 0) v]
    with ω hadd hsub hadd0 hy0 hx0 hx1 hy1
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hadd0]
  simp only [Pi.add_apply]
  rw [hy0, hx0, hx1, hy1]
  simp only [heightStepX_eq_arrow, heightStepY_eq_arrow,
    harg0, harg1, harg2, harg3]
  ring_nf

/-- `B_h = -2A`: the expanded full-height stream is minus twice the actual
skew-symmetric part of the environment generator. -/
theorem fullStream_eq_neg_two_skewPart :
    D.fullStream = -(2 : ℂ) • D.skewPart := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [D.coeFn_fullStream v,
    Lp.coeFn_smul (-(2 : ℂ)) (D.skewPart v),
    Lp.coeFn_smul (2 : ℂ)⁻¹ (D.G v - D.Gadjoint v),
    Lp.coeFn_sub (D.G v) (D.Gadjoint v), D.coeFn_G v, D.coeFn_Gadjoint v]
    with ω hstream hneg hhalf hsub hG hGa
  rw [hstream]
  change _ = (-(2 : ℂ) • D.skewPart v) ω
  rw [hneg]
  change _ = -(2 : ℂ) * (((2 : ℂ)⁻¹ • (D.G v - D.Gadjoint v)) ω)
  rw [hhalf]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hG, hGa]
  simp only [Fin.sum_univ_two, forwardRate, backwardRate, arrow_translate, zero_add]
  ring_nf


/-- The real linear combination of the two actual local drifts. -/
noncomputable def driftXi (ξ : Axis → ℝ) : D.H :=
  (ξ 0 : ℂ) • D.phi 0 + (ξ 1 : ℂ) • D.phi 1

/-- The scalar full-height forcing in the local-difference definition
`(ξ₁+ξ₂)D_-^*h + (ξ₁-ξ₂)D_+^*h`. -/
def forcingFunction (ξ : Axis → ℝ) (ω : Environment) : ℂ :=
  ((ξ 0 + ξ 1 : ℝ) : ℂ) *
      (-heightStepY (-step 1) ω + heightStepX (-step 0) ω) +
    ((ξ 0 - ξ 1 : ℝ) : ℂ) *
      (-heightStepY (-(step 0 + step 1)) ω - heightStepX (-step 0) ω)

lemma measurable_forcingFunction (ξ : Axis → ℝ) : Measurable (forcingFunction ξ) := by
  exact (measurable_const.mul
      ((measurable_heightStepY (-step 1)).neg.add (measurable_heightStepX (-step 0)))).add
    (measurable_const.mul
      ((measurable_heightStepY (-(step 0 + step 1))).neg.sub
        (measurable_heightStepX (-step 0))))

lemma norm_forcingFunction_le (ξ : Axis → ℝ) (ω : Environment) :
    ‖forcingFunction ξ ω‖ ≤
      2 * (‖((ξ 0 + ξ 1 : ℝ) : ℂ)‖ + ‖((ξ 0 - ξ 1 : ℝ) : ℂ)‖) := by
  have hfirst : ‖-heightStepY (-step 1) ω + heightStepX (-step 0) ω‖ ≤ 2 := by
    calc
      _ ≤ ‖-heightStepY (-step 1) ω‖ + ‖heightStepX (-step 0) ω‖ := norm_add_le _ _
      _ = ‖heightStepY (-step 1) ω‖ + ‖heightStepX (-step 0) ω‖ := by rw [norm_neg]
      _ ≤ 2 := by linarith [norm_heightStepY_le (-step 1) ω, norm_heightStepX_le (-step 0) ω]
  have hsecond : ‖-heightStepY (-(step 0 + step 1)) ω - heightStepX (-step 0) ω‖ ≤ 2 := by
    calc
      _ ≤ ‖-heightStepY (-(step 0 + step 1)) ω‖ + ‖heightStepX (-step 0) ω‖ :=
        norm_sub_le _ _
      _ = ‖heightStepY (-(step 0 + step 1)) ω‖ + ‖heightStepX (-step 0) ω‖ := by
        rw [norm_neg]
      _ ≤ 2 := by
        linarith [norm_heightStepY_le (-(step 0 + step 1)) ω,
          norm_heightStepX_le (-step 0) ω]
  unfold forcingFunction
  calc
    _ ≤ ‖((ξ 0 + ξ 1 : ℝ) : ℂ) *
          (-heightStepY (-step 1) ω + heightStepX (-step 0) ω)‖ +
        ‖((ξ 0 - ξ 1 : ℝ) : ℂ) *
          (-heightStepY (-(step 0 + step 1)) ω - heightStepX (-step 0) ω)‖ :=
      norm_add_le _ _
    _ = ‖((ξ 0 + ξ 1 : ℝ) : ℂ)‖ *
          ‖-heightStepY (-step 1) ω + heightStepX (-step 0) ω‖ +
        ‖((ξ 0 - ξ 1 : ℝ) : ℂ)‖ *
          ‖-heightStepY (-(step 0 + step 1)) ω - heightStepX (-step 0) ω‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ ‖((ξ 0 + ξ 1 : ℝ) : ℂ)‖ * 2 + ‖((ξ 0 - ξ 1 : ℝ) : ℂ)‖ * 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hfirst (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hsecond (norm_nonneg _))
    _ = _ := by ring_nf

/-- The full-height forcing as a genuine bounded local observable in `L²`. -/
noncomputable def fullForcing (ξ : Axis → ℝ) : D.H :=
  D.boundedLp 2 (measurable_forcingFunction ξ)
    (2 * (‖((ξ 0 + ξ 1 : ℝ) : ℂ)‖ + ‖((ξ 0 - ξ 1 : ℝ) : ℂ)‖))
    (norm_forcingFunction_le ξ)

lemma coeFn_fullForcing (ξ : Axis → ℝ) :
    D.fullForcing ξ =ᵐ[D.π] forcingFunction ξ :=
  D.coeFn_boundedLp 2 (measurable_forcingFunction ξ)
    (2 * (‖((ξ 0 + ξ 1 : ℝ) : ℂ)‖ + ‖((ξ 0 - ξ 1 : ℝ) : ℂ)‖))
    (norm_forcingFunction_le ξ)

/-- Pointwise height/arrow algebra for the forcing.  The final cancellation is
exactly the ice rule at the origin. -/
lemma forcingFunction_eq_neg_two_drift (ξ : Axis → ℝ) (ω : Environment) :
    forcingFunction ξ ω = -(2 : ℂ) *
      ((ξ 0 : ℂ) * drift 0 ω + (ξ 1 : ℂ) * drift 1 ω) := by
  have harg0 : -step 1 + step 1 = (0 : Lattice) := by abel
  have harg1 : -step 0 + step 0 = (0 : Lattice) := by abel
  have harg2 : -(step 0 + step 1) + step 1 = -step 0 := by abel
  have hi := sum_arrowDivergence ω
  rw [Fin.sum_univ_two] at hi
  simp only [forcingFunction, heightStepX_eq_arrow, heightStepY_eq_arrow,
    harg0, harg1, harg2]
  unfold drift
  push_cast
  linear_combination (ξ 1 : ℂ) * hi

/-- `F_{h,ξ} = -2Φ_ξ`, with the actual normalized height and actual local
square-ice drift. -/
theorem fullForcing_eq_neg_two_driftXi (ξ : Axis → ℝ) :
    D.fullForcing ξ = -(2 : ℂ) • D.driftXi ξ := by
  apply Lp.ext
  filter_upwards [D.coeFn_fullForcing ξ,
    Lp.coeFn_smul (-(2 : ℂ)) (D.driftXi ξ),
    Lp.coeFn_add ((ξ 0 : ℂ) • D.phi 0) ((ξ 1 : ℂ) • D.phi 1),
    Lp.coeFn_smul (ξ 0 : ℂ) (D.phi 0), Lp.coeFn_smul (ξ 1 : ℂ) (D.phi 1),
    D.coeFn_phi 0, D.coeFn_phi 1]
    with ω hF hneg hadd hxi0 hxi1 hphi0 hphi1
  rw [hF, hneg]
  simp only [Pi.smul_apply, smul_eq_mul]
  change _ = -(2 : ℂ) * (((ξ 0 : ℂ) • D.phi 0 + (ξ 1 : ℂ) • D.phi 1) ω)
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hxi0, hxi1]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hphi0, hphi1]
  exact forcingFunction_eq_neg_two_drift ξ ω


/-- Operator-level form of `D*D = -2S`. -/
theorem faceMap_adjoint_comp_eq_neg_two_symmetricPart :
    (D.faceMap)†.comp D.faceMap = -(2 : ℂ) • D.symmetricPart := by
  rw [show D.symmetricPart = D.explicitSymmetric from by
    apply ContinuousLinearMap.ext
    intro v
    exact D.symmetricPart_eq_explicit v]
  exact D.faceMap_adjoint_comp_eq_neg_two_explicitSymmetric

/-- The literal massive stream operator `mI + D*D + B_h`. -/
noncomputable def massiveStreamOperator (m : ℝ) : D.H →L[ℂ] D.H :=
  (m : ℂ) • ContinuousLinearMap.id ℂ D.H +
    ((D.faceMap)†.comp D.faceMap) + D.fullStream

lemma massiveStreamOperator_eq (m : ℝ) :
    D.massiveStreamOperator m = (m : ℂ) • ContinuousLinearMap.id ℂ D.H -
      (2 : ℂ) • D.G := by
  unfold massiveStreamOperator
  rw [D.faceMap_adjoint_comp_eq_neg_two_symmetricPart, D.fullStream_eq_neg_two_skewPart]
  rw [← D.symmetricPart_add_skewPart]
  module

lemma massiveStreamOperator_two_lambda (lambda : ℝ) :
    D.massiveStreamOperator (2 * lambda) =
      (2 : ℂ) • ((lambda : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G) := by
  rw [massiveStreamOperator_eq]
  push_cast
  module

/-- The canonical full-height massive corrector, constructed by the actual
coercive full-plane resolvent. -/
noncomputable def fullCorrector {lambda : ℝ} (hlambda : 0 < lambda) (ξ : Axis → ℝ) : D.H :=
  D.resolventEquiv hlambda (D.driftXi ξ)

/-- The actual resolvent corrector solves the literal full-height stream
corrector equation. -/
theorem massiveStreamOperator_fullCorrector {lambda : ℝ} (hlambda : 0 < lambda)
    (ξ : Axis → ℝ) :
    D.massiveStreamOperator (2 * lambda) (D.fullCorrector hlambda ξ) =
      -D.fullForcing ξ := by
  rw [D.massiveStreamOperator_two_lambda, D.fullForcing_eq_neg_two_driftXi]
  simp only [smul_apply]
  have hu := D.resolventEquiv_spec hlambda (D.driftXi ξ)
  change ((lambda : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G)
    (D.fullCorrector hlambda ξ) = D.driftXi ξ at hu
  change (2 : ℂ) • (((lambda : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G)
    (D.fullCorrector hlambda ξ)) = _
  rw [hu]
  module

/-- The face-gradient energy is exactly twice the nearest-neighbor Dirichlet
energy. -/
lemma faceMap_norm_sq (v : D.H) :
    ‖D.faceMap v‖ ^ 2 = 2 * D.dirichletEnergy v := by
  calc
    ‖D.faceMap v‖ ^ 2 = re ⟪D.faceMap v, D.faceMap v⟫_ℂ := by
      rw [inner_self_eq_norm_sq]
    _ = re ⟪((D.faceMap)†.comp D.faceMap) v, v⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, (D.faceMap).adjoint_inner_left]
    _ = re ⟪(-(2 : ℂ) • D.explicitSymmetric) v, v⟫_ℂ := by
      rw [D.faceMap_adjoint_comp_eq_neg_two_explicitSymmetric]
    _ = 2 * D.dirichletEnergy v := by
      simp only [smul_apply, inner_smul_left]
      norm_num [Complex.mul_re]
      change -(2 * re ⟪D.explicitSymmetric v, v⟫_ℂ) = _
      rw [D.re_inner_explicitSymmetric]
      ring_nf

/-- The stationary massive response `Δ_{2λ}(h;ξ)` for the constructed unique
canonical corrector. -/
noncomputable def fullMassiveResponse {lambda : ℝ} (hlambda : 0 < lambda)
    (ξ : Axis → ℝ) : ℝ :=
  (2 * lambda) * ‖D.fullCorrector hlambda ξ‖ ^ 2 +
    ‖D.faceMap (D.fullCorrector hlambda ξ)‖ ^ 2

/-- Exact unconditional massive-resolvent bridge on the phase-independent
subspace: the stream energy equals twice the real resolvent quadratic form. -/
theorem fullMassiveResponse_eq_two_re_inner {lambda : ℝ} (hlambda : 0 < lambda)
    (ξ : Axis → ℝ) :
    D.fullMassiveResponse hlambda ξ =
      2 * re ⟪D.driftXi ξ, D.fullCorrector hlambda ξ⟫_ℂ := by
  unfold fullMassiveResponse
  rw [D.faceMap_norm_sq]
  have h := D.re_inner_resolventEquiv hlambda (D.driftXi ξ)
  change re ⟪D.driftXi ξ, D.fullCorrector hlambda ξ⟫_ℂ =
    lambda * ‖D.fullCorrector hlambda ξ‖ ^ 2 +
      D.dirichletEnergy (D.fullCorrector hlambda ξ) at h
  rw [h]
  ring_nf


/-- Uniqueness of the full-height stream corrector among all vectors in the
actual full-plane `L²` space. -/
theorem eq_fullCorrector_of_stream_equation {lambda : ℝ} (hlambda : 0 < lambda)
    (ξ : Axis → ℝ) {u : D.H}
    (hu : D.massiveStreamOperator (2 * lambda) u = -D.fullForcing ξ) :
    u = D.fullCorrector hlambda ξ := by
  rw [D.massiveStreamOperator_two_lambda, D.fullForcing_eq_neg_two_driftXi] at hu
  simp only [smul_apply] at hu
  have hu' : (2 : ℂ) • (((lambda : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G) u) =
      (2 : ℂ) • D.driftXi ξ := by
    simpa only [neg_smul, neg_neg] using hu
  have hres : ((lambda : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G) u = D.driftXi ξ :=
    smul_right_injective D.H (by norm_num : (2 : ℂ) ≠ 0) hu'
  apply (D.lambda_sub_G_bijective hlambda).1
  rw [hres]
  exact (D.resolventEquiv_spec hlambda (D.driftXi ξ)).symm

/-- Energy of an arbitrary candidate massive stream corrector. -/
def massiveEnergy (m : ℝ) (u : D.H) : ℝ := m * ‖u‖ ^ 2 + ‖D.faceMap u‖ ^ 2

/-- Solution-independent form of the exact massive-resolvent bridge. -/
theorem massiveEnergy_eq_two_re_inner_of_stream_equation {lambda : ℝ}
    (hlambda : 0 < lambda) (ξ : Axis → ℝ) {u : D.H}
    (hu : D.massiveStreamOperator (2 * lambda) u = -D.fullForcing ξ) :
    D.massiveEnergy (2 * lambda) u =
      2 * re ⟪D.driftXi ξ, D.fullCorrector hlambda ξ⟫_ℂ := by
  rw [D.eq_fullCorrector_of_stream_equation hlambda ξ hu]
  exact D.fullMassiveResponse_eq_two_re_inner hlambda ξ


/-- The exact resolvent-displayed form of `fullMassiveResponse_eq_two_re_inner`,
matching `eq:massive.resolvent.bridge.unconditional` verbatim up to notation. -/
theorem fullMassiveResponse_eq_two_re_inner_resolvent {lambda : ℝ}
    (hlambda : 0 < lambda) (ξ : Axis → ℝ) :
    D.fullMassiveResponse hlambda ξ =
      2 * re ⟪D.driftXi ξ, D.resolventEquiv hlambda (D.driftXi ξ)⟫_ℂ :=
  D.fullMassiveResponse_eq_two_re_inner hlambda ξ

end
end SquareIce.InfiniteVolume.StationaryModel
