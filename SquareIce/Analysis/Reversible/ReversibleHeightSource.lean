import SquareIce.InfiniteVolume.DirichletEnergy
import SquareIce.TorusLimit.HeightVariance

/-!
# Actual square-ice height increments and the physical drift

This private development proves the deterministic bounded-height and drift
identities needed by Appendix B.  It does not construct a full-plane law and
does not assert any logarithmic height estimate.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce
namespace InfiniteVolume
namespace StationaryModel
namespace ReversibleHeight

open SquareIce.TorusLimit

/-- A signed finite sum of uniformly bounded integer increments has the
expected `natAbs` bound. -/
lemma abs_intSum_le (a : ℤ → ℤ) (C : ℕ) (ha : ∀ k, |a k| ≤ (C : ℤ)) (n : ℤ) :
    |intSum a n| ≤ (C * n.natAbs : ℕ) := by
  cases n with
  | ofNat n =>
      simp only [intSum_ofNat]
      calc
        |∑ k ∈ Finset.range n, a k| ≤ ∑ k ∈ Finset.range n, |a k| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range n, (C : ℤ) := by
          exact Finset.sum_le_sum (fun k _ => ha k)
        _ = (C * n : ℕ) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]; ring
  | negSucc n =>
      simp only [intSum_negSucc, abs_neg, Int.natAbs_negSucc]
      calc
        |∑ k ∈ Finset.range (n + 1), a (-(k + 1 : ℤ))| ≤
            ∑ k ∈ Finset.range (n + 1), |a (-(k + 1 : ℤ))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range (n + 1), (C : ℤ) := by
          exact Finset.sum_le_sum (fun k _ => ha _)
        _ = (C * (n + 1) : ℕ) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]; ring

/-- The exact two-leg lattice path formula for an arbitrary height. -/
lemma height_sub_eq_pathSum (h : Lattice → ℤ) (x y : Lattice) :
    h x - h y =
      intSum (fun k => h (y.1, y.2 + k + 1) - h (y.1, y.2 + k)) (x.2 - y.2) +
      intSum (fun k => h (y.1 + k + 1, x.2) - h (y.1 + k, x.2)) (x.1 - y.1) := by
  have hv := intSum_succ_sub (fun k => h (y.1, y.2 + k)) (x.2 - y.2)
  have hh := intSum_succ_sub (fun k => h (y.1 + k, x.2)) (x.1 - y.1)
  rw [show y.2 + (x.2 - y.2) = x.2 by ring] at hv
  rw [show y.1 + (x.1 - y.1) = x.1 by ring] at hh
  simp only [add_zero] at hv hh
  change h (x.1, x.2) - h (y.1, y.2) = _
  simp only [add_assoc]
  rw [hv, hh]
  ring

/-- Unit nearest-neighbor jumps give a sharp Manhattan-distance bound for every
fixed height difference.  No probability or finite-range assumption is used. -/
lemma abs_height_sub_le_l1Distance {h : Lattice → ℤ} (hh : OneLipschitz h)
    (x y : Lattice) :
    |h x - h y| ≤ (l1Distance x y : ℤ) := by
  rw [height_sub_eq_pathSum]
  have hv : ∀ k : ℤ,
      |h (y.1, y.2 + k + 1) - h (y.1, y.2 + k)| ≤ (1 : ℤ) := by
    intro k
    rw [hh]
    exact Or.inr (Or.inr (Or.inr (by ext <;> simp)))
  have hh' : ∀ k : ℤ,
      |h (y.1 + k + 1, x.2) - h (y.1 + k, x.2)| ≤ (1 : ℤ) := by
    intro k
    rw [hh]
    exact Or.inr (Or.inl (by ext <;> simp))
  have hv' := abs_intSum_le _ 1 hv (x.2 - y.2)
  have hh'' := abs_intSum_le _ 1 hh' (x.1 - y.1)
  simp only [one_mul] at hv' hh''
  calc
    |intSum (fun k => h (y.1, y.2 + k + 1) - h (y.1, y.2 + k)) (x.2 - y.2) +
        intSum (fun k => h (y.1 + k + 1, x.2) - h (y.1 + k, x.2)) (x.1 - y.1)| ≤
      |intSum (fun k => h (y.1, y.2 + k + 1) - h (y.1, y.2 + k)) (x.2 - y.2)| +
      |intSum (fun k => h (y.1 + k + 1, x.2) - h (y.1 + k, x.2)) (x.1 - y.1)| :=
        abs_add_le _ _
    _ ≤ ((x.2 - y.2).natAbs : ℤ) + ((x.1 - y.1).natAbs : ℤ) :=
      add_le_add hv' hh''
    _ = (l1Distance x y : ℤ) := by
      simp only [l1Distance, Nat.cast_add]
      omega

/-- The canonical normalized height has the same deterministic bound. -/
lemma abs_normalizedHeight_sub_le (ω : Environment) (x y : Lattice) :
    |normalizedHeight ω x - normalizedHeight ω y| ≤ (l1Distance x y : ℤ) :=
  abs_height_sub_le_l1Distance (normalizedHeight_oneLipschitz ω) x y

/-- Real-valued form of the deterministic normalized-height bound. -/
lemma abs_heightDifferenceFunction_le (ω : Environment) (x y : Lattice) :
    |heightDifferenceFunction x y ω| ≤ (l1Distance x y : ℝ) := by
  have h := abs_normalizedHeight_sub_le ω x y
  change |(normalizedHeight ω x : ℝ) - (normalizedHeight ω y : ℝ)| ≤ _
  exact_mod_cast h


/-- Every fixed normalized-height evaluation is measurable as a complex
observable. -/
lemma measurable_normalizedHeightComplex (x : Lattice) :
    Measurable (fun ω : Environment => (normalizedHeight ω x : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp (continuous_normalizedHeight_real x).measurable

/-- The backward unit height increment `bⱼ = h(0) - h(-eⱼ)`, viewed in
complex `L²`. -/
def backwardHeightIncrement (j : Axis) (ω : Environment) : ℂ :=
  (normalizedHeight ω 0 : ℂ) - normalizedHeight ω (-step j)

lemma measurable_backwardHeightIncrement (j : Axis) :
    Measurable (backwardHeightIncrement j) :=
  (measurable_normalizedHeightComplex 0).sub
    (measurable_normalizedHeightComplex (-step j))

/-- The second backward increment is literally `arrow 0` (`omega₁`) at
zero. -/
lemma backwardHeightIncrement_one (ω : Environment) :
    backwardHeightIncrement 1 ω = arrow 0 ω 0 := by
  have h := (normalizedHeight_rep ω 0).1
  change (normalizedHeight ω 0 : ℂ) - (normalizedHeight ω (0 - (0, 1)) : ℤ) =
    (ω.omega1 0 : ℂ)
  simp only [normalizedHeight_zero, Int.cast_zero, zero_sub]
  simp only [normalizedHeight_zero, zero_sub] at h
  exact_mod_cast h.symm

/-- The first backward increment is literally minus `arrow 1` (`omega₂`) at
zero; this is the sign which gives the minus in `Phi₂`. -/
lemma backwardHeightIncrement_zero (ω : Environment) :
    backwardHeightIncrement 0 ω = -(arrow 1 ω 0) := by
  have h := (normalizedHeight_rep ω 0).2
  change (normalizedHeight ω 0 : ℂ) - (normalizedHeight ω (0 - (1, 0)) : ℤ) =
    -(ω.omega2 0 : ℂ)
  simp only [normalizedHeight_zero, Int.cast_zero, zero_sub]
  simp only [normalizedHeight_zero, sub_zero, zero_sub] at h
  exact_mod_cast congrArg (fun z : ℤ => -z) h.symm

lemma norm_backwardHeightIncrement (j : Axis) (ω : Environment) :
    ‖backwardHeightIncrement j ω‖ = 1 := by
  fin_cases j
  · change ‖backwardHeightIncrement 0 ω‖ = 1
    rw [backwardHeightIncrement_zero, norm_neg, norm_arrowComplex]
  · change ‖backwardHeightIncrement 1 ω‖ = 1
    rw [backwardHeightIncrement_one, norm_arrowComplex]

/-- The literal bounded backward height increment in the original Hilbert
space. -/
noncomputable def b (D : StationaryModel) (j : Axis) : D.H :=
  D.boundedLp 2 (measurable_backwardHeightIncrement j) 1
    (fun ω => (norm_backwardHeightIncrement j ω).le)

lemma coeFn_b (D : StationaryModel) (j : Axis) :
    b D j =ᵐ[D.π] backwardHeightIncrement j :=
  D.coeFn_boundedLp 2 (measurable_backwardHeightIncrement j) 1 _

/-- Exact pointwise formula for the original horizontal drift. -/
lemma drift_zero_height (ω : Environment) :
    drift 0 ω = (2 : ℂ)⁻¹ *
      (backwardHeightIncrement 1 ω + backwardHeightIncrement 1 (translate (-step 0) ω)) := by
  rw [backwardHeightIncrement_one]
  have hb : backwardHeightIncrement 1 (translate (-step 0) ω) = arrow 0 ω (-step 0) := by
    rw [backwardHeightIncrement_one, arrow_translate]
    simp
  rw [hb]
  simp only [drift, arrow_zero]
  ring

/-- Exact pointwise formula for the original vertical drift, including its
physical minus sign. -/
lemma drift_one_height (ω : Environment) :
    drift 1 ω = -(2 : ℂ)⁻¹ *
      (backwardHeightIncrement 0 ω + backwardHeightIncrement 0 (translate (-step 1) ω)) := by
  rw [backwardHeightIncrement_zero]
  have hb : backwardHeightIncrement 0 (translate (-step 1) ω) = -(arrow 1 ω (-step 1)) := by
    rw [backwardHeightIncrement_zero, arrow_translate]
    simp
  rw [hb]
  simp only [drift, arrow_one]
  ring

/-- `Phi₁ = (b₂ + T_{-e₁}b₂)/2` for the original `StationaryModel.phi`. -/
theorem phi_zero_eq_b (D : StationaryModel) :
    D.phi 0 = (2 : ℂ)⁻¹ • (b D 1 + D.translateL (-step 0) (b D 1)) := by
  apply Lp.ext
  filter_upwards [D.coeFn_phi 0, coeFn_b D 1,
    D.coeFn_translateL (-step 0) (b D 1),
    D.ae_translate (-step 0) (coeFn_b D 1),
    Lp.coeFn_add (b D 1) (D.translateL (-step 0) (b D 1)),
    Lp.coeFn_smul (2 : ℂ)⁻¹ (b D 1 + D.translateL (-step 0) (b D 1))]
    with ω hphi hb htrans hbt hadd hsmul
  rw [hphi, hsmul]
  simp only [Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply, hb, htrans, hbt]
  exact drift_zero_height ω

/-- `Phi₂ = -(b₁ + T_{-e₂}b₁)/2` for the original `StationaryModel.phi`. -/
theorem phi_one_eq_b (D : StationaryModel) :
    D.phi 1 = -((2 : ℂ)⁻¹ • (b D 0 + D.translateL (-step 1) (b D 0))) := by
  apply Lp.ext
  filter_upwards [D.coeFn_phi 1, coeFn_b D 0,
    D.coeFn_translateL (-step 1) (b D 0),
    D.ae_translate (-step 1) (coeFn_b D 0),
    Lp.coeFn_add (b D 0) (D.translateL (-step 1) (b D 0)),
    Lp.coeFn_smul (2 : ℂ)⁻¹ (b D 0 + D.translateL (-step 1) (b D 0)),
    Lp.coeFn_neg ((2 : ℂ)⁻¹ • (b D 0 + D.translateL (-step 1) (b D 0)))]
    with ω hphi hb htrans hbt hadd hsmul hneg
  rw [hphi, hneg]
  simp only [Pi.neg_apply, hsmul, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply,
    hb, htrans, hbt]
  rw [drift_one_height]
  ring

/-- Under the separately stated arrow-reversal hypothesis, the original drift
is unchanged by projection off constants. -/
theorem phi_sub_constant_eq_self (D : StationaryModel)
    (hrev : MeasurePreserving (reverse : Environment → Environment) D.π D.π)
    (i : Axis) : D.phi i - (D.expectation (D.phi i)) • D.one = D.phi i := by
  rw [D.expectation_phi hrev i, zero_smul, sub_zero]

/-- Exact integral representation of the `L²` squared norm. -/
lemma norm_sq_eq_integral_sq {μ : Measure Environment} (v : Lp ℂ 2 μ) :
    ‖v‖ ^ 2 = ∫ ω, ‖v ω‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards with ω
  simp [pow_two]

/-- Both actual backward height increments have unit `L²` norm squared. -/
theorem norm_sq_b (D : StationaryModel) (j : Axis) : ‖b D j‖ ^ 2 = 1 := by
  rw [norm_sq_eq_integral_sq]
  calc
    (∫ ω, ‖b D j ω‖ ^ 2 ∂D.π) = ∫ _ω : Environment, (1 : ℝ) ∂D.π := by
      apply integral_congr_ae
      filter_upwards [coeFn_b D j] with ω hω
      rw [hω, norm_backwardHeightIncrement]
      norm_num
    _ = 1 := by simp


/-- The normalized-height second moment at displacement `z`. -/
noncomputable def V (D : StationaryModel) (z : Lattice) : ℝ :=
  heightSecondMoment D.π z 0

@[simp] lemma V_zero (D : StationaryModel) : V D 0 = 0 := by
  simp [V, heightSecondMoment, heightSecondFunction, heightDifferenceFunction]

lemma integrable_heightDifferenceFunction (D : StationaryModel) (x y : Lattice) :
    Integrable (heightDifferenceFunction x y) D.π := by
  apply Integrable.of_bound (continuous_heightDifferenceFunction x y).measurable.aestronglyMeasurable
    (l1Distance x y : ℝ)
  filter_upwards [] with ω
  rw [Real.norm_eq_abs]
  exact abs_heightDifferenceFunction_le ω x y

lemma integrable_heightSecondFunction (D : StationaryModel) (x y : Lattice) :
    Integrable (heightSecondFunction x y) D.π := by
  apply Integrable.of_bound (continuous_heightSecondFunction x y).measurable.aestronglyMeasurable
    ((l1Distance x y : ℝ) ^ 2)
  filter_upwards [] with ω
  change ‖(heightDifferenceFunction x y ω) ^ 2‖ ≤ ((l1Distance x y : ℝ) ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_heightDifferenceFunction_le ω x y) 2

lemma V_nonneg (D : StationaryModel) (z : Lattice) : 0 ≤ V D z := by
  unfold V heightSecondMoment
  exact MeasureTheory.integral_nonneg (fun ω => sq_nonneg _)

/-- The sharp deterministic quadratic upper bound on every height second
moment. -/
theorem V_le_l1Distance_sq (D : StationaryModel) (z : Lattice) :
    V D z ≤ (l1Distance z 0 : ℝ) ^ 2 := by
  unfold V heightSecondMoment
  calc
    (∫ ω, heightSecondFunction z 0 ω ∂D.π) ≤
        ∫ _ω : Environment, (l1Distance z 0 : ℝ) ^ 2 ∂D.π := by
      apply integral_mono (integrable_heightSecondFunction D z 0) (integrable_const _)
      intro ω
      change (heightDifferenceFunction z 0 ω) ^ 2 ≤ (l1Distance z 0 : ℝ) ^ 2
      simpa only [sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_heightDifferenceFunction_le ω z 0) 2
    _ = (l1Distance z 0 : ℝ) ^ 2 := by simp

/-- Exact translation covariance of the real normalized-height square. -/
lemma heightSecondFunction_translate (x y z : Lattice) (ω : Environment) :
    heightSecondFunction x y (translate z ω) = heightSecondFunction (x + z) (y + z) ω := by
  simp only [heightSecondFunction, heightDifferenceFunction, normalizedHeight_translate]
  rw [add_comm y z]
  push_cast
  ring

lemma heightSecondMoment_translate (D : StationaryModel) (x y z : Lattice) :
    heightSecondMoment D.π x y = heightSecondMoment D.π (x + z) (y + z) := by
  unfold heightSecondMoment
  calc
    (∫ ω, heightSecondFunction x y ω ∂D.π) =
        ∫ ω, heightSecondFunction x y (translate z ω) ∂D.π :=
      (MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z)
        (heightSecondFunction x y)).symm
    _ = ∫ ω, heightSecondFunction (x + z) (y + z) ω ∂D.π := by
      apply integral_congr_ae
      filter_upwards [] with ω
      exact heightSecondFunction_translate x y z ω

/-- Stationarity identifies every height-difference second moment with `V` at
the displacement, including the re-anchoring subtraction. -/
theorem heightSecondMoment_eq_V (D : StationaryModel) (x y : Lattice) :
    heightSecondMoment D.π x y = V D (x - y) := by
  have h := heightSecondMoment_translate D x y (-y)
  simpa only [add_neg_cancel, sub_eq_add_neg, V] using h

/-- Reversing the two endpoints and then re-anchoring proves displacement
symmetry; no arrow-reversal invariance of the law is needed here. -/
theorem V_sub_comm (D : StationaryModel) (x y : Lattice) :
    V D (x - y) = V D (y - x) := by
  rw [← heightSecondMoment_eq_V, ← heightSecondMoment_eq_V]
  unfold heightSecondMoment
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [heightSecondFunction, heightDifferenceFunction]
  ring

@[simp] lemma V_neg (D : StationaryModel) (z : Lattice) : V D (-z) = V D z := by
  simpa only [zero_sub, sub_zero] using V_sub_comm D 0 z

/-- A fixed normalized-height increment as a complex function. -/
def heightObservable (z : Lattice) (ω : Environment) : ℂ :=
  (heightDifferenceFunction z 0 ω : ℂ)

lemma measurable_heightObservable (z : Lattice) : Measurable (heightObservable z) :=
  Complex.continuous_ofReal.measurable.comp
    (continuous_heightDifferenceFunction z 0).measurable

lemma norm_heightObservable (z : Lattice) (ω : Environment) :
    ‖heightObservable z ω‖ ≤ (l1Distance z 0 : ℝ) := by
  rw [heightObservable, Complex.norm_real, Real.norm_eq_abs]
  exact abs_heightDifferenceFunction_le ω z 0

/-- The bounded `L²` representative of `h(z)-h(0)`. -/
noncomputable def heightLp (D : StationaryModel) (z : Lattice) : D.H :=
  D.boundedLp 2 (measurable_heightObservable z) (l1Distance z 0 : ℝ)
    (norm_heightObservable z)

lemma coeFn_heightLp (D : StationaryModel) (z : Lattice) :
    heightLp D z =ᵐ[D.π] heightObservable z :=
  D.coeFn_boundedLp 2 (measurable_heightObservable z) (l1Distance z 0 : ℝ)
    (norm_heightObservable z)

/-- Norm-squared/second-moment dictionary for the bounded `L²` representative. -/
theorem norm_sq_heightLp (D : StationaryModel) (z : Lattice) :
    ‖heightLp D z‖ ^ 2 = V D z := by
  rw [norm_sq_eq_integral_sq]
  unfold V heightSecondMoment
  calc
    (∫ ω, ‖heightLp D z ω‖ ^ 2 ∂D.π) =
        ∫ ω, heightSecondFunction z 0 ω ∂D.π := by
      apply integral_congr_ae
      filter_upwards [coeFn_heightLp D z] with ω hω
      rw [hω]
      simp [heightObservable, heightSecondFunction, Real.norm_eq_abs, sq_abs]

@[simp] lemma heightLp_zero (D : StationaryModel) : heightLp D 0 = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_heightLp D 0] with ω hω
  rw [hω]
  simp [heightObservable, heightDifferenceFunction]

/-- The exact cocycle relation `T_w H_z = H_{z+w}-H_w`. -/
theorem translate_heightLp (D : StationaryModel) (z w : Lattice) :
    D.translateL w (heightLp D z) = heightLp D (z + w) - heightLp D w := by
  apply Lp.ext
  filter_upwards [D.coeFn_translateL w (heightLp D z),
    D.ae_translate w (coeFn_heightLp D z), coeFn_heightLp D (z + w),
    coeFn_heightLp D w, Lp.coeFn_sub (heightLp D (z + w)) (heightLp D w)]
    with ω htrans hz hzw hw hsub
  rw [htrans, hsub]
  simp only [Pi.sub_apply, hz, hzw, hw, heightObservable, heightDifferenceFunction,
    normalizedHeight_translate]
  simp only [normalizedHeight_zero, Int.cast_zero, Complex.ofReal_sub]
  push_cast
  ring

/-- The backward increment is minus the increment from the origin to `-eⱼ`. -/
lemma b_eq_neg_heightLp (D : StationaryModel) (j : Axis) :
    b D j = -heightLp D (-step j) := by
  apply Lp.ext
  filter_upwards [coeFn_b D j, coeFn_heightLp D (-step j),
    Lp.coeFn_neg (heightLp D (-step j))] with ω hb hh hneg
  rw [hb, hneg]
  simp only [Pi.neg_apply, hh, heightObservable, heightDifferenceFunction,
    backwardHeightIncrement, normalizedHeight_zero, Int.cast_zero]
  push_cast
  ring

/-- The positive unit height increment is the translated backward increment. -/
lemma heightLp_step_eq_translate_b (D : StationaryModel) (j : Axis) :
    heightLp D (step j) = D.translateL (step j) (b D j) := by
  have h := translate_heightLp D (-step j) (step j)
  rw [show -step j + step j = 0 by abel, heightLp_zero] at h
  rw [b_eq_neg_heightLp, map_neg, h]
  simp

/-- `T_z bⱼ = H_z-H_{z-eⱼ}` with the exact re-anchor sign. -/
theorem translate_b_eq_heightLp_sub (D : StationaryModel) (j : Axis) (z : Lattice) :
    D.translateL z (b D j) = heightLp D z - heightLp D (z - step j) := by
  have h := translate_heightLp D (-step j) z
  rw [b_eq_neg_heightLp, map_neg, h]
  abel

/-- The forward height increment decomposition in the same convention. -/
theorem heightLp_add_step (D : StationaryModel) (j : Axis) (z : Lattice) :
    heightLp D (z + step j) = heightLp D z + D.translateL (z + step j) (b D j) := by
  have h := translate_heightLp D (step j) z
  have hb := heightLp_step_eq_translate_b D j
  rw [hb, D.translateL_apply_translateL] at h
  rw [h]
  abel

/-- Translations preserve the complex inner product (not only its real part). -/
lemma inner_translateL_pair (D : StationaryModel) (z : Lattice) (w v : D.H) :
    ⟪D.translateL z w, D.translateL z v⟫_ℂ = ⟪w, v⟫_ℂ := by
  rw [← (D.translateL z).adjoint_inner_right, D.adjoint_translateL,
    D.translateL_neg_apply]


/-- Appendix B's exact covariance/second-difference identity for each actual
backward height increment.  The real part is essential: the ambient Hilbert
space is complex, while the observables are real-valued. -/
theorem two_re_inner_b_translate (D : StationaryModel) (j : Axis) (z : Lattice) :
    2 * re ⟪b D j, D.translateL z (b D j)⟫_ℂ =
      V D (z + step j) + V D (z - step j) - 2 * V D z := by
  let H : D.H := heightLp D z
  let Hm : D.H := heightLp D (z - step j)
  let bb : D.H := b D j
  let Tb : D.H := D.translateL z bb
  let Tplus : D.H := D.translateL (z + step j) bb
  have hm : Hm = H - Tb := by
    dsimp [Hm, H, Tb]
    rw [translate_b_eq_heightLp_sub]
    abel
  have hp : heightLp D (z + step j) = H + Tplus := by
    exact heightLp_add_step D j z
  have hdecomp : H = Hm + Tb := by rw [hm]; abel
  have hcocycle : D.translateL (-step j) H = Hm + bb := by
    dsimp [H, Hm, bb]
    calc
      D.translateL (-step j) (heightLp D z) =
          heightLp D (z + -step j) - heightLp D (-step j) :=
        translate_heightLp D z (-step j)
      _ = heightLp D (z - step j) + b D j := by
        rw [b_eq_neg_heightLp]
        abel
  have htrans : D.translateL (-step j) Tplus = Tb := by
    dsimp [Tplus, Tb]
    rw [D.translateL_apply_translateL]
    congr 2
    abel
  have hinner := inner_translateL_pair D (-step j) H Tplus
  rw [hcocycle, htrans, inner_add_left] at hinner
  have hcross : re ⟪H, Tplus⟫_ℂ = re ⟪Hm, Tb⟫_ℂ + re ⟪bb, Tb⟫_ℂ := by
    calc
      re ⟪H, Tplus⟫_ℂ = re (⟪Hm, Tb⟫_ℂ + ⟪bb, Tb⟫_ℂ) :=
        congrArg RCLike.re hinner.symm
      _ = re ⟪Hm, Tb⟫_ℂ + re ⟪bb, Tb⟫_ℂ := by simp
  have hzero : re ⟪H, Tb⟫_ℂ = re ⟪Hm, Tb⟫_ℂ + 1 := by
    calc
      re ⟪H, Tb⟫_ℂ = re ⟪Hm + Tb, Tb⟫_ℂ := by rw [← hdecomp]
      _ = re ⟪Hm, Tb⟫_ℂ + re ⟪Tb, Tb⟫_ℂ := by
        rw [inner_add_left, map_add]
      _ = re ⟪Hm, Tb⟫_ℂ + ‖Tb‖ ^ 2 := by rw [inner_self_eq_norm_sq]
      _ = re ⟪Hm, Tb⟫_ℂ + 1 := by
        dsimp [Tb, bb]
        rw [D.norm_translateL, norm_sq_b]
  have hpNorm : V D (z + step j) = V D z + 2 * re ⟪H, Tplus⟫_ℂ + 1 := by
    rw [← norm_sq_heightLp, hp, norm_add_sq (𝕜 := ℂ), D.norm_translateL]
    dsimp [H]
    rw [norm_sq_heightLp]
    dsimp [Tplus, bb]
    rw [norm_sq_b]
  have hmNorm : V D (z - step j) = V D z - 2 * re ⟪H, Tb⟫_ℂ + 1 := by
    rw [← norm_sq_heightLp]
    change ‖Hm‖ ^ 2 = V D z - 2 * re ⟪H, Tb⟫_ℂ + 1
    rw [hm, norm_sub_sq (𝕜 := ℂ)]
    dsimp [H]
    rw [norm_sq_heightLp]
    dsimp [Tb, bb]
    rw [D.norm_translateL, norm_sq_b]
  rw [hpNorm, hmNorm]
  dsimp [H, Tplus, Tb, bb] at hcross hzero ⊢
  linarith


/-- One nearest-neighbor averaging step on scalar functions on the lattice. -/
noncomputable def latticeAverage (F : Lattice → ℝ) (z : Lattice) : ℝ :=
  (1 / 4 : ℝ) * ∑ j : Axis, (F (z + step j) + F (z - step j))

/-- The two covariance terms sum to the normalized lattice Laplacian, with the
same factor `2` as Appendix B. -/
theorem sum_re_inner_b_translate (D : StationaryModel) (z : Lattice) :
    (∑ j : Axis, re ⟪b D j, D.translateL z (b D j)⟫_ℂ) =
      2 * (latticeAverage (V D) z - V D z) := by
  have h0 := two_re_inner_b_translate D 0 z
  have h1 := two_re_inner_b_translate D 1 z
  rw [Fin.sum_univ_two]
  unfold latticeAverage
  rw [Fin.sum_univ_two]
  linarith

lemma l1Distance_comm (x y : Lattice) : l1Distance x y = l1Distance y x := by
  unfold l1Distance
  have h1 : x.1 - y.1 = -(y.1 - x.1) := by ring
  have h2 : x.2 - y.2 = -(y.2 - x.2) := by ring
  rw [h1, h2, Int.natAbs_neg, Int.natAbs_neg, Nat.add_comm]

lemma l1Distance_triangle (x y z : Lattice) :
    l1Distance x z ≤ l1Distance x y + l1Distance y z := by
  unfold l1Distance
  have h1 : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by ring
  have h2 : x.2 - z.2 = (x.2 - y.2) + (y.2 - z.2) := by ring
  rw [h1, h2]
  have hx := Int.natAbs_add_le (x.1 - y.1) (y.1 - z.1)
  have hy := Int.natAbs_add_le (x.2 - y.2) (y.2 - z.2)
  omega

lemma l1Distance_eq_one_of_adjacent {x y : Lattice} (h : Adjacent x y) :
    l1Distance x y = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [l1Distance]

/-- An actual finite nearest-neighbor path on the square lattice.  The indices
record the source, endpoint, and exact number of unit steps. -/
inductive SimpleWalkPath : ℕ → Lattice → Lattice → Prop where
  | zero (x : Lattice) : SimpleWalkPath 0 x x
  | cons {n : ℕ} {x y z : Lattice} (p : SimpleWalkPath n x y)
      (hstep : Adjacent y z) : SimpleWalkPath (n + 1) x z

/-- Every actual `n`-step lattice path has displacement at most `n` in the
Manhattan metric. -/
lemma l1Distance_le_of_simpleWalkPath {n : ℕ} {x y : Lattice}
    (p : SimpleWalkPath n x y) : l1Distance y x ≤ n := by
  induction p with
  | zero x => simp [l1Distance]
  | @cons n x y z p hstep ih =>
      calc
        l1Distance z x ≤ l1Distance z y + l1Distance y x := l1Distance_triangle z y x
        _ ≤ 1 + n := by
          apply add_le_add _ ih
          rw [l1Distance_comm]
          exact le_of_eq (l1Distance_eq_one_of_adjacent hstep)
        _ = n + 1 := Nat.add_comm 1 n

/-- The pointwise-in-path `n²` estimate for the height second moment.  This is
not a statement about independence or about a random-walk measure. -/
theorem abs_V_sub_le_sq_of_simpleWalkPath (D : StationaryModel) {n : ℕ}
    {x y : Lattice} (p : SimpleWalkPath n x y) :
    |V D (y - x)| ≤ (n : ℝ) ^ 2 := by
  rw [abs_of_nonneg (V_nonneg D (y - x))]
  have hd : (l1Distance y x : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast l1Distance_le_of_simpleWalkPath p
  calc
    V D (y - x) ≤ (l1Distance (y - x) 0 : ℝ) ^ 2 := V_le_l1Distance_sq D (y - x)
    _ = (l1Distance y x : ℝ) ^ 2 := by simp [l1Distance]
    _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2

end ReversibleHeight
end StationaryModel
end InfiniteVolume
end SquareIce
