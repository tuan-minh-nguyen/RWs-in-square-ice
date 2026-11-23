import SquareIce.InfiniteVolume.Basic

/-!
# The full-plane environment generator and its local drift

The positive and backward operators below are the actual jump operators.  In
particular, they are not replaced by their difference.  All formulas are
proved for an arbitrary `StationaryModel`; this is not a construction of the
square-ice Gibbs measure and not a proof of the infinite-volume main theorem.
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace SquareIce
namespace InfiniteVolume
namespace StationaryModel

variable (D : StationaryModel)

/-- Forward rate in the quenched generator `(1 + ωᵢ(0))/2`. -/
noncomputable def forwardRate (i : Axis) (ω : Environment) : ℂ :=
  (1 + (arrow i ω 0 : ℂ)) / 2

/-- Backward rate `(1 - ωᵢ(-eᵢ))/2`. -/
noncomputable def backwardRate (i : Axis) (ω : Environment) : ℂ :=
  (1 - (arrow i ω (-step i) : ℂ)) / 2

/-- The local drift `(ωᵢ(0) + ωᵢ(-eᵢ))/2`. -/
noncomputable def drift (i : Axis) (ω : Environment) : ℂ :=
  ((arrow i ω 0 : ℂ) + (arrow i ω (-step i) : ℂ)) / 2

lemma measurable_forwardRate (i : Axis) : Measurable (forwardRate i) := by
  exact (measurable_const.add (measurable_arrowComplex i 0)).div_const 2

lemma measurable_backwardRate (i : Axis) : Measurable (backwardRate i) := by
  exact (measurable_const.sub (measurable_arrowComplex i (-step i))).div_const 2

lemma measurable_drift (i : Axis) : Measurable (drift i) := by
  exact ((measurable_arrowComplex i 0).add
    (measurable_arrowComplex i (-step i))).div_const 2

lemma norm_arrowComplex (i : Axis) (ω : Environment) (x : Lattice) :
    ‖(arrow i ω x : ℂ)‖ = 1 := by
  rcases arrow_pm i ω x with h | h <;> simp [h]

lemma forwardRate_zero_or_one (i : Axis) (ω : Environment) :
    forwardRate i ω = 0 ∨ forwardRate i ω = 1 := by
  rcases arrow_pm i ω 0 with h | h
  · right
    simp [forwardRate, h]
  · left
    simp [forwardRate, h]

lemma backwardRate_zero_or_one (i : Axis) (ω : Environment) :
    backwardRate i ω = 0 ∨ backwardRate i ω = 1 := by
  rcases arrow_pm i ω (-step i) with h | h
  · left
    simp [backwardRate, h]
  · right
    simp [backwardRate, h]

lemma norm_forwardRate (i : Axis) (ω : Environment) : ‖forwardRate i ω‖ ≤ 1 := by
  rcases forwardRate_zero_or_one i ω with h | h <;> simp [h]

lemma norm_backwardRate (i : Axis) (ω : Environment) : ‖backwardRate i ω‖ ≤ 1 := by
  rcases backwardRate_zero_or_one i ω with h | h <;> simp [h]

lemma norm_drift (i : Axis) (ω : Environment) : ‖drift i ω‖ ≤ 1 := by
  rw [drift, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h := norm_add_le (arrow i ω 0 : ℂ) (arrow i ω (-step i) : ℂ)
  rw [norm_arrowComplex, norm_arrowComplex] at h
  linarith

/-- Forward rate as a bounded multiplier. -/
noncomputable def forwardMultiplier (i : Axis) : Lp ℂ ∞ D.π :=
  D.boundedLp ∞ (measurable_forwardRate i) 1 (norm_forwardRate i)

/-- Backward rate as a bounded multiplier. -/
noncomputable def backwardMultiplier (i : Axis) : Lp ℂ ∞ D.π :=
  D.boundedLp ∞ (measurable_backwardRate i) 1 (norm_backwardRate i)

/-- Local drift as an element of the complete complex Hilbert space. -/
noncomputable def phi (i : Axis) : D.H :=
  D.boundedLp 2 (measurable_drift i) 1 (norm_drift i)

/-- The actual positive jump operator, including its rate, not merely the
positive-minus-backward drift difference. -/
noncomputable def B (i : Axis) : D.H →L[ℂ] D.H :=
  (D.mulL (D.forwardMultiplier i)).comp (D.translateL (step i))

/-- The actual backward jump operator, including its rate. -/
noncomputable def C (i : Axis) : D.H →L[ℂ] D.H :=
  (D.mulL (D.backwardMultiplier i)).comp (D.translateL (-step i))

/-- The full bounded environment generator `(eq:def.G)`. -/
noncomputable def G : D.H →L[ℂ] D.H :=
  ∑ i : Axis,
    ((D.B i - D.mulL (D.forwardMultiplier i)) +
      (D.C i - D.mulL (D.backwardMultiplier i)))

lemma coeFn_B (i : Axis) (v : D.H) :
    D.B i v =ᵐ[D.π] fun ω => forwardRate i ω * v (translate (step i) ω) := by
  filter_upwards [D.coeFn_mulL (D.forwardMultiplier i) (D.translateL (step i) v),
    D.coeFn_boundedLp ∞ (measurable_forwardRate i) 1 (norm_forwardRate i),
    D.coeFn_translateL (step i) v] with ω hmul hrate htrans
  change D.mulL (D.forwardMultiplier i) (D.translateL (step i) v) ω = _
  rw [hmul, (show D.forwardMultiplier i ω = forwardRate i ω from hrate), htrans]

lemma coeFn_C (i : Axis) (v : D.H) :
    D.C i v =ᵐ[D.π] fun ω => backwardRate i ω * v (translate (-step i) ω) := by
  filter_upwards [D.coeFn_mulL (D.backwardMultiplier i) (D.translateL (-step i) v),
    D.coeFn_boundedLp ∞ (measurable_backwardRate i) 1 (norm_backwardRate i),
    D.coeFn_translateL (-step i) v] with ω hmul hrate htrans
  change D.mulL (D.backwardMultiplier i) (D.translateL (-step i) v) ω = _
  rw [hmul, (show D.backwardMultiplier i ω = backwardRate i ω from hrate), htrans]

lemma coeFn_forwardMultiplier (i : Axis) (v : D.H) :
    D.mulL (D.forwardMultiplier i) v =ᵐ[D.π] fun ω => forwardRate i ω * v ω := by
  filter_upwards [D.coeFn_mulL (D.forwardMultiplier i) v,
    D.coeFn_boundedLp ∞ (measurable_forwardRate i) 1 (norm_forwardRate i)] with ω hmul hrate
  rw [hmul, (show D.forwardMultiplier i ω = forwardRate i ω from hrate)]

lemma coeFn_backwardMultiplier (i : Axis) (v : D.H) :
    D.mulL (D.backwardMultiplier i) v =ᵐ[D.π] fun ω => backwardRate i ω * v ω := by
  filter_upwards [D.coeFn_mulL (D.backwardMultiplier i) v,
    D.coeFn_boundedLp ∞ (measurable_backwardRate i) 1 (norm_backwardRate i)] with ω hmul hrate
  rw [hmul, (show D.backwardMultiplier i ω = backwardRate i ω from hrate)]

lemma coeFn_phi (i : Axis) : D.phi i =ᵐ[D.π] drift i :=
  D.coeFn_boundedLp 2 (measurable_drift i) 1 (norm_drift i)

lemma coeFn_one : D.one =ᵐ[D.π] fun _ : Environment => (1 : ℂ) :=
  Lp.coeFn_const 2 D.π 1

/-- Almost-everywhere action of one coordinate of the generator. -/
lemma coeFn_G_coordinate (i : Axis) (v : D.H) :
    (((D.B i - D.mulL (D.forwardMultiplier i)) +
      (D.C i - D.mulL (D.backwardMultiplier i))) v : D.H) =ᵐ[D.π] fun ω =>
      forwardRate i ω * (v (translate (step i) ω) - v ω) +
        backwardRate i ω * (v (translate (-step i) ω) - v ω) := by
  filter_upwards [
    Lp.coeFn_add
      ((D.B i - D.mulL (D.forwardMultiplier i)) v)
      ((D.C i - D.mulL (D.backwardMultiplier i)) v),
    Lp.coeFn_sub (D.B i v) (D.mulL (D.forwardMultiplier i) v),
    Lp.coeFn_sub (D.C i v) (D.mulL (D.backwardMultiplier i) v),
    D.coeFn_B i v, D.coeFn_forwardMultiplier i v,
    D.coeFn_C i v, D.coeFn_backwardMultiplier i v] with ω hadd hfsub hcsub hb hf hc hbw
  change ((D.B i v - D.mulL (D.forwardMultiplier i) v) +
    (D.C i v - D.mulL (D.backwardMultiplier i) v)) ω = _
  simp only [sub_apply] at hadd
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hfsub, hcsub]
  simp only [Pi.sub_apply]
  rw [hb, hf, hc, hbw]
  ring

/-- Pointwise action of the bounded generator, almost everywhere. -/
lemma coeFn_G (v : D.H) : D.G v =ᵐ[D.π] fun ω =>
    ∑ i : Axis,
      (forwardRate i ω * (v (translate (step i) ω) - v ω) +
        backwardRate i ω * (v (translate (-step i) ω) - v ω)) := by
  unfold G
  rw [Fin.sum_univ_two]
  simp only [add_apply]
  filter_upwards [Lp.coeFn_add
      (((D.B 0 - D.mulL (D.forwardMultiplier 0)) +
        (D.C 0 - D.mulL (D.backwardMultiplier 0))) v)
      (((D.B 1 - D.mulL (D.forwardMultiplier 1)) +
        (D.C 1 - D.mulL (D.backwardMultiplier 1))) v),
    D.coeFn_G_coordinate 0 v, D.coeFn_G_coordinate 1 v] with ω hadd hzero hone
  change ((((D.B 0 - D.mulL (D.forwardMultiplier 0)) +
        (D.C 0 - D.mulL (D.backwardMultiplier 0))) v) +
      (((D.B 1 - D.mulL (D.forwardMultiplier 1)) +
        (D.C 1 - D.mulL (D.backwardMultiplier 1))) v)) ω = _
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hzero, hone, Fin.sum_univ_two]


/-- Pull an almost-everywhere property back through a translation. -/
lemma ae_translate (z : Lattice) {P : Environment → Prop}
    (h : ∀ᵐ ω ∂D.π, P ω) : ∀ᵐ ω ∂D.π, P (translate z ω) :=
  (D.stationary z).quasiMeasurePreserving.tendsto_ae.eventually h

lemma one_at_translate (z : Lattice) :
    ∀ᵐ ω ∂D.π, D.one (translate z ω) = 1 :=
  D.ae_translate z D.coeFn_one

@[simp] lemma translateL_one (z : Lattice) : D.translateL z D.one = D.one := by
  apply Lp.ext
  filter_upwards [D.coeFn_translateL z D.one, D.coeFn_one,
    D.one_at_translate z] with ω htrans hone honez
  rw [htrans, honez, hone]

/-- Conservation of the actual bounded generator. -/
@[simp] lemma G_one : D.G D.one = 0 := by
  apply Lp.ext
  filter_upwards [D.coeFn_G D.one, D.coeFn_one,
    D.one_at_translate (step 0), D.one_at_translate (step 1),
    D.one_at_translate (-step 0), D.one_at_translate (-step 1),
    Lp.coeFn_zero ℂ 2 D.π] with ω hG hone hzero honep hmzero hmone hz
  rw [hG, hz]
  simp only [Fin.sum_univ_two, hzero, honep, hmzero, hmone, hone, Pi.zero_apply]
  ring

/-- The two jump operators on constants produce precisely the local drift. -/
lemma B_sub_C_one (i : Axis) : (D.B i - D.C i) D.one = D.phi i := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (D.B i D.one) (D.C i D.one),
    D.coeFn_B i D.one, D.coeFn_C i D.one, D.coeFn_phi i,
    D.one_at_translate (step i), D.one_at_translate (-step i)] with ω hsub hb hc hphi hp hm
  change (D.B i D.one - D.C i D.one) ω = D.phi i ω
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hb, hc, hphi, hp, hm]
  unfold forwardRate backwardRate drift
  ring

lemma integral_B (i : Axis) (v : D.H) :
    D.expectation (D.B i v) =
      ∫ ω, (((1 + (arrow i ω (-step i) : ℂ)) / 2) * v ω) ∂D.π := by
  rw [D.expectation_apply, integral_congr_ae (D.coeFn_B i v),
    D.integral_mul_translate (step i) (forwardRate i) (fun ω => v ω)]
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [forwardRate, arrow_translate, zero_add]

lemma integral_C (i : Axis) (v : D.H) :
    D.expectation (D.C i v) =
      ∫ ω, (((1 - (arrow i ω 0 : ℂ)) / 2) * v ω) ∂D.π := by
  rw [D.expectation_apply, integral_congr_ae (D.coeFn_C i v),
    D.integral_mul_translate (-step i) (backwardRate i) (fun ω => v ω)]
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [backwardRate, arrow_translate, neg_neg, neg_add_cancel]

lemma integral_forwardMultiplier (i : Axis) (v : D.H) :
    D.expectation (D.mulL (D.forwardMultiplier i) v) =
      ∫ ω, forwardRate i ω * v ω ∂D.π := by
  rw [D.expectation_apply]
  exact integral_congr_ae (D.coeFn_forwardMultiplier i v)

lemma integral_backwardMultiplier (i : Axis) (v : D.H) :
    D.expectation (D.mulL (D.backwardMultiplier i) v) =
      ∫ ω, backwardRate i ω * v ω ∂D.π := by
  rw [D.expectation_apply]
  exact integral_congr_ae (D.coeFn_backwardMultiplier i v)

lemma integrable_bounded_mul {a : Environment → ℂ} (ha : Measurable a)
    (c : ℝ) (hc : ∀ ω, ‖a ω‖ ≤ c) (v : D.H) :
    Integrable (fun ω => a ω * v ω) D.π := by
  have ha2 : MemLp a 2 D.π :=
    MemLp.of_bound ha.aestronglyMeasurable c (ae_of_all _ hc)
  change Integrable (a * (fun ω => v ω)) D.π
  exact ha2.integrable_mul (Lp.memLp v)

lemma integrable_bounded_mul_translate {a : Environment → ℂ} (ha : Measurable a)
    (c : ℝ) (hc : ∀ ω, ‖a ω‖ ≤ c) (z : Lattice) (v : D.H) :
    Integrable (fun ω => a ω * v (translate z ω)) D.π := by
  have ha2 : MemLp a 2 D.π :=
    MemLp.of_bound ha.aestronglyMeasurable c (ae_of_all _ hc)
  have hv2 : MemLp (fun ω => v (translate z ω)) 2 D.π :=
    (Lp.memLp v).comp_measurePreserving (D.stationary z)
  change Integrable (a * ((fun ω => v ω) ∘ translate z)) D.π
  exact ha2.integrable_mul hv2

lemma measurable_plusDrift (i : Axis) :
    Measurable (fun ω : Environment => (1 + (arrow i ω (-step i) : ℂ)) / 2) :=
  (measurable_const.add (measurable_arrowComplex i (-step i))).div_const 2

lemma norm_plusDrift (i : Axis) (ω : Environment) :
    ‖(1 + (arrow i ω (-step i) : ℂ)) / 2‖ ≤ 1 := by
  rcases arrow_pm i ω (-step i) with h | h <;> simp [h]

lemma measurable_minusDrift (i : Axis) :
    Measurable (fun ω : Environment => (1 - (arrow i ω 0 : ℂ)) / 2) :=
  (measurable_const.sub (measurable_arrowComplex i 0)).div_const 2

lemma norm_minusDrift (i : Axis) (ω : Environment) :
    ‖(1 - (arrow i ω 0 : ℂ)) / 2‖ ≤ 1 := by
  rcases arrow_pm i ω 0 with h | h <;> simp [h]

lemma integrable_plusDrift_mul (i : Axis) (v : D.H) :
    Integrable (fun ω => (((1 + (arrow i ω (-step i) : ℂ)) / 2) * v ω)) D.π :=
  D.integrable_bounded_mul (measurable_plusDrift i) 1 (norm_plusDrift i) v

lemma integrable_minusDrift_mul (i : Axis) (v : D.H) :
    Integrable (fun ω => (((1 - (arrow i ω 0 : ℂ)) / 2) * v ω)) D.π :=
  D.integrable_bounded_mul (measurable_minusDrift i) 1 (norm_minusDrift i) v

lemma conj_drift (i : Axis) (ω : Environment) :
    starRingEnd ℂ (drift i ω) = drift i ω := by
  unfold drift
  rw [map_div₀, map_add, Complex.conj_ofNat, map_intCast, map_intCast]

/-- **Translation compensation (`eq:G.first.mean`).** -/
theorem mean_B_sub_C (i : Axis) (v : D.H) :
    D.expectation ((D.B i - D.C i) v) = inner ℂ (D.phi i) v := by
  rw [sub_apply, map_sub, D.integral_B, D.integral_C]
  rw [← integral_sub (D.integrable_plusDrift_mul i v)
    (D.integrable_minusDrift_mul i v)]
  have hpoint : (fun ω =>
      (((1 + (arrow i ω (-step i) : ℂ)) / 2) * v ω -
        ((1 - (arrow i ω 0 : ℂ)) / 2) * v ω)) =ᵐ[D.π]
      (fun ω => drift i ω * v ω) := by
    filter_upwards [] with ω
    unfold drift
    ring
  rw [integral_congr_ae hpoint, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.coeFn_phi i] with ω hω
  simp only [RCLike.inner_apply, hω, conj_drift]
  ring

/-- One coordinate contributes the corresponding discrete divergence. -/
lemma expectation_G_coordinate (i : Axis) (v : D.H) :
    D.expectation
      (((D.B i - D.mulL (D.forwardMultiplier i)) +
        (D.C i - D.mulL (D.backwardMultiplier i))) v) =
      ∫ ω, (((arrow i ω (-step i) : ℂ) - (arrow i ω 0 : ℂ)) * v ω) ∂D.π := by
  simp only [add_apply, sub_apply,
    map_add, map_sub]
  rw [D.integral_B, D.integral_C, D.integral_forwardMultiplier,
    D.integral_backwardMultiplier]
  have hA := D.integrable_plusDrift_mul i v
  have hF := D.integrable_bounded_mul_translate (measurable_forwardRate i)
    1 (norm_forwardRate i) 0 v
  have hC := D.integrable_minusDrift_mul i v
  have hW := D.integrable_bounded_mul_translate (measurable_backwardRate i)
    1 (norm_backwardRate i) 0 v
  simp only [translate_zero] at hF hW
  calc
    _ = ∫ ω, (((1 + (arrow i ω (-step i) : ℂ)) / 2 * v ω - forwardRate i ω * v ω) +
        (((1 - (arrow i ω 0 : ℂ)) / 2 * v ω - backwardRate i ω * v ω))) ∂D.π := by
      exact (congrArg₂ (· + ·) (integral_sub hA hF) (integral_sub hC hW)).symm.trans
        (integral_add (hA.sub hF) (hC.sub hW)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      unfold forwardRate backwardRate
      ring

lemma measurable_arrowDivergence (i : Axis) :
    Measurable (fun ω : Environment => (arrow i ω (-step i) : ℂ) - (arrow i ω 0 : ℂ)) :=
  (measurable_arrowComplex i (-step i)).sub (measurable_arrowComplex i 0)

lemma norm_arrowDivergence (i : Axis) (ω : Environment) :
    ‖(arrow i ω (-step i) : ℂ) - (arrow i ω 0 : ℂ)‖ ≤ 2 := by
  calc
    _ ≤ ‖(arrow i ω (-step i) : ℂ)‖ + ‖(arrow i ω 0 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_arrowComplex, norm_arrowComplex]; norm_num

lemma integrable_arrowDivergence_mul (i : Axis) (v : D.H) :
    Integrable (fun ω => (((arrow i ω (-step i) : ℂ) - (arrow i ω 0 : ℂ)) * v ω)) D.π :=
  D.integrable_bounded_mul (measurable_arrowDivergence i) 2 (norm_arrowDivergence i) v

/-- The ice rule at the origin in complex scalar form. -/
lemma sum_arrowDivergence (ω : Environment) :
    (∑ i : Axis, ((arrow i ω (-step i) : ℂ) - (arrow i ω 0 : ℂ))) = 0 := by
  have h := ω.ice 0
  simp only [step_zero, step_one, arrow_zero, arrow_one, Fin.sum_univ_two]
  have h' : (ω.omega1 0 : ℂ) - (ω.omega1 (0 - (1, 0)) : ℂ) +
      ((ω.omega2 0 : ℂ) - (ω.omega2 (0 - (0, 1)) : ℂ)) = 0 := by
    exact_mod_cast h
  simp only [zero_sub] at h'
  linear_combination -h'

/-- The stationary full-plane law is invariant for the environment generator.
The two coordinate divergences cancel by the ice rule; they need not vanish
separately. -/
theorem expectation_G (v : D.H) : D.expectation (D.G v) = 0 := by
  unfold G
  simp only [sum_apply, map_sum, D.expectation_G_coordinate]
  calc
    (∑ i : Axis, ∫ ω, (((arrow i ω (-step i) : ℂ) - (arrow i ω 0 : ℂ)) * v ω) ∂D.π) =
        ∫ ω, ∑ i : Axis, (((arrow i ω (-step i) : ℂ) - (arrow i ω 0 : ℂ)) * v ω) ∂D.π := by
      simpa using (integral_finsetSum Finset.univ
        (fun i (_ : i ∈ Finset.univ) => D.integrable_arrowDivergence_mul i v)).symm
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [] with ω
      rw [← Finset.sum_mul]
      change (∑ i : Axis, ((arrow i ω (-step i) : ℂ) - (arrow i ω 0 : ℂ))) * v ω = 0
      rw [sum_arrowDivergence, zero_mul]


/-- The continuous complex-bilinear correlation used in the Green--Kubo
formula.  It is deliberately not defined by conjugating its first argument. -/
noncomputable def correlation : D.H →L[ℂ] (D.H →L[ℂ] ℂ) :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing D.π 2 2

lemma correlation_apply (f v : D.H) :
    D.correlation f v = ∫ ω, f ω * v ω ∂D.π := by
  exact (ContinuousLinearMap.mul ℂ ℂ).lpPairing_eq_integral f v

lemma inner_phi_eq_correlation (i : Axis) (v : D.H) :
    inner ℂ (D.phi i) v = D.correlation (D.phi i) v := by
  rw [D.correlation_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.coeFn_phi i] with ω hω
  simp only [RCLike.inner_apply, hω, conj_drift]
  ring

/-- Correlation form of translation compensation. -/
theorem mean_B_sub_C_correlation (i : Axis) (v : D.H) :
    D.expectation ((D.B i - D.C i) v) = D.correlation (D.phi i) v :=
  (D.mean_B_sub_C i v).trans (D.inner_phi_eq_correlation i v)

lemma coeFn_B_add_C_one (i : Axis) :
    (D.B i + D.C i) D.one =ᵐ[D.π] fun ω => forwardRate i ω + backwardRate i ω := by
  filter_upwards [Lp.coeFn_add (D.B i D.one) (D.C i D.one),
    D.coeFn_B i D.one, D.coeFn_C i D.one,
    D.one_at_translate (step i), D.one_at_translate (-step i)] with ω hadd hb hc hp hm
  change (D.B i D.one + D.C i D.one) ω = _
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hb, hc, hp, hm]
  ring

/-- Total outgoing jump mass of square ice is two, pointwise. -/
lemma sum_forward_backwardRate (ω : Environment) :
    (∑ i : Axis, (forwardRate i ω + backwardRate i ω)) = 2 := by
  have hdiv := sum_arrowDivergence ω
  rw [Fin.sum_univ_two] at hdiv ⊢
  unfold forwardRate backwardRate at *
  linear_combination (-1 / 2 : ℂ) * hdiv

lemma integrable_forward_backwardRate (i : Axis) :
    Integrable (fun ω => forwardRate i ω + backwardRate i ω) D.π := by
  apply MemLp.integrable (q := 2) (by norm_num)
  apply MemLp.of_bound ((measurable_forwardRate i).add (measurable_backwardRate i)).aestronglyMeasurable 2
  filter_upwards [] with ω
  exact (norm_add_le _ _).trans (by
    calc
      _ ≤ 1 + 1 := add_le_add (norm_forwardRate i ω) (norm_backwardRate i ω)
      _ = 2 := by norm_num)

/-- Instantaneous second-moment mass in the square-ice normalization. -/
theorem mass_two :
    (∑ i : Axis, D.expectation ((D.B i + D.C i) D.one)) = 2 := by
  calc
    _ = ∑ i : Axis, ∫ ω, (forwardRate i ω + backwardRate i ω) ∂D.π := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [D.expectation_apply]
      exact integral_congr_ae (D.coeFn_B_add_C_one i)
    _ = ∫ ω, ∑ i : Axis, (forwardRate i ω + backwardRate i ω) ∂D.π := by
      simpa using (integral_finsetSum Finset.univ
        (fun i (_ : i ∈ Finset.univ) => D.integrable_forward_backwardRate i)).symm
    _ = ∫ _ω : Environment, (2 : ℂ) ∂D.π := by
      apply integral_congr_ae
      filter_upwards [] with ω
      exact sum_forward_backwardRate ω
    _ = 2 := by simp

lemma drift_reverse (i : Axis) (ω : Environment) :
    drift i (reverse ω) = -drift i ω := by
  simp [drift]
  ring

/-- The drift is centered whenever the stationary law is also invariant under
actual global arrow reversal. -/
theorem expectation_phi (hrev : MeasurePreserving (reverse : Environment → Environment) D.π D.π)
    (i : Axis) : D.expectation (D.phi i) = 0 := by
  rw [D.expectation_apply, integral_congr_ae (D.coeFn_phi i)]
  have hchange : (∫ ω, drift i (reverse ω) ∂D.π) = ∫ ω, drift i ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := reverseEquiv) hrev (drift i)
  have hself : (∫ ω, drift i ω ∂D.π) = -(∫ ω, drift i ω ∂D.π) := by
    calc
      _ = ∫ ω, drift i (reverse ω) ∂D.π := hchange.symm
      _ = ∫ ω, -drift i ω ∂D.π := by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact drift_reverse i ω
      _ = _ := integral_neg (drift i)
  linear_combination (1 / 2 : ℂ) * hself


end StationaryModel
end InfiniteVolume
end SquareIce
