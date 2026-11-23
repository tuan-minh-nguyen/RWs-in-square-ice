import SquareIce.Analysis.B1A2DenominatorL1
import SquareIce.Analysis.B1A2LowPhaseStrongOneOne

/-! Mass-uniform second derivatives of the literal denominator remainder. -/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle
namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 2000000

lemma hasDerivAt_sin_half_phase (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t))
      (Real.pi * Real.cos (Real.pi * x)) x := by
  have harg : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  simpa only [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (Real.pi * x)).comp x harg

lemma hasDerivAt_cos_half_phase (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
      (-Real.pi * Real.sin (Real.pi * x)) x := by
  have harg : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  simpa only [Function.comp_def, mul_comm, mul_neg, neg_mul] using
    (Real.hasDerivAt_cos (Real.pi * x)).comp x harg

/-- `4 * (sin(πx)^4 + a*sin(πy)^4)`. -/
def b1A2QuarticNumerator (a x y : ℝ) : ℝ :=
  4 * (Real.sin (Real.pi * x) ^ 4 + a * Real.sin (Real.pi * y) ^ 4)
def b1A2QuarticNumeratorDx (x y : ℝ) : ℝ :=
  16 * Real.pi * Real.sin (Real.pi * x) ^ 3 * Real.cos (Real.pi * x)
def b1A2QuarticNumeratorDy (a x y : ℝ) : ℝ :=
  16 * Real.pi * a * Real.sin (Real.pi * y) ^ 3 * Real.cos (Real.pi * y)
def b1A2QuarticNumeratorDxx (x : ℝ) : ℝ :=
  48 * Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x) ^ 2 -
    16 * Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 4
def b1A2QuarticNumeratorDyy (a y : ℝ) : ℝ :=
  a * (48 * Real.pi ^ 2 * Real.sin (Real.pi * y) ^ 2 * Real.cos (Real.pi * y) ^ 2 -
    16 * Real.pi ^ 2 * Real.sin (Real.pi * y) ^ 4)

/-- `μ + 4*(sin(πx)^2 + sin(πy)^2)`. -/
def b1A2HalfDenominator (μ x y : ℝ) : ℝ := μ + 4 * b1A2LowCutoffRho x y
def b1A2HalfDenominatorDx (x : ℝ) : ℝ :=
  8 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)
def b1A2HalfDenominatorDy (y : ℝ) : ℝ :=
  8 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y)
def b1A2HalfDenominatorDxx (x : ℝ) : ℝ :=
  8 * Real.pi ^ 2 * (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2)
def b1A2HalfDenominatorDyy (y : ℝ) : ℝ :=
  8 * Real.pi ^ 2 * (Real.cos (Real.pi * y) ^ 2 - Real.sin (Real.pi * y) ^ 2)

lemma b1A2HalfDenominator_pos {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    0 < b1A2HalfDenominator μ x y := by
  unfold b1A2HalfDenominator b1A2LowCutoffRho
  positivity
lemma contDiff_b1A2HalfDenominator (μ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2HalfDenominator μ)) := by
  exact contDiff_const.add (contDiff_const.mul contDiff_b1A2LowCutoffRho)

lemma hasDerivAt_b1A2QuarticNumerator_x (a x y : ℝ) :
    HasDerivAt (fun t => b1A2QuarticNumerator a t y)
      (b1A2QuarticNumeratorDx x y) x := by
  have hs := (hasDerivAt_sin_half_phase x).pow 4
  have h := (hs.add_const (a * Real.sin (Real.pi * y) ^ 4)).const_mul 4
  unfold b1A2QuarticNumerator b1A2QuarticNumeratorDx
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h ⊢
  ring
lemma hasDerivAt_b1A2QuarticNumerator_y (a x y : ℝ) :
    HasDerivAt (fun t => b1A2QuarticNumerator a x t)
      (b1A2QuarticNumeratorDy a x y) y := by
  have ht := (hasDerivAt_sin_half_phase y).pow 4
  have h := ((ht.const_mul a).const_add (Real.sin (Real.pi * x) ^ 4)).const_mul 4
  unfold b1A2QuarticNumerator b1A2QuarticNumeratorDy
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h ⊢
  ring
lemma hasDerivAt_b1A2QuarticNumeratorDxx (x y : ℝ) :
    HasDerivAt (fun t => b1A2QuarticNumeratorDx t y)
      (b1A2QuarticNumeratorDxx x) x := by
  have h := (((hasDerivAt_sin_half_phase x).pow 3).mul
    (hasDerivAt_cos_half_phase x)).const_mul (16 * Real.pi)
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  norm_num at h
  unfold b1A2QuarticNumeratorDx b1A2QuarticNumeratorDxx
  convert h using 1 <;> try rfl
  all_goals first | rfl | ring
lemma hasDerivAt_b1A2QuarticNumeratorDyy (a x y : ℝ) :
    HasDerivAt (fun t => b1A2QuarticNumeratorDy a x t)
      (b1A2QuarticNumeratorDyy a y) y := by
  have h := ((((hasDerivAt_sin_half_phase y).pow 3).mul
    (hasDerivAt_cos_half_phase y)).const_mul (16 * Real.pi)).const_mul a
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  norm_num at h
  unfold b1A2QuarticNumeratorDy b1A2QuarticNumeratorDyy
  convert h using 1 <;> try rfl
  all_goals first | rfl | ring
lemma hasDerivAt_b1A2HalfDenominator_x (μ x y : ℝ) :
    HasDerivAt (fun t => b1A2HalfDenominator μ t y) (b1A2HalfDenominatorDx x) x := by
  have hs := (hasDerivAt_sin_half_phase x).pow 2
  have h := ((hs.add_const (Real.sin (Real.pi * y) ^ 2)).const_mul 4).const_add μ
  unfold b1A2HalfDenominator b1A2HalfDenominatorDx b1A2LowCutoffRho
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h ⊢
  ring
lemma hasDerivAt_b1A2HalfDenominator_y (μ x y : ℝ) :
    HasDerivAt (fun t => b1A2HalfDenominator μ x t) (b1A2HalfDenominatorDy y) y := by
  have ht := (hasDerivAt_sin_half_phase y).pow 2
  have h := ((ht.const_add (Real.sin (Real.pi * x) ^ 2)).const_mul 4).const_add μ
  unfold b1A2HalfDenominator b1A2HalfDenominatorDy b1A2LowCutoffRho
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h ⊢
  ring
lemma hasDerivAt_b1A2HalfDenominatorDxx (x : ℝ) :
    HasDerivAt b1A2HalfDenominatorDx (b1A2HalfDenominatorDxx x) x := by
  have h := ((hasDerivAt_sin_half_phase x).mul (hasDerivAt_cos_half_phase x)).const_mul
    (8 * Real.pi)
  simp only [Pi.mul_apply] at h
  unfold b1A2HalfDenominatorDx b1A2HalfDenominatorDxx
  convert h using 1 <;> try rfl
  all_goals first | rfl | ring
lemma hasDerivAt_b1A2HalfDenominatorDyy (y : ℝ) :
    HasDerivAt b1A2HalfDenominatorDy (b1A2HalfDenominatorDyy y) y := by
  have h := ((hasDerivAt_sin_half_phase y).mul (hasDerivAt_cos_half_phase y)).const_mul
    (8 * Real.pi)
  simp only [Pi.mul_apply] at h
  unfold b1A2HalfDenominatorDy b1A2HalfDenominatorDyy
  convert h using 1 <;> try rfl
  all_goals first | rfl | ring

/-- Quartic ratio and its exact derivative tower. -/
def b1A2QuarticRatio (a μ x y : ℝ) : ℝ :=
  b1A2QuarticNumerator a x y / b1A2HalfDenominator μ x y
def b1A2QuarticRatioDx (a μ x y : ℝ) : ℝ :=
  b1A2QuarticNumeratorDx x y / b1A2HalfDenominator μ x y -
    b1A2QuarticNumerator a x y * b1A2HalfDenominatorDx x /
      b1A2HalfDenominator μ x y ^ 2
def b1A2QuarticRatioDy (a μ x y : ℝ) : ℝ :=
  b1A2QuarticNumeratorDy a x y / b1A2HalfDenominator μ x y -
    b1A2QuarticNumerator a x y * b1A2HalfDenominatorDy y /
      b1A2HalfDenominator μ x y ^ 2
def b1A2QuarticRatioDxx (a μ x y : ℝ) : ℝ :=
  b1A2QuarticNumeratorDxx x / b1A2HalfDenominator μ x y -
    2 * (b1A2QuarticNumeratorDx x y * b1A2HalfDenominatorDx x /
      b1A2HalfDenominator μ x y ^ 2) -
    b1A2QuarticNumerator a x y * b1A2HalfDenominatorDxx x /
      b1A2HalfDenominator μ x y ^ 2 +
    2 * (b1A2QuarticNumerator a x y * b1A2HalfDenominatorDx x ^ 2 /
      b1A2HalfDenominator μ x y ^ 3)
def b1A2QuarticRatioDyy (a μ x y : ℝ) : ℝ :=
  b1A2QuarticNumeratorDyy a y / b1A2HalfDenominator μ x y -
    2 * (b1A2QuarticNumeratorDy a x y * b1A2HalfDenominatorDy y /
      b1A2HalfDenominator μ x y ^ 2) -
    b1A2QuarticNumerator a x y * b1A2HalfDenominatorDyy y /
      b1A2HalfDenominator μ x y ^ 2 +
    2 * (b1A2QuarticNumerator a x y * b1A2HalfDenominatorDy y ^ 2 /
      b1A2HalfDenominator μ x y ^ 3)
def b1A2QuarticRatioDxy (a μ x y : ℝ) : ℝ :=
  -(b1A2QuarticNumeratorDx x y * b1A2HalfDenominatorDy y /
      b1A2HalfDenominator μ x y ^ 2) -
    b1A2QuarticNumeratorDy a x y * b1A2HalfDenominatorDx x /
      b1A2HalfDenominator μ x y ^ 2 +
    2 * (b1A2QuarticNumerator a x y * b1A2HalfDenominatorDx x *
      b1A2HalfDenominatorDy y / b1A2HalfDenominator μ x y ^ 3)

def b1A2QuarticRatioComplex (a μ : ℝ) (x y : ℝ) : ℂ := b1A2QuarticRatio a μ x y
def b1A2QuarticRatioComplexDx (a μ : ℝ) (x y : ℝ) : ℂ := b1A2QuarticRatioDx a μ x y
def b1A2QuarticRatioComplexDy (a μ : ℝ) (x y : ℝ) : ℂ := b1A2QuarticRatioDy a μ x y
def b1A2QuarticRatioComplexDxx (a μ : ℝ) (x y : ℝ) : ℂ := b1A2QuarticRatioDxx a μ x y
def b1A2QuarticRatioComplexDyy (a μ : ℝ) (x y : ℝ) : ℂ := b1A2QuarticRatioDyy a μ x y
def b1A2QuarticRatioComplexDxy (a μ : ℝ) (x y : ℝ) : ℂ := b1A2QuarticRatioDxy a μ x y

lemma contDiff_b1A2QuarticRatio {μ : ℝ} (hμ : 0 < μ) (a : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2QuarticRatio a μ)) := by
  apply ContDiff.div
  · unfold b1A2QuarticNumerator
    fun_prop
  · exact contDiff_b1A2HalfDenominator μ
  · intro p
    exact (b1A2HalfDenominator_pos hμ p.1 p.2).ne'
lemma contDiff_b1A2QuarticRatioComplex {μ : ℝ} (hμ : 0 < μ) (a : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2QuarticRatioComplex a μ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_b1A2QuarticRatio hμ a)

lemma hasDerivAt_b1A2QuarticRatio_x {μ : ℝ} (hμ : 0 < μ) (a x y : ℝ) :
    HasDerivAt (fun t => b1A2QuarticRatio a μ t y)
      (b1A2QuarticRatioDx a μ x y) x := by
  have h := (hasDerivAt_b1A2QuarticNumerator_x a x y).div
    (hasDerivAt_b1A2HalfDenominator_x μ x y) (b1A2HalfDenominator_pos hμ x y).ne'
  unfold b1A2QuarticRatio b1A2QuarticRatioDx
  convert h using 1 <;> try rfl
  field_simp [(b1A2HalfDenominator_pos hμ x y).ne']
lemma hasDerivAt_b1A2QuarticRatio_y {μ : ℝ} (hμ : 0 < μ) (a x y : ℝ) :
    HasDerivAt (fun t => b1A2QuarticRatio a μ x t)
      (b1A2QuarticRatioDy a μ x y) y := by
  have h := (hasDerivAt_b1A2QuarticNumerator_y a x y).div
    (hasDerivAt_b1A2HalfDenominator_y μ x y) (b1A2HalfDenominator_pos hμ x y).ne'
  unfold b1A2QuarticRatio b1A2QuarticRatioDy
  convert h using 1 <;> try rfl
  field_simp [(b1A2HalfDenominator_pos hμ x y).ne']
lemma hasDerivAt_b1A2QuarticRatioDxx {μ : ℝ} (hμ : 0 < μ) (a x y : ℝ) :
    HasDerivAt (fun t => b1A2QuarticRatioDx a μ t y)
      (b1A2QuarticRatioDxx a μ x y) x := by
  have hN := hasDerivAt_b1A2QuarticNumerator_x a x y
  have hQ := hasDerivAt_b1A2HalfDenominator_x μ x y
  have hQ0 := (b1A2HalfDenominator_pos hμ x y).ne'
  have h := ((hasDerivAt_b1A2QuarticNumeratorDxx x y).div hQ hQ0).sub
    (((hN.mul (hasDerivAt_b1A2HalfDenominatorDxx x)).div (hQ.pow 2)
      (pow_ne_zero 2 hQ0)))
  unfold b1A2QuarticRatioDx b1A2QuarticRatioDxx
  convert h using 1 <;> try rfl
  simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one] at h ⊢
  field_simp [hQ0]
  ring
lemma hasDerivAt_b1A2QuarticRatioDyy {μ : ℝ} (hμ : 0 < μ) (a x y : ℝ) :
    HasDerivAt (fun t => b1A2QuarticRatioDy a μ x t)
      (b1A2QuarticRatioDyy a μ x y) y := by
  have hN := hasDerivAt_b1A2QuarticNumerator_y a x y
  have hQ := hasDerivAt_b1A2HalfDenominator_y μ x y
  have hQ0 := (b1A2HalfDenominator_pos hμ x y).ne'
  have h := ((hasDerivAt_b1A2QuarticNumeratorDyy a x y).div hQ hQ0).sub
    (((hN.mul (hasDerivAt_b1A2HalfDenominatorDyy y)).div (hQ.pow 2)
      (pow_ne_zero 2 hQ0)))
  unfold b1A2QuarticRatioDy b1A2QuarticRatioDyy
  convert h using 1 <;> try rfl
  simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one] at h ⊢
  field_simp [hQ0]
  ring
lemma hasDerivAt_b1A2QuarticRatioDxy {μ : ℝ} (hμ : 0 < μ) (a x y : ℝ) :
    HasDerivAt (fun t => b1A2QuarticRatioDx a μ x t)
      (b1A2QuarticRatioDxy a μ x y) y := by
  have hNx : HasDerivAt (fun _ : ℝ => b1A2QuarticNumeratorDx x y) 0 y :=
    hasDerivAt_const y _
  have hN := hasDerivAt_b1A2QuarticNumerator_y a x y
  have hQx : HasDerivAt (fun _ : ℝ => b1A2HalfDenominatorDx x) 0 y :=
    hasDerivAt_const y _
  have hQ := hasDerivAt_b1A2HalfDenominator_y μ x y
  have hQ0 := (b1A2HalfDenominator_pos hμ x y).ne'
  have h1 := hNx.div hQ hQ0
  have h2 := ((hN.mul hQx).div (hQ.pow 2) (pow_ne_zero 2 hQ0))
  have h := h1.sub h2
  unfold b1A2QuarticRatioDx b1A2QuarticRatioDxy
  convert h using 1 <;> try rfl
  simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one] at h ⊢
  field_simp [hQ0]
  ring


lemma partialX_b1A2QuarticRatioComplex {μ : ℝ} (hμ : 0 < μ) (a : ℝ) :
    partialX (b1A2QuarticRatioComplex a μ) = b1A2QuarticRatioComplexDx a μ := by
  funext x y
  rw [partialX_eq_deriv ((contDiff_b1A2QuarticRatioComplex hμ a).differentiable (by simp))]
  exact (hasDerivAt_b1A2QuarticRatio_x hμ a x y).ofReal_comp.deriv
lemma partialY_b1A2QuarticRatioComplex {μ : ℝ} (hμ : 0 < μ) (a : ℝ) :
    partialY (b1A2QuarticRatioComplex a μ) = b1A2QuarticRatioComplexDy a μ := by
  funext x y
  rw [partialY_eq_deriv ((contDiff_b1A2QuarticRatioComplex hμ a).differentiable (by simp))]
  exact (hasDerivAt_b1A2QuarticRatio_y hμ a x y).ofReal_comp.deriv
lemma partialX_b1A2QuarticRatioComplexDx {μ : ℝ} (hμ : 0 < μ) (a : ℝ) :
    partialX (b1A2QuarticRatioComplexDx a μ) = b1A2QuarticRatioComplexDxx a μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (b1A2QuarticRatioComplexDx a μ)) := by
    rw [← partialX_b1A2QuarticRatioComplex hμ a]
    exact (contDiff_partialX (contDiff_b1A2QuarticRatioComplex hμ a)).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  exact (hasDerivAt_b1A2QuarticRatioDxx hμ a x y).ofReal_comp.deriv
lemma partialY_b1A2QuarticRatioComplexDy {μ : ℝ} (hμ : 0 < μ) (a : ℝ) :
    partialY (b1A2QuarticRatioComplexDy a μ) = b1A2QuarticRatioComplexDyy a μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (b1A2QuarticRatioComplexDy a μ)) := by
    rw [← partialY_b1A2QuarticRatioComplex hμ a]
    exact (contDiff_partialY (contDiff_b1A2QuarticRatioComplex hμ a)).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_b1A2QuarticRatioDyy hμ a x y).ofReal_comp.deriv
lemma partialY_b1A2QuarticRatioComplexDx {μ : ℝ} (hμ : 0 < μ) (a : ℝ) :
    partialY (b1A2QuarticRatioComplexDx a μ) = b1A2QuarticRatioComplexDxy a μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (b1A2QuarticRatioComplexDx a μ)) := by
    rw [← partialX_b1A2QuarticRatioComplex hμ a]
    exact (contDiff_partialX (contDiff_b1A2QuarticRatioComplex hμ a)).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_b1A2QuarticRatioDxy hμ a x y).ofReal_comp.deriv

lemma abs_div_le_of_abs_le_mul {N C Q : ℝ} (hQ : 0 < Q) (h : |N| ≤ C * Q) :
    |N / Q| ≤ C := by
  rw [abs_div, abs_of_pos hQ]
  exact (div_le_iff₀ hQ).2 (by simpa [mul_comm] using h)
lemma abs_div_sq_le_of_abs_le_mul {N C Q : ℝ} (hQ : 0 < Q) (h : |N| ≤ C * Q ^ 2) :
    |N / Q ^ 2| ≤ C := by
  rw [abs_div, abs_pow, abs_of_pos hQ]
  exact (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
lemma abs_div_cube_le_of_abs_le_mul {N C Q : ℝ} (hQ : 0 < Q) (h : |N| ≤ C * Q ^ 3) :
    |N / Q ^ 3| ≤ C := by
  rw [abs_div, abs_pow, abs_of_pos hQ]
  exact (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)

/-- Polynomial estimates on the tight support, uniform in `|a| ≤ 1`. -/
lemma b1A2Quartic_polynomial_estimates {a x y : ℝ} (ha : |a| ≤ 1)
    (hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    let s := Real.sin (Real.pi * x)
    let t := Real.sin (Real.pi * y)
    let r := b1A2LowCutoffRho x y
    |b1A2QuarticNumerator a x y| ≤ 4 * r ^ 2 ∧
    |b1A2QuarticNumeratorDx x y| ≤ 16 * Real.pi * r * |s| ∧
    |b1A2QuarticNumeratorDy a x y| ≤ 16 * Real.pi * r * |t| ∧
    |b1A2QuarticNumeratorDxx x| ≤ 64 * Real.pi ^ 2 * r ∧
    |b1A2QuarticNumeratorDyy a y| ≤ 64 * Real.pi ^ 2 * r ∧
    |b1A2HalfDenominatorDx x| ≤ 8 * Real.pi * |s| ∧
    |b1A2HalfDenominatorDy y| ≤ 8 * Real.pi * |t| ∧
    |b1A2HalfDenominatorDxx x| ≤ 8 * Real.pi ^ 2 ∧
    |b1A2HalfDenominatorDyy y| ≤ 8 * Real.pi ^ 2 := by
  let s := Real.sin (Real.pi * x)
  let t := Real.sin (Real.pi * y)
  let r := b1A2LowCutoffRho x y
  have hr : r = s ^ 2 + t ^ 2 := rfl
  have hr0 : 0 ≤ r := by dsimp [r, b1A2LowCutoffRho]; positivity
  have hr1 : r ≤ 1 := by dsimp [r] at hρ ⊢; linarith
  have hs : s ^ 2 ≤ r := by rw [hr]; nlinarith [sq_nonneg t]
  have ht : t ^ 2 ≤ r := by rw [hr]; nlinarith [sq_nonneg s]
  have hs4 : s ^ 4 ≤ r ^ 2 := by
    have h := mul_le_mul hs hs (sq_nonneg s) hr0
    nlinarith
  have ht4 : t ^ 4 ≤ r ^ 2 := by
    have h := mul_le_mul ht ht (sq_nonneg t) hr0
    nlinarith
  have hs4r : s ^ 4 ≤ r := hs4.trans (by nlinarith)
  have ht4r : t ^ 4 ≤ r := ht4.trans (by nlinarith)
  have hst4 : s ^ 4 + t ^ 4 ≤ r ^ 2 := by
    rw [hr]
    nlinarith [sq_nonneg (s * t)]
  have hP : |b1A2QuarticNumerator a x y| ≤ 4 * r ^ 2 := by
    rw [b1A2QuarticNumerator, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have hat : |a * t ^ 4| ≤ t ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
      simpa using mul_le_mul_of_nonneg_right ha (show 0 ≤ t ^ 4 by positivity)
    calc
      4 * |s ^ 4 + a * t ^ 4| ≤ 4 * (|s ^ 4| + |a * t ^ 4|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ = 4 * (s ^ 4 + |a * t ^ 4|) := by rw [abs_of_nonneg (by positivity : 0 ≤ s ^ 4)]
      _ ≤ 4 * (s ^ 4 + t ^ 4) := by gcongr
      _ ≤ 4 * r ^ 2 := by gcongr
  have hs3 : |s ^ 3| ≤ r * |s| := by
    calc
      |s ^ 3| = s ^ 2 * |s| := by rw [abs_pow, ← sq_abs]; ring
      _ ≤ r * |s| := mul_le_mul_of_nonneg_right hs (abs_nonneg s)
  have ht3 : |t ^ 3| ≤ r * |t| := by
    calc
      |t ^ 3| = t ^ 2 * |t| := by rw [abs_pow, ← sq_abs]; ring
      _ ≤ r * |t| := mul_le_mul_of_nonneg_right ht (abs_nonneg t)
  have hNx : |b1A2QuarticNumeratorDx x y| ≤ 16 * Real.pi * r * |s| := by
    unfold b1A2QuarticNumeratorDx
    change |16 * Real.pi * s ^ 3 * Real.cos (Real.pi * x)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 16 * Real.pi)]
    calc
      16 * Real.pi * |s ^ 3| * |Real.cos (Real.pi * x)| ≤
          16 * Real.pi * (r * |s|) * 1 := by
        gcongr
        exact Real.abs_cos_le_one _
      _ = 16 * Real.pi * r * |s| := by ring
  have hNy : |b1A2QuarticNumeratorDy a x y| ≤ 16 * Real.pi * r * |t| := by
    unfold b1A2QuarticNumeratorDy
    change |16 * Real.pi * a * t ^ 3 * Real.cos (Real.pi * y)| ≤ _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 16 * Real.pi)]
    calc
      16 * Real.pi * |a| * |t ^ 3| * |Real.cos (Real.pi * y)| ≤
          16 * Real.pi * 1 * (r * |t|) * 1 := by
        gcongr
        exact Real.abs_cos_le_one _
      _ = 16 * Real.pi * r * |t| := by ring
  have hsc : s ^ 2 * Real.cos (Real.pi * x) ^ 2 ≤ r := by
    calc
      s ^ 2 * Real.cos (Real.pi * x) ^ 2 ≤ s ^ 2 * 1 := by
        gcongr
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x), sq_nonneg s]
      _ ≤ r := by simpa using hs
  have htc : t ^ 2 * Real.cos (Real.pi * y) ^ 2 ≤ r := by
    calc
      t ^ 2 * Real.cos (Real.pi * y) ^ 2 ≤ t ^ 2 * 1 := by
        gcongr
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * y), sq_nonneg t]
      _ ≤ r := by simpa using ht
  have hNxx : |b1A2QuarticNumeratorDxx x| ≤ 64 * Real.pi ^ 2 * r := by
    have h1 : 48 * Real.pi ^ 2 * s ^ 2 * Real.cos (Real.pi * x) ^ 2 ≤
        48 * Real.pi ^ 2 * r := by
      calc
        _ = 48 * Real.pi ^ 2 * (s ^ 2 * Real.cos (Real.pi * x) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsc (by positivity)
    have h2 : 16 * Real.pi ^ 2 * s ^ 4 ≤ 16 * Real.pi ^ 2 * r :=
      mul_le_mul_of_nonneg_left hs4r (by positivity)
    have h3 : (0 : ℝ) ≤ 48 * Real.pi ^ 2 * s ^ 2 * Real.cos (Real.pi * x) ^ 2 := by positivity
    have h4 : (0 : ℝ) ≤ 64 * Real.pi ^ 2 * r := by positivity
    have h5 : (0 : ℝ) ≤ 16 * Real.pi ^ 2 * s ^ 4 := by positivity
    unfold b1A2QuarticNumeratorDxx
    change |48 * Real.pi ^ 2 * s ^ 2 * Real.cos (Real.pi * x) ^ 2 -
      16 * Real.pi ^ 2 * s ^ 4| ≤ _
    rw [abs_le]
    constructor <;> nlinarith
  have hNyy : |b1A2QuarticNumeratorDyy a y| ≤ 64 * Real.pi ^ 2 * r := by
    have hbase : |48 * Real.pi ^ 2 * t ^ 2 * Real.cos (Real.pi * y) ^ 2 -
        16 * Real.pi ^ 2 * t ^ 4| ≤ 64 * Real.pi ^ 2 * r := by
      have h1 : 48 * Real.pi ^ 2 * t ^ 2 * Real.cos (Real.pi * y) ^ 2 ≤
          48 * Real.pi ^ 2 * r := by
        calc
          _ = 48 * Real.pi ^ 2 * (t ^ 2 * Real.cos (Real.pi * y) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left htc (by positivity)
      have h2 : 16 * Real.pi ^ 2 * t ^ 4 ≤ 16 * Real.pi ^ 2 * r :=
        mul_le_mul_of_nonneg_left ht4r (by positivity)
      have h3 : (0 : ℝ) ≤ 48 * Real.pi ^ 2 * t ^ 2 * Real.cos (Real.pi * y) ^ 2 := by positivity
      have h4 : (0 : ℝ) ≤ 64 * Real.pi ^ 2 * r := by positivity
      have h5 : (0 : ℝ) ≤ 16 * Real.pi ^ 2 * t ^ 4 := by positivity
      rw [abs_le]
      constructor <;> nlinarith
    rw [b1A2QuarticNumeratorDyy, abs_mul]
    exact (mul_le_mul ha hbase (abs_nonneg _) (by positivity)).trans (by ring_nf; rfl)
  have hQx : |b1A2HalfDenominatorDx x| ≤ 8 * Real.pi * |s| := by
    unfold b1A2HalfDenominatorDx
    change |8 * Real.pi * s * Real.cos (Real.pi * x)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * Real.pi)]
    calc
      8 * Real.pi * |s| * |Real.cos (Real.pi * x)| ≤ 8 * Real.pi * |s| * 1 := by
        gcongr; exact Real.abs_cos_le_one _
      _ = 8 * Real.pi * |s| := by ring
  have hQy : |b1A2HalfDenominatorDy y| ≤ 8 * Real.pi * |t| := by
    unfold b1A2HalfDenominatorDy
    change |8 * Real.pi * t * Real.cos (Real.pi * y)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * Real.pi)]
    calc
      8 * Real.pi * |t| * |Real.cos (Real.pi * y)| ≤ 8 * Real.pi * |t| * 1 := by
        gcongr; exact Real.abs_cos_le_one _
      _ = 8 * Real.pi * |t| := by ring
  have hQxx : |b1A2HalfDenominatorDxx x| ≤ 8 * Real.pi ^ 2 := by
    unfold b1A2HalfDenominatorDxx
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * Real.pi ^ 2)]
    simpa using mul_le_mul_of_nonneg_left (abs_cos_sq_sub_sin_sq_le_one (Real.pi * x))
      (show 0 ≤ 8 * Real.pi ^ 2 by positivity)
  have hQyy : |b1A2HalfDenominatorDyy y| ≤ 8 * Real.pi ^ 2 := by
    unfold b1A2HalfDenominatorDyy
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * Real.pi ^ 2)]
    simpa using mul_le_mul_of_nonneg_left (abs_cos_sq_sub_sin_sq_le_one (Real.pi * y))
      (show 0 ≤ 8 * Real.pi ^ 2 by positivity)
  exact ⟨hP, hNx, hNy, hNxx, hNyy, hQx, hQy, hQxx, hQyy⟩


/-- Uniform tight-support derivative bounds for the complete quartic ratio. -/
lemma b1A2QuarticRatio_estimates {μ a x y : ℝ} (hμ : 0 < μ) (ha : |a| ≤ 1)
    (hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    let s := Real.sin (Real.pi * x)
    let t := Real.sin (Real.pi * y)
    let r := b1A2LowCutoffRho x y
    |b1A2QuarticRatio a μ x y| ≤ r ∧
    |b1A2QuarticRatioDx a μ x y| ≤ 6 * Real.pi * |s| ∧
    |b1A2QuarticRatioDy a μ x y| ≤ 6 * Real.pi * |t| ∧
    |b1A2QuarticRatioDxx a μ x y| ≤ 52 * Real.pi ^ 2 ∧
    |b1A2QuarticRatioDyy a μ x y| ≤ 52 * Real.pi ^ 2 ∧
    |b1A2QuarticRatioDxy a μ x y| ≤ 20 * Real.pi ^ 2 := by
  let s := Real.sin (Real.pi * x)
  let t := Real.sin (Real.pi * y)
  let r := b1A2LowCutoffRho x y
  let Q := b1A2HalfDenominator μ x y
  obtain ⟨hP, hNx, hNy, hNxx, hNyy, hQx, hQy, hQxx, hQyy⟩ :=
    b1A2Quartic_polynomial_estimates ha hρ
  have hr : r = s ^ 2 + t ^ 2 := rfl
  have hr0 : 0 ≤ r := by dsimp [r, b1A2LowCutoffRho]; positivity
  have hs : s ^ 2 ≤ r := by rw [hr]; nlinarith [sq_nonneg t]
  have ht : t ^ 2 ≤ r := by rw [hr]; nlinarith [sq_nonneg s]
  have hst : |s * t| ≤ r / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|s| - |t|), sq_abs s, sq_abs t]
  have hQ : 0 < Q := b1A2HalfDenominator_pos hμ x y
  have hQr : 4 * r ≤ Q := by dsimp [Q, b1A2HalfDenominator]; nlinarith
  have hQ2 : 16 * r ^ 2 ≤ Q ^ 2 := by
    have h := mul_le_mul hQr hQr (by positivity) (by positivity)
    nlinarith
  have hPQ2 : |b1A2QuarticNumerator a x y| ≤ (1 / 4 : ℝ) * Q ^ 2 := by
    calc
      _ ≤ 4 * r ^ 2 := hP
      _ ≤ _ := by nlinarith
  have hQx2 : |b1A2HalfDenominatorDx x ^ 2| ≤ 16 * Real.pi ^ 2 * Q := by
    rw [abs_pow]
    have h := mul_le_mul hQx hQx (abs_nonneg _) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right hQr (show 0 ≤ 16 * Real.pi ^ 2 by positivity)
    calc
      |b1A2HalfDenominatorDx x| ^ 2 ≤ (8 * Real.pi * |s|) ^ 2 := by nlinarith
      _ ≤ 64 * Real.pi ^ 2 * r := by nlinarith [sq_abs s]
      _ ≤ _ := by nlinarith
  have hQy2 : |b1A2HalfDenominatorDy y ^ 2| ≤ 16 * Real.pi ^ 2 * Q := by
    rw [abs_pow]
    have h := mul_le_mul hQy hQy (abs_nonneg _) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right hQr (show 0 ≤ 16 * Real.pi ^ 2 by positivity)
    calc
      |b1A2HalfDenominatorDy y| ^ 2 ≤ (8 * Real.pi * |t|) ^ 2 := by nlinarith
      _ ≤ 64 * Real.pi ^ 2 * r := by nlinarith [sq_abs t]
      _ ≤ _ := by nlinarith
  have h0 : |b1A2QuarticRatio a μ x y| ≤ r := by
    apply abs_div_le_of_abs_le_mul hQ
    calc
      |b1A2QuarticNumerator a x y| ≤ 4 * r ^ 2 := hP
      _ ≤ r * Q := by
        have h := mul_le_mul_of_nonneg_left hQr hr0
        nlinarith
  have hx : |b1A2QuarticRatioDx a μ x y| ≤ 6 * Real.pi * |s| := by
    have h1 : |b1A2QuarticNumeratorDx x y / Q| ≤ 4 * Real.pi * |s| := by
      apply abs_div_le_of_abs_le_mul hQ
      calc
        _ ≤ 16 * Real.pi * r * |s| := hNx
        _ = 4 * r * (4 * Real.pi * |s|) := by ring
        _ ≤ Q * (4 * Real.pi * |s|) :=
          mul_le_mul_of_nonneg_right hQr (by positivity)
        _ = _ := by ring
    have h2 : |b1A2QuarticNumerator a x y * b1A2HalfDenominatorDx x / Q ^ 2| ≤
        2 * Real.pi * |s| := by
      apply abs_div_sq_le_of_abs_le_mul hQ
      rw [abs_mul]
      calc
        _ ≤ (4 * r ^ 2) * (8 * Real.pi * |s|) :=
          mul_le_mul hP hQx (abs_nonneg _) (by positivity)
        _ = 16 * r ^ 2 * (2 * Real.pi * |s|) := by ring
        _ ≤ Q ^ 2 * (2 * Real.pi * |s|) :=
          mul_le_mul_of_nonneg_right hQ2 (by positivity)
        _ = _ := by ring
    unfold b1A2QuarticRatioDx
    change |b1A2QuarticNumeratorDx x y / Q - _ / Q ^ 2| ≤ _
    exact (abs_sub_le_add_abs _ _).trans (by nlinarith [abs_nonneg s, Real.pi_pos])
  have hy : |b1A2QuarticRatioDy a μ x y| ≤ 6 * Real.pi * |t| := by
    have h1 : |b1A2QuarticNumeratorDy a x y / Q| ≤ 4 * Real.pi * |t| := by
      apply abs_div_le_of_abs_le_mul hQ
      calc
        _ ≤ 16 * Real.pi * r * |t| := hNy
        _ = 4 * r * (4 * Real.pi * |t|) := by ring
        _ ≤ Q * (4 * Real.pi * |t|) :=
          mul_le_mul_of_nonneg_right hQr (by positivity)
        _ = _ := by ring
    have h2 : |b1A2QuarticNumerator a x y * b1A2HalfDenominatorDy y / Q ^ 2| ≤
        2 * Real.pi * |t| := by
      apply abs_div_sq_le_of_abs_le_mul hQ
      rw [abs_mul]
      calc
        _ ≤ (4 * r ^ 2) * (8 * Real.pi * |t|) :=
          mul_le_mul hP hQy (abs_nonneg _) (by positivity)
        _ = 16 * r ^ 2 * (2 * Real.pi * |t|) := by ring
        _ ≤ Q ^ 2 * (2 * Real.pi * |t|) :=
          mul_le_mul_of_nonneg_right hQ2 (by positivity)
        _ = _ := by ring
    unfold b1A2QuarticRatioDy
    change |b1A2QuarticNumeratorDy a x y / Q - _ / Q ^ 2| ≤ _
    exact (abs_sub_le_add_abs _ _).trans (by nlinarith [abs_nonneg t, Real.pi_pos])
  have hxx : |b1A2QuarticRatioDxx a μ x y| ≤ 42 * Real.pi ^ 2 := by
    have h1 : |b1A2QuarticNumeratorDxx x / Q| ≤ 16 * Real.pi ^ 2 := by
      apply abs_div_le_of_abs_le_mul hQ
      calc
        _ ≤ 64 * Real.pi ^ 2 * r := hNxx
        _ = 4 * r * (16 * Real.pi ^ 2) := by ring
        _ ≤ Q * (16 * Real.pi ^ 2) := mul_le_mul_of_nonneg_right hQr (by positivity)
        _ = _ := by ring
    have h2 : |b1A2QuarticNumeratorDx x y * b1A2HalfDenominatorDx x / Q ^ 2| ≤
        8 * Real.pi ^ 2 := by
      apply abs_div_sq_le_of_abs_le_mul hQ
      rw [abs_mul]
      calc
        _ ≤ (16 * Real.pi * r * |s|) * (8 * Real.pi * |s|) :=
          mul_le_mul hNx hQx (abs_nonneg _) (by positivity)
        _ = 128 * Real.pi ^ 2 * r * (|s| * |s|) := by ring
        _ = 128 * Real.pi ^ 2 * r * s ^ 2 := by rw [show |s| * |s| = s ^ 2 by simpa [pow_two] using sq_abs s]
        _ ≤ (128 * Real.pi ^ 2 * r) * r := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 128 * Real.pi ^ 2 * r ^ 2 := by ring
        _ = 16 * r ^ 2 * (8 * Real.pi ^ 2) := by ring
        _ ≤ Q ^ 2 * (8 * Real.pi ^ 2) := mul_le_mul_of_nonneg_right hQ2 (by positivity)
        _ = _ := by ring
    have h3 : |b1A2QuarticNumerator a x y * b1A2HalfDenominatorDxx x / Q ^ 2| ≤
        2 * Real.pi ^ 2 := by
      apply abs_div_sq_le_of_abs_le_mul hQ
      rw [abs_mul]
      calc
        _ ≤ (4 * r ^ 2) * (8 * Real.pi ^ 2) :=
          mul_le_mul hP hQxx (abs_nonneg _) (by positivity)
        _ = 16 * r ^ 2 * (2 * Real.pi ^ 2) := by ring
        _ ≤ Q ^ 2 * (2 * Real.pi ^ 2) := mul_le_mul_of_nonneg_right hQ2 (by positivity)
        _ = _ := by ring
    have h4 : |b1A2QuarticNumerator a x y * b1A2HalfDenominatorDx x ^ 2 / Q ^ 3| ≤
        4 * Real.pi ^ 2 := by
      apply abs_div_cube_le_of_abs_le_mul hQ
      rw [abs_mul]
      calc
        _ ≤ ((1 / 4 : ℝ) * Q ^ 2) * (16 * Real.pi ^ 2 * Q) :=
          mul_le_mul hPQ2 hQx2 (abs_nonneg _) (by positivity)
        _ = 4 * Real.pi ^ 2 * Q ^ 3 := by ring
    unfold b1A2QuarticRatioDxx
    change |b1A2QuarticNumeratorDxx x / Q - 2 * (b1A2QuarticNumeratorDx x y *
      b1A2HalfDenominatorDx x / Q ^ 2) - b1A2QuarticNumerator a x y *
      b1A2HalfDenominatorDxx x / Q ^ 2 + 2 * (b1A2QuarticNumerator a x y *
      b1A2HalfDenominatorDx x ^ 2 / Q ^ 3)| ≤ _
    rw [abs_le] at h1 h2 h3 h4 ⊢
    rcases h1 with ⟨h1l, h1u⟩
    rcases h2 with ⟨h2l, h2u⟩
    rcases h3 with ⟨h3l, h3u⟩
    rcases h4 with ⟨h4l, h4u⟩
    constructor <;> nlinarith [sq_nonneg Real.pi]
  have hyy : |b1A2QuarticRatioDyy a μ x y| ≤ 42 * Real.pi ^ 2 := by
    have h1 : |b1A2QuarticNumeratorDyy a y / Q| ≤ 16 * Real.pi ^ 2 := by
      apply abs_div_le_of_abs_le_mul hQ
      calc
        _ ≤ 64 * Real.pi ^ 2 * r := hNyy
        _ = 4 * r * (16 * Real.pi ^ 2) := by ring
        _ ≤ Q * (16 * Real.pi ^ 2) := mul_le_mul_of_nonneg_right hQr (by positivity)
        _ = _ := by ring
    have h2 : |b1A2QuarticNumeratorDy a x y * b1A2HalfDenominatorDy y / Q ^ 2| ≤
        8 * Real.pi ^ 2 := by
      apply abs_div_sq_le_of_abs_le_mul hQ
      rw [abs_mul]
      calc
        _ ≤ (16 * Real.pi * r * |t|) * (8 * Real.pi * |t|) :=
          mul_le_mul hNy hQy (abs_nonneg _) (by positivity)
        _ = 128 * Real.pi ^ 2 * r * (|t| * |t|) := by ring
        _ = 128 * Real.pi ^ 2 * r * t ^ 2 := by rw [show |t| * |t| = t ^ 2 by simpa [pow_two] using sq_abs t]
        _ ≤ (128 * Real.pi ^ 2 * r) * r := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = 128 * Real.pi ^ 2 * r ^ 2 := by ring
        _ = 16 * r ^ 2 * (8 * Real.pi ^ 2) := by ring
        _ ≤ Q ^ 2 * (8 * Real.pi ^ 2) := mul_le_mul_of_nonneg_right hQ2 (by positivity)
        _ = _ := by ring
    have h3 : |b1A2QuarticNumerator a x y * b1A2HalfDenominatorDyy y / Q ^ 2| ≤
        2 * Real.pi ^ 2 := by
      apply abs_div_sq_le_of_abs_le_mul hQ
      rw [abs_mul]
      calc
        _ ≤ (4 * r ^ 2) * (8 * Real.pi ^ 2) :=
          mul_le_mul hP hQyy (abs_nonneg _) (by positivity)
        _ = 16 * r ^ 2 * (2 * Real.pi ^ 2) := by ring
        _ ≤ Q ^ 2 * (2 * Real.pi ^ 2) := mul_le_mul_of_nonneg_right hQ2 (by positivity)
        _ = _ := by ring
    have h4 : |b1A2QuarticNumerator a x y * b1A2HalfDenominatorDy y ^ 2 / Q ^ 3| ≤
        4 * Real.pi ^ 2 := by
      apply abs_div_cube_le_of_abs_le_mul hQ
      rw [abs_mul]
      calc
        _ ≤ ((1 / 4 : ℝ) * Q ^ 2) * (16 * Real.pi ^ 2 * Q) :=
          mul_le_mul hPQ2 hQy2 (abs_nonneg _) (by positivity)
        _ = 4 * Real.pi ^ 2 * Q ^ 3 := by ring
    unfold b1A2QuarticRatioDyy
    change |b1A2QuarticNumeratorDyy a y / Q - 2 * (b1A2QuarticNumeratorDy a x y *
      b1A2HalfDenominatorDy y / Q ^ 2) - b1A2QuarticNumerator a x y *
      b1A2HalfDenominatorDyy y / Q ^ 2 + 2 * (b1A2QuarticNumerator a x y *
      b1A2HalfDenominatorDy y ^ 2 / Q ^ 3)| ≤ _
    rw [abs_le] at h1 h2 h3 h4 ⊢
    rcases h1 with ⟨h1l, h1u⟩
    rcases h2 with ⟨h2l, h2u⟩
    rcases h3 with ⟨h3l, h3u⟩
    rcases h4 with ⟨h4l, h4u⟩
    constructor <;> nlinarith [sq_nonneg Real.pi]
  have hxy : |b1A2QuarticRatioDxy a μ x y| ≤ 16 * Real.pi ^ 2 := by
    have h1 : |b1A2QuarticNumeratorDx x y * b1A2HalfDenominatorDy y / Q ^ 2| ≤
        4 * Real.pi ^ 2 := by
      apply abs_div_sq_le_of_abs_le_mul hQ
      rw [abs_mul]
      calc
        _ ≤ (16 * Real.pi * r * |s|) * (8 * Real.pi * |t|) :=
          mul_le_mul hNx hQy (abs_nonneg _) (by positivity)
        _ = 128 * Real.pi ^ 2 * r * |s * t| := by rw [abs_mul]; ring
        _ ≤ 64 * Real.pi ^ 2 * r ^ 2 := by
          have h := mul_le_mul_of_nonneg_left hst (show 0 ≤ 128 * Real.pi ^ 2 * r by positivity)
          nlinarith
        _ = 16 * r ^ 2 * (4 * Real.pi ^ 2) := by ring
        _ ≤ Q ^ 2 * (4 * Real.pi ^ 2) := mul_le_mul_of_nonneg_right hQ2 (by positivity)
        _ = _ := by ring
    have h2 : |b1A2QuarticNumeratorDy a x y * b1A2HalfDenominatorDx x / Q ^ 2| ≤
        4 * Real.pi ^ 2 := by
      apply abs_div_sq_le_of_abs_le_mul hQ
      rw [abs_mul]
      calc
        _ ≤ (16 * Real.pi * r * |t|) * (8 * Real.pi * |s|) :=
          mul_le_mul hNy hQx (abs_nonneg _) (by positivity)
        _ = 128 * Real.pi ^ 2 * r * |t * s| := by rw [abs_mul]; ring
        _ ≤ 64 * Real.pi ^ 2 * r ^ 2 := by
          rw [mul_comm t s]
          have h := mul_le_mul_of_nonneg_left hst (show 0 ≤ 128 * Real.pi ^ 2 * r by positivity)
          nlinarith
        _ = 16 * r ^ 2 * (4 * Real.pi ^ 2) := by ring
        _ ≤ Q ^ 2 * (4 * Real.pi ^ 2) := mul_le_mul_of_nonneg_right hQ2 (by positivity)
        _ = _ := by ring
    have h3 : |b1A2QuarticNumerator a x y * b1A2HalfDenominatorDx x *
        b1A2HalfDenominatorDy y / Q ^ 3| ≤ 2 * Real.pi ^ 2 := by
      apply abs_div_cube_le_of_abs_le_mul hQ
      have hcross : |b1A2HalfDenominatorDx x * b1A2HalfDenominatorDy y| ≤
          8 * Real.pi ^ 2 * Q := by
        rw [abs_mul]
        calc
          _ ≤ (8 * Real.pi * |s|) * (8 * Real.pi * |t|) :=
            mul_le_mul hQx hQy (abs_nonneg _) (by positivity)
          _ = 64 * Real.pi ^ 2 * |s * t| := by rw [abs_mul]; ring
          _ ≤ 32 * Real.pi ^ 2 * r := by
            have h := mul_le_mul_of_nonneg_left hst (show 0 ≤ 64 * Real.pi ^ 2 by positivity)
            nlinarith
          _ = 4 * r * (8 * Real.pi ^ 2) := by ring
          _ ≤ Q * (8 * Real.pi ^ 2) := mul_le_mul_of_nonneg_right hQr (by positivity)
          _ = _ := by ring
      rw [show b1A2QuarticNumerator a x y * b1A2HalfDenominatorDx x *
        b1A2HalfDenominatorDy y = b1A2QuarticNumerator a x y *
          (b1A2HalfDenominatorDx x * b1A2HalfDenominatorDy y) by ring, abs_mul]
      calc
        _ ≤ ((1 / 4 : ℝ) * Q ^ 2) * (8 * Real.pi ^ 2 * Q) :=
          mul_le_mul hPQ2 hcross (abs_nonneg _) (by positivity)
        _ = 2 * Real.pi ^ 2 * Q ^ 3 := by ring
    unfold b1A2QuarticRatioDxy
    change |-(b1A2QuarticNumeratorDx x y * b1A2HalfDenominatorDy y / Q ^ 2) -
      b1A2QuarticNumeratorDy a x y * b1A2HalfDenominatorDx x / Q ^ 2 +
      2 * (b1A2QuarticNumerator a x y * b1A2HalfDenominatorDx x *
      b1A2HalfDenominatorDy y / Q ^ 3)| ≤ _
    rw [abs_le] at h1 h2 h3 ⊢
    rcases h1 with ⟨h1l, h1u⟩
    rcases h2 with ⟨h2l, h2u⟩
    rcases h3 with ⟨h3l, h3u⟩
    constructor <;> nlinarith [sq_nonneg Real.pi]
  exact ⟨h0, hx, hy, hxx.trans (by nlinarith [sq_nonneg Real.pi]),
    hyy.trans (by nlinarith [sq_nonneg Real.pi]), hxy.trans (by nlinarith [sq_nonneg Real.pi])⟩


lemma partialX_sub_high {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialX (fun x y => f x y - g x y) = fun x y => partialX f x y - partialX g x y := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (fun x y => f x y - g x y)) :=
    (show ContDiff ℝ ∞ (Function.uncurry (fun x y => f x y - g x y)) from hf.sub hg).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  rw [show (fun t => f t y - g t y) = (fun t => f t y) - (fun t => g t y) by funext t; rfl]
  exact ((hasDerivAt_partialX (hf.differentiable (by simp)) x y).sub
    (hasDerivAt_partialX (hg.differentiable (by simp)) x y)).deriv
lemma partialY_sub_high {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialY (fun x y => f x y - g x y) = fun x y => partialY f x y - partialY g x y := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (fun x y => f x y - g x y)) :=
    (show ContDiff ℝ ∞ (Function.uncurry (fun x y => f x y - g x y)) from hf.sub hg).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  rw [show (fun t => f x t - g x t) = f x - g x by funext t; rfl]
  exact ((hasDerivAt_partialY (hf.differentiable (by simp)) x y).sub
    (hasDerivAt_partialY (hg.differentiable (by simp)) x y)).deriv
lemma partialXX_sub_high {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialX (partialX (fun x y => f x y - g x y)) =
      fun x y => partialX (partialX f) x y - partialX (partialX g) x y := by
  rw [partialX_sub_high hf hg]
  exact partialX_sub_high (contDiff_partialX hf) (contDiff_partialX hg)
lemma partialYY_sub_high {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialY (partialY (fun x y => f x y - g x y)) =
      fun x y => partialY (partialY f) x y - partialY (partialY g) x y := by
  rw [partialY_sub_high hf hg]
  exact partialY_sub_high (contDiff_partialY hf) (contDiff_partialY hg)
lemma partialYX_sub_high {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialY (partialX (fun x y => f x y - g x y)) =
      fun x y => partialY (partialX f) x y - partialY (partialX g) x y := by
  rw [partialX_sub_high hf hg]
  exact partialY_sub_high (contDiff_partialX hf) (contDiff_partialX hg)

/-- The exact unlocalized scalar denominator error, before cutoff and phase. -/
def b1A2DenominatorScalar (μ : ℝ) (x y : ℝ) : ℂ :=
  ((b1A2DiscreteRieszReal μ x y - b1A2LocalRieszReal μ x y : ℝ) : ℂ)

lemma b1A2DiscreteRiesz_sub_local_eq_quartic {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    b1A2DiscreteRieszReal μ x y - b1A2LocalRieszReal μ x y =
      b1A2QuarticRatio 0 μ x y -
        b1A2LocalRieszReal μ x y * b1A2QuarticRatio 1 μ x y := by
  have hQ := (b1A2HalfDenominator_pos hμ x y).ne'
  have hC := (b1A2LocalDenominator_pos hμ x y).ne'
  have hmass : massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) =
      b1A2HalfDenominator μ x y := massiveDenominator_eq_mass_add_four_cutoffRho μ x y
  have hCs : b1A2LocalDenominator μ x y = b1A2HalfDenominator μ x y -
      4 * (Real.sin (Real.pi * x) ^ 4 + Real.sin (Real.pi * y) ^ 4) := by
    rw [localDenominator_eq_massive_sub_four_sq, hmass]
  rw [hCs] at hC
  unfold b1A2DiscreteRieszReal b1A2LocalRieszReal b1A2QuarticRatio b1A2QuarticNumerator
  rw [two_sub_two_cos_eq_four_sin_sq, hmass, hCs, b1A2LocalSine_sq_eq_cutoff]
  field_simp [hQ, hC]
  ring

lemma b1A2DenominatorScalar_eq_quartic {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    b1A2DenominatorScalar μ x y = b1A2QuarticRatioComplex 0 μ x y -
      b1A2LocalRiesz μ x y * b1A2QuarticRatioComplex 1 μ x y := by
  simpa only [b1A2DenominatorScalar, b1A2QuarticRatioComplex, b1A2LocalRiesz,
    Complex.ofReal_sub, Complex.ofReal_mul] using
    congrArg (fun z : ℝ => (z : ℂ)) (b1A2DiscreteRiesz_sub_local_eq_quartic hμ x y)

lemma b1A2DenominatorScalar_eq_quartic_function {μ : ℝ} (hμ : 0 < μ) :
    b1A2DenominatorScalar μ = fun x y => b1A2QuarticRatioComplex 0 μ x y -
      b1A2LocalRiesz μ x y * b1A2QuarticRatioComplex 1 μ x y := by
  funext x y
  exact b1A2DenominatorScalar_eq_quartic hμ x y

lemma contDiff_b1A2DenominatorScalar {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2DenominatorScalar μ)) :=
  Complex.ofRealCLM.contDiff.comp
    ((contDiff_b1A2DiscreteRieszReal hμ).sub (contDiff_b1A2LocalRieszReal hμ))

lemma partialX_b1A2DenominatorScalar {μ : ℝ} (hμ : 0 < μ) :
    partialX (b1A2DenominatorScalar μ) = fun x y =>
      b1A2QuarticRatioComplexDx 0 μ x y -
        (b1A2LocalRieszDx μ x y * b1A2QuarticRatioComplex 1 μ x y +
          b1A2LocalRiesz μ x y * b1A2QuarticRatioComplexDx 1 μ x y) := by
  rw [b1A2DenominatorScalar_eq_quartic_function hμ,
    partialX_sub_high (contDiff_b1A2QuarticRatioComplex hμ 0)
      (show ContDiff ℝ ∞ (Function.uncurry (fun x y => b1A2LocalRiesz μ x y *
        b1A2QuarticRatioComplex 1 μ x y)) from
      (contDiff_b1A2LocalRiesz hμ).mul (contDiff_b1A2QuarticRatioComplex hμ 1)),
    partialX_mul_high (contDiff_b1A2LocalRiesz hμ)
      (contDiff_b1A2QuarticRatioComplex hμ 1),
    partialX_b1A2QuarticRatioComplex hμ 0, partialX_b1A2LocalRiesz hμ,
    partialX_b1A2QuarticRatioComplex hμ 1]

lemma partialY_b1A2DenominatorScalar {μ : ℝ} (hμ : 0 < μ) :
    partialY (b1A2DenominatorScalar μ) = fun x y =>
      b1A2QuarticRatioComplexDy 0 μ x y -
        (b1A2LocalRieszDy μ x y * b1A2QuarticRatioComplex 1 μ x y +
          b1A2LocalRiesz μ x y * b1A2QuarticRatioComplexDy 1 μ x y) := by
  rw [b1A2DenominatorScalar_eq_quartic_function hμ,
    partialY_sub_high (contDiff_b1A2QuarticRatioComplex hμ 0)
      (show ContDiff ℝ ∞ (Function.uncurry (fun x y => b1A2LocalRiesz μ x y *
        b1A2QuarticRatioComplex 1 μ x y)) from
      (contDiff_b1A2LocalRiesz hμ).mul (contDiff_b1A2QuarticRatioComplex hμ 1)),
    partialY_mul_high (contDiff_b1A2LocalRiesz hμ)
      (contDiff_b1A2QuarticRatioComplex hμ 1),
    partialY_b1A2QuarticRatioComplex hμ 0, partialY_b1A2LocalRiesz hμ,
    partialY_b1A2QuarticRatioComplex hμ 1]

lemma partialXX_b1A2DenominatorScalar {μ : ℝ} (hμ : 0 < μ) :
    partialX (partialX (b1A2DenominatorScalar μ)) = fun x y =>
      b1A2QuarticRatioComplexDxx 0 μ x y -
        (b1A2LocalRieszDxx μ x y * b1A2QuarticRatioComplex 1 μ x y +
          2 * b1A2LocalRieszDx μ x y * b1A2QuarticRatioComplexDx 1 μ x y +
          b1A2LocalRiesz μ x y * b1A2QuarticRatioComplexDxx 1 μ x y) := by
  rw [b1A2DenominatorScalar_eq_quartic_function hμ,
    partialXX_sub_high (contDiff_b1A2QuarticRatioComplex hμ 0)
      (show ContDiff ℝ ∞ (Function.uncurry (fun x y => b1A2LocalRiesz μ x y *
        b1A2QuarticRatioComplex 1 μ x y)) from
      (contDiff_b1A2LocalRiesz hμ).mul (contDiff_b1A2QuarticRatioComplex hμ 1)),
    partialXX_mul_phase (contDiff_b1A2LocalRiesz hμ)
      (contDiff_b1A2QuarticRatioComplex hμ 1),
    partialX_b1A2QuarticRatioComplex hμ 0, partialX_b1A2LocalRiesz hμ,
    partialX_b1A2LocalRieszDx hμ, partialX_b1A2QuarticRatioComplex hμ 1,
    partialX_b1A2QuarticRatioComplexDx hμ 1,
    partialX_b1A2QuarticRatioComplexDx hμ 0]

lemma partialYY_b1A2DenominatorScalar {μ : ℝ} (hμ : 0 < μ) :
    partialY (partialY (b1A2DenominatorScalar μ)) = fun x y =>
      b1A2QuarticRatioComplexDyy 0 μ x y -
        (b1A2LocalRieszDyy μ x y * b1A2QuarticRatioComplex 1 μ x y +
          2 * b1A2LocalRieszDy μ x y * b1A2QuarticRatioComplexDy 1 μ x y +
          b1A2LocalRiesz μ x y * b1A2QuarticRatioComplexDyy 1 μ x y) := by
  rw [b1A2DenominatorScalar_eq_quartic_function hμ,
    partialYY_sub_high (contDiff_b1A2QuarticRatioComplex hμ 0)
      (show ContDiff ℝ ∞ (Function.uncurry (fun x y => b1A2LocalRiesz μ x y *
        b1A2QuarticRatioComplex 1 μ x y)) from
      (contDiff_b1A2LocalRiesz hμ).mul (contDiff_b1A2QuarticRatioComplex hμ 1)),
    partialYY_mul_phase (contDiff_b1A2LocalRiesz hμ)
      (contDiff_b1A2QuarticRatioComplex hμ 1),
    partialY_b1A2QuarticRatioComplex hμ 0, partialY_b1A2LocalRiesz hμ,
    partialY_b1A2LocalRieszDy hμ, partialY_b1A2QuarticRatioComplex hμ 1,
    partialY_b1A2QuarticRatioComplexDy hμ 1,
    partialY_b1A2QuarticRatioComplexDy hμ 0]

lemma partialYX_b1A2DenominatorScalar {μ : ℝ} (hμ : 0 < μ) :
    partialY (partialX (b1A2DenominatorScalar μ)) = fun x y =>
      b1A2QuarticRatioComplexDxy 0 μ x y -
        (b1A2LocalRieszDxy μ x y * b1A2QuarticRatioComplex 1 μ x y +
          b1A2LocalRieszDx μ x y * b1A2QuarticRatioComplexDy 1 μ x y +
          b1A2LocalRieszDy μ x y * b1A2QuarticRatioComplexDx 1 μ x y +
          b1A2LocalRiesz μ x y * b1A2QuarticRatioComplexDxy 1 μ x y) := by
  rw [b1A2DenominatorScalar_eq_quartic_function hμ,
    partialYX_sub_high (contDiff_b1A2QuarticRatioComplex hμ 0)
      (show ContDiff ℝ ∞ (Function.uncurry (fun x y => b1A2LocalRiesz μ x y *
        b1A2QuarticRatioComplex 1 μ x y)) from
      (contDiff_b1A2LocalRiesz hμ).mul (contDiff_b1A2QuarticRatioComplex hμ 1)),
    partialYX_mul_phase (contDiff_b1A2LocalRiesz hμ)
      (contDiff_b1A2QuarticRatioComplex hμ 1),
    partialX_b1A2QuarticRatioComplex hμ 0, partialY_b1A2QuarticRatioComplexDx hμ 0,
    partialX_b1A2LocalRiesz hμ,
    partialY_b1A2LocalRieszDx hμ, partialY_b1A2LocalRiesz hμ,
    partialX_b1A2QuarticRatioComplex hμ 1, partialY_b1A2QuarticRatioComplex hμ 1,
    partialY_b1A2QuarticRatioComplexDx hμ 1]


lemma abs_b1A2LocalSine_le_two_abs_sin_half (x : ℝ) :
    |b1A2LocalSine x| ≤ 2 * |Real.sin (Real.pi * x)| := by
  unfold b1A2LocalSine
  rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
  calc
    |2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)| =
        2 * |Real.sin (Real.pi * x)| * |Real.cos (Real.pi * x)| := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * |Real.sin (Real.pi * x)| * 1 := by
      gcongr; exact Real.abs_cos_le_one _
    _ = 2 * |Real.sin (Real.pi * x)| := by ring

lemma norm_b1A2LocalRieszDx_half {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LocalRieszDx μ x y‖ ≤
      8 * Real.pi * |Real.sin (Real.pi * x)| / b1A2LocalDenominator μ x y := by
  calc
    _ ≤ 2 * (2 * Real.pi) * |b1A2LocalSine x| / b1A2LocalDenominator μ x y :=
      norm_b1A2LocalRieszDx_le hμ x y
    _ ≤ 2 * (2 * Real.pi) * (2 * |Real.sin (Real.pi * x)|) /
        b1A2LocalDenominator μ x y := by
      apply div_le_div_of_nonneg_right _ (b1A2LocalDenominator_pos hμ x y).le
      exact mul_le_mul_of_nonneg_left (abs_b1A2LocalSine_le_two_abs_sin_half x) (by positivity)
    _ = _ := by ring

lemma norm_b1A2LocalRieszDy_half {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LocalRieszDy μ x y‖ ≤
      8 * Real.pi * |Real.sin (Real.pi * y)| / b1A2LocalDenominator μ x y := by
  calc
    _ ≤ 2 * (2 * Real.pi) * |b1A2LocalSine y| / b1A2LocalDenominator μ x y :=
      norm_b1A2LocalRieszDy_le hμ x y
    _ ≤ 2 * (2 * Real.pi) * (2 * |Real.sin (Real.pi * y)|) /
        b1A2LocalDenominator μ x y := by
      apply div_le_div_of_nonneg_right _ (b1A2LocalDenominator_pos hμ x y).le
      exact mul_le_mul_of_nonneg_left (abs_b1A2LocalSine_le_two_abs_sin_half y) (by positivity)
    _ = _ := by ring

lemma scaled_rho_div_le_third {K r C : ℝ} (hK : 0 ≤ K) (hC : 0 < C)
    (h : 3 * r ≤ C) : K * r / C ≤ K / 3 := by
  apply (div_le_iff₀ hC).2
  calc
    K * r = (K / 3) * (3 * r) := by ring
    _ ≤ (K / 3) * C := mul_le_mul_of_nonneg_left h (by positivity)
    _ = K / 3 * C := by ring

/-- All mass-uniform scalar estimates on the closed tight support. -/
lemma b1A2DenominatorScalar_estimates {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖b1A2DenominatorScalar μ x y‖ ≤ 1 ∧
    ‖partialX (b1A2DenominatorScalar μ) x y‖ ≤ 20 * Real.pi ∧
    ‖partialY (b1A2DenominatorScalar μ) x y‖ ≤ 20 * Real.pi ∧
    ‖partialX (partialX (b1A2DenominatorScalar μ)) x y‖ ≤ 200 * Real.pi ^ 2 ∧
    ‖partialY (partialY (b1A2DenominatorScalar μ)) x y‖ ≤ 200 * Real.pi ^ 2 ∧
    ‖partialY (partialX (b1A2DenominatorScalar μ)) x y‖ ≤ 200 * Real.pi ^ 2 := by
  let s := Real.sin (Real.pi * x)
  let t := Real.sin (Real.pi * y)
  let r := b1A2LowCutoffRho x y
  let C := b1A2LocalDenominator μ x y
  obtain ⟨h00, h0x, h0y, h0xx, h0yy, h0xy⟩ :=
    b1A2QuarticRatio_estimates hμ (a := 0) (by simp) hρ
  obtain ⟨h10, h1x, h1y, h1xx, h1yy, h1xy⟩ :=
    b1A2QuarticRatio_estimates hμ (a := 1) (by simp) hρ
  have hr0 : 0 ≤ r := by dsimp [r, b1A2LowCutoffRho]; positivity
  have hr : r = s ^ 2 + t ^ 2 := rfl
  have hs : s ^ 2 ≤ r := by rw [hr]; nlinarith [sq_nonneg t]
  have ht : t ^ 2 ≤ r := by rw [hr]; nlinarith [sq_nonneg s]
  have hC : 0 < C := b1A2LocalDenominator_pos hμ x y
  have hC3 : 3 * r ≤ C := by
    have h := b1A2LocalDenominator_ge_mass_add_scaled_rho hρ μ
    dsimp [C, r]
    nlinarith
  have hL : ‖b1A2LocalRiesz μ x y‖ ≤ 1 := norm_b1A2LocalRiesz_le_one hμ x y
  have hLx := norm_b1A2LocalRieszDx_half hμ x y
  have hLy := norm_b1A2LocalRieszDy_half hμ x y
  have hJ00 : ‖b1A2QuarticRatioComplex 0 μ x y‖ ≤ r := by
    simpa only [b1A2QuarticRatioComplex, Complex.norm_real, Real.norm_eq_abs] using h00
  have hJ10 : ‖b1A2QuarticRatioComplex 1 μ x y‖ ≤ r := by
    simpa only [b1A2QuarticRatioComplex, Complex.norm_real, Real.norm_eq_abs] using h10
  have hJ0x : ‖b1A2QuarticRatioComplexDx 0 μ x y‖ ≤ 6 * Real.pi * |s| := by
    simpa only [b1A2QuarticRatioComplexDx, Complex.norm_real, Real.norm_eq_abs] using h0x
  have hJ0y : ‖b1A2QuarticRatioComplexDy 0 μ x y‖ ≤ 6 * Real.pi * |t| := by
    simpa only [b1A2QuarticRatioComplexDy, Complex.norm_real, Real.norm_eq_abs] using h0y
  have hJ1x : ‖b1A2QuarticRatioComplexDx 1 μ x y‖ ≤ 6 * Real.pi * |s| := by
    simpa only [b1A2QuarticRatioComplexDx, Complex.norm_real, Real.norm_eq_abs] using h1x
  have hJ1y : ‖b1A2QuarticRatioComplexDy 1 μ x y‖ ≤ 6 * Real.pi * |t| := by
    simpa only [b1A2QuarticRatioComplexDy, Complex.norm_real, Real.norm_eq_abs] using h1y
  have hJ0xx : ‖b1A2QuarticRatioComplexDxx 0 μ x y‖ ≤ 52 * Real.pi ^ 2 := by
    simpa only [b1A2QuarticRatioComplexDxx, Complex.norm_real, Real.norm_eq_abs] using h0xx
  have hJ0yy : ‖b1A2QuarticRatioComplexDyy 0 μ x y‖ ≤ 52 * Real.pi ^ 2 := by
    simpa only [b1A2QuarticRatioComplexDyy, Complex.norm_real, Real.norm_eq_abs] using h0yy
  have hJ0xy : ‖b1A2QuarticRatioComplexDxy 0 μ x y‖ ≤ 20 * Real.pi ^ 2 := by
    simpa only [b1A2QuarticRatioComplexDxy, Complex.norm_real, Real.norm_eq_abs] using h0xy
  have hJ1xx : ‖b1A2QuarticRatioComplexDxx 1 μ x y‖ ≤ 52 * Real.pi ^ 2 := by
    simpa only [b1A2QuarticRatioComplexDxx, Complex.norm_real, Real.norm_eq_abs] using h1xx
  have hJ1yy : ‖b1A2QuarticRatioComplexDyy 1 μ x y‖ ≤ 52 * Real.pi ^ 2 := by
    simpa only [b1A2QuarticRatioComplexDyy, Complex.norm_real, Real.norm_eq_abs] using h1yy
  have hJ1xy : ‖b1A2QuarticRatioComplexDxy 1 μ x y‖ ≤ 20 * Real.pi ^ 2 := by
    simpa only [b1A2QuarticRatioComplexDxy, Complex.norm_real, Real.norm_eq_abs] using h1xy
  have hLx_r : ‖b1A2LocalRieszDx μ x y‖ * r ≤ 8 / 3 * Real.pi := by
    calc
      _ ≤ (8 * Real.pi * |s| / C) * r := mul_le_mul_of_nonneg_right hLx hr0
      _ ≤ (8 * Real.pi / C) * r := by
        apply mul_le_mul_of_nonneg_right _ hr0
        apply div_le_div_of_nonneg_right _ hC.le
        simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (Real.pi * x))
          (show 0 ≤ 8 * Real.pi by positivity)
      _ = 8 * Real.pi * r / C := by ring
      _ ≤ 8 * Real.pi / 3 := scaled_rho_div_le_third (by positivity) hC hC3
      _ = 8 / 3 * Real.pi := by ring
  have hLy_r : ‖b1A2LocalRieszDy μ x y‖ * r ≤ 8 / 3 * Real.pi := by
    calc
      _ ≤ (8 * Real.pi * |t| / C) * r := mul_le_mul_of_nonneg_right hLy hr0
      _ ≤ (8 * Real.pi / C) * r := by
        apply mul_le_mul_of_nonneg_right _ hr0
        apply div_le_div_of_nonneg_right _ hC.le
        simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (Real.pi * y))
          (show 0 ≤ 8 * Real.pi by positivity)
      _ = 8 * Real.pi * r / C := by ring
      _ ≤ 8 * Real.pi / 3 := scaled_rho_div_le_third (by positivity) hC hC3
      _ = 8 / 3 * Real.pi := by ring
  have hLxx_r : ‖b1A2LocalRieszDxx μ x y‖ * r ≤ 40 / 3 * Real.pi ^ 2 := by
    calc
      _ ≤ (10 * (2 * Real.pi) ^ 2 / C) * r :=
        mul_le_mul_of_nonneg_right (norm_b1A2LocalRieszDxx_le hμ x y) hr0
      _ = 40 * Real.pi ^ 2 * r / C := by ring
      _ ≤ 40 * Real.pi ^ 2 / 3 := scaled_rho_div_le_third (by positivity) hC hC3
      _ = 40 / 3 * Real.pi ^ 2 := by ring
  have hLyy_r : ‖b1A2LocalRieszDyy μ x y‖ * r ≤ 40 / 3 * Real.pi ^ 2 := by
    calc
      _ ≤ (10 * (2 * Real.pi) ^ 2 / C) * r :=
        mul_le_mul_of_nonneg_right (norm_b1A2LocalRieszDyy_le hμ x y) hr0
      _ = 40 * Real.pi ^ 2 * r / C := by ring
      _ ≤ 40 * Real.pi ^ 2 / 3 := scaled_rho_div_le_third (by positivity) hC hC3
      _ = 40 / 3 * Real.pi ^ 2 := by ring
  have hLxy_r : ‖b1A2LocalRieszDxy μ x y‖ * r ≤ 16 * Real.pi ^ 2 := by
    calc
      _ ≤ (12 * (2 * Real.pi) ^ 2 / C) * r :=
        mul_le_mul_of_nonneg_right (norm_b1A2LocalRieszDxy_le hμ x y) hr0
      _ = 48 * Real.pi ^ 2 * r / C := by ring
      _ ≤ 48 * Real.pi ^ 2 / 3 := scaled_rho_div_le_third (by positivity) hC hC3
      _ = 16 * Real.pi ^ 2 := by ring
  have hxxcross : ‖b1A2LocalRieszDx μ x y‖ *
      ‖b1A2QuarticRatioComplexDx 1 μ x y‖ ≤ 16 * Real.pi ^ 2 := by
    calc
      _ ≤ (8 * Real.pi * |s| / C) * (6 * Real.pi * |s|) :=
        mul_le_mul hLx hJ1x (norm_nonneg _) (by positivity)
      _ = 48 * Real.pi ^ 2 * (|s| * |s|) / C := by ring
      _ = 48 * Real.pi ^ 2 * s ^ 2 / C := by
        rw [show |s| * |s| = s ^ 2 by simpa [pow_two] using sq_abs s]
      _ ≤ 48 * Real.pi ^ 2 * r / C := by gcongr
      _ ≤ 48 * Real.pi ^ 2 / 3 := scaled_rho_div_le_third (by positivity) hC hC3
      _ = 16 * Real.pi ^ 2 := by ring
  have hyycross : ‖b1A2LocalRieszDy μ x y‖ *
      ‖b1A2QuarticRatioComplexDy 1 μ x y‖ ≤ 16 * Real.pi ^ 2 := by
    calc
      _ ≤ (8 * Real.pi * |t| / C) * (6 * Real.pi * |t|) :=
        mul_le_mul hLy hJ1y (norm_nonneg _) (by positivity)
      _ = 48 * Real.pi ^ 2 * (|t| * |t|) / C := by ring
      _ = 48 * Real.pi ^ 2 * t ^ 2 / C := by
        rw [show |t| * |t| = t ^ 2 by simpa [pow_two] using sq_abs t]
      _ ≤ 48 * Real.pi ^ 2 * r / C := by gcongr
      _ ≤ 48 * Real.pi ^ 2 / 3 := scaled_rho_div_le_third (by positivity) hC hC3
      _ = 16 * Real.pi ^ 2 := by ring
  have hxycross : ‖b1A2LocalRieszDx μ x y‖ *
      ‖b1A2QuarticRatioComplexDy 1 μ x y‖ ≤ 16 * Real.pi ^ 2 := by
    calc
      _ ≤ (8 * Real.pi * |s| / C) * (6 * Real.pi * |t|) :=
        mul_le_mul hLx hJ1y (norm_nonneg _) (by positivity)
      _ = 48 * Real.pi ^ 2 * (|s| * |t|) / C := by ring
      _ ≤ 48 * Real.pi ^ 2 * (r / 2) / C := by
        apply div_le_div_of_nonneg_right _ hC.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (|s| - |t|), sq_abs s, sq_abs t]
      _ = 24 * Real.pi ^ 2 * r / C := by ring
      _ ≤ 24 * Real.pi ^ 2 / 3 := scaled_rho_div_le_third (by positivity) hC hC3
      _ ≤ 16 * Real.pi ^ 2 := by nlinarith [sq_nonneg Real.pi]
  have hyxcross : ‖b1A2LocalRieszDy μ x y‖ *
      ‖b1A2QuarticRatioComplexDx 1 μ x y‖ ≤ 16 * Real.pi ^ 2 := by
    calc
      _ ≤ (8 * Real.pi * |t| / C) * (6 * Real.pi * |s|) :=
        mul_le_mul hLy hJ1x (norm_nonneg _) (by positivity)
      _ = 48 * Real.pi ^ 2 * (|t| * |s|) / C := by ring
      _ ≤ 48 * Real.pi ^ 2 * (r / 2) / C := by
        apply div_le_div_of_nonneg_right _ hC.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (|s| - |t|), sq_abs s, sq_abs t]
      _ = 24 * Real.pi ^ 2 * r / C := by ring
      _ ≤ 24 * Real.pi ^ 2 / 3 := scaled_rho_div_le_third (by positivity) hC hC3
      _ ≤ 16 * Real.pi ^ 2 := by nlinarith [sq_nonneg Real.pi]
  have h0 : ‖b1A2DenominatorScalar μ x y‖ ≤ 1 := by
    rw [b1A2DenominatorScalar_eq_quartic hμ]
    calc
      _ ≤ ‖b1A2QuarticRatioComplex 0 μ x y‖ +
          ‖b1A2LocalRiesz μ x y * b1A2QuarticRatioComplex 1 μ x y‖ := norm_sub_le _ _
      _ = ‖b1A2QuarticRatioComplex 0 μ x y‖ + ‖b1A2LocalRiesz μ x y‖ *
          ‖b1A2QuarticRatioComplex 1 μ x y‖ := by rw [norm_mul]
      _ ≤ r + 1 * r := add_le_add hJ00 (mul_le_mul hL hJ10 (norm_nonneg _) (by norm_num))
      _ ≤ 1 := by dsimp [r] at hρ ⊢; nlinarith
  have hx : ‖partialX (b1A2DenominatorScalar μ) x y‖ ≤ 20 * Real.pi := by
    rw [partialX_b1A2DenominatorScalar hμ]
    have hs1 : |s| ≤ 1 := Real.abs_sin_le_one _
    have hA : ‖b1A2QuarticRatioComplexDx 0 μ x y‖ ≤ 6 * Real.pi := by
      apply hJ0x.trans
      simpa using mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 6 * Real.pi by positivity)
    have hB : ‖b1A2LocalRieszDx μ x y‖ * ‖b1A2QuarticRatioComplex 1 μ x y‖ ≤
        8 / 3 * Real.pi := (mul_le_mul_of_nonneg_left hJ10 (norm_nonneg _)).trans hLx_r
    have hH : ‖b1A2LocalRiesz μ x y‖ * ‖b1A2QuarticRatioComplexDx 1 μ x y‖ ≤
        6 * Real.pi := by
      calc
        _ ≤ 1 * (6 * Real.pi * |s|) := mul_le_mul hL hJ1x (norm_nonneg _) (by norm_num)
        _ ≤ 6 * Real.pi := by
          simpa using mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 6 * Real.pi by positivity)
    calc
      _ ≤ ‖b1A2QuarticRatioComplexDx 0 μ x y‖ +
          (‖b1A2LocalRieszDx μ x y‖ * ‖b1A2QuarticRatioComplex 1 μ x y‖ +
            ‖b1A2LocalRiesz μ x y‖ * ‖b1A2QuarticRatioComplexDx 1 μ x y‖) := by
        refine (norm_sub_le _ _).trans (add_le_add (le_refl _) ?_)
        calc
          _ ≤ ‖b1A2LocalRieszDx μ x y * b1A2QuarticRatioComplex 1 μ x y‖ +
              ‖b1A2LocalRiesz μ x y * b1A2QuarticRatioComplexDx 1 μ x y‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul]
      _ ≤ 6 * Real.pi + (8 / 3 * Real.pi + 6 * Real.pi) := add_le_add hA (add_le_add hB hH)
      _ ≤ 20 * Real.pi := by nlinarith [Real.pi_pos]
  have hy : ‖partialY (b1A2DenominatorScalar μ) x y‖ ≤ 20 * Real.pi := by
    rw [partialY_b1A2DenominatorScalar hμ]
    have ht1 : |t| ≤ 1 := Real.abs_sin_le_one _
    have hA : ‖b1A2QuarticRatioComplexDy 0 μ x y‖ ≤ 6 * Real.pi := by
      apply hJ0y.trans
      simpa using mul_le_mul_of_nonneg_left ht1 (show 0 ≤ 6 * Real.pi by positivity)
    have hB : ‖b1A2LocalRieszDy μ x y‖ * ‖b1A2QuarticRatioComplex 1 μ x y‖ ≤
        8 / 3 * Real.pi := (mul_le_mul_of_nonneg_left hJ10 (norm_nonneg _)).trans hLy_r
    have hH : ‖b1A2LocalRiesz μ x y‖ * ‖b1A2QuarticRatioComplexDy 1 μ x y‖ ≤
        6 * Real.pi := by
      calc
        _ ≤ 1 * (6 * Real.pi * |t|) := mul_le_mul hL hJ1y (norm_nonneg _) (by norm_num)
        _ ≤ 6 * Real.pi := by
          simpa using mul_le_mul_of_nonneg_left ht1 (show 0 ≤ 6 * Real.pi by positivity)
    calc
      _ ≤ ‖b1A2QuarticRatioComplexDy 0 μ x y‖ +
          (‖b1A2LocalRieszDy μ x y‖ * ‖b1A2QuarticRatioComplex 1 μ x y‖ +
            ‖b1A2LocalRiesz μ x y‖ * ‖b1A2QuarticRatioComplexDy 1 μ x y‖) := by
        refine (norm_sub_le _ _).trans (add_le_add (le_refl _) ?_)
        calc
          _ ≤ ‖b1A2LocalRieszDy μ x y * b1A2QuarticRatioComplex 1 μ x y‖ +
              ‖b1A2LocalRiesz μ x y * b1A2QuarticRatioComplexDy 1 μ x y‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul]
      _ ≤ 6 * Real.pi + (8 / 3 * Real.pi + 6 * Real.pi) := add_le_add hA (add_le_add hB hH)
      _ ≤ 20 * Real.pi := by nlinarith [Real.pi_pos]
  have hxx : ‖partialX (partialX (b1A2DenominatorScalar μ)) x y‖ ≤ 200 * Real.pi ^ 2 := by
    rw [partialXX_b1A2DenominatorScalar hμ]
    have hB : ‖b1A2LocalRieszDxx μ x y‖ * ‖b1A2QuarticRatioComplex 1 μ x y‖ ≤
        40 / 3 * Real.pi ^ 2 := (mul_le_mul_of_nonneg_left hJ10 (norm_nonneg _)).trans hLxx_r
    have hH : ‖b1A2LocalRiesz μ x y‖ * ‖b1A2QuarticRatioComplexDxx 1 μ x y‖ ≤
        52 * Real.pi ^ 2 := (mul_le_mul hL hJ1xx (norm_nonneg _) (by norm_num)).trans (by ring_nf; rfl)
    calc
      _ ≤ ‖b1A2QuarticRatioComplexDxx 0 μ x y‖ +
          (‖b1A2LocalRieszDxx μ x y‖ * ‖b1A2QuarticRatioComplex 1 μ x y‖ +
            2 * (‖b1A2LocalRieszDx μ x y‖ * ‖b1A2QuarticRatioComplexDx 1 μ x y‖) +
            ‖b1A2LocalRiesz μ x y‖ * ‖b1A2QuarticRatioComplexDxx 1 μ x y‖) :=
        (norm_sub_le _ _).trans (add_le_add (le_refl _) norm_phase_three_products_le)
      _ ≤ 52 * Real.pi ^ 2 + (40 / 3 * Real.pi ^ 2 + 2 * (16 * Real.pi ^ 2) +
          52 * Real.pi ^ 2) :=
        add_le_add hJ0xx (add_le_add (add_le_add hB
          (mul_le_mul_of_nonneg_left hxxcross (by norm_num))) hH)
      _ ≤ 200 * Real.pi ^ 2 := by nlinarith [sq_nonneg Real.pi]
  have hyy : ‖partialY (partialY (b1A2DenominatorScalar μ)) x y‖ ≤ 200 * Real.pi ^ 2 := by
    rw [partialYY_b1A2DenominatorScalar hμ]
    have hB : ‖b1A2LocalRieszDyy μ x y‖ * ‖b1A2QuarticRatioComplex 1 μ x y‖ ≤
        40 / 3 * Real.pi ^ 2 := (mul_le_mul_of_nonneg_left hJ10 (norm_nonneg _)).trans hLyy_r
    have hH : ‖b1A2LocalRiesz μ x y‖ * ‖b1A2QuarticRatioComplexDyy 1 μ x y‖ ≤
        52 * Real.pi ^ 2 := (mul_le_mul hL hJ1yy (norm_nonneg _) (by norm_num)).trans (by ring_nf; rfl)
    calc
      _ ≤ ‖b1A2QuarticRatioComplexDyy 0 μ x y‖ +
          (‖b1A2LocalRieszDyy μ x y‖ * ‖b1A2QuarticRatioComplex 1 μ x y‖ +
            2 * (‖b1A2LocalRieszDy μ x y‖ * ‖b1A2QuarticRatioComplexDy 1 μ x y‖) +
            ‖b1A2LocalRiesz μ x y‖ * ‖b1A2QuarticRatioComplexDyy 1 μ x y‖) :=
        (norm_sub_le _ _).trans (add_le_add (le_refl _) norm_phase_three_products_le)
      _ ≤ 52 * Real.pi ^ 2 + (40 / 3 * Real.pi ^ 2 + 2 * (16 * Real.pi ^ 2) +
          52 * Real.pi ^ 2) :=
        add_le_add hJ0yy (add_le_add (add_le_add hB
          (mul_le_mul_of_nonneg_left hyycross (by norm_num))) hH)
      _ ≤ 200 * Real.pi ^ 2 := by nlinarith [sq_nonneg Real.pi]
  have hxy : ‖partialY (partialX (b1A2DenominatorScalar μ)) x y‖ ≤ 200 * Real.pi ^ 2 := by
    rw [partialYX_b1A2DenominatorScalar hμ]
    have hB : ‖b1A2LocalRieszDxy μ x y‖ * ‖b1A2QuarticRatioComplex 1 μ x y‖ ≤
        16 * Real.pi ^ 2 := (mul_le_mul_of_nonneg_left hJ10 (norm_nonneg _)).trans hLxy_r
    have hH : ‖b1A2LocalRiesz μ x y‖ * ‖b1A2QuarticRatioComplexDxy 1 μ x y‖ ≤
        20 * Real.pi ^ 2 := (mul_le_mul hL hJ1xy (norm_nonneg _) (by norm_num)).trans (by ring_nf; rfl)
    calc
      _ ≤ ‖b1A2QuarticRatioComplexDxy 0 μ x y‖ +
          (‖b1A2LocalRieszDxy μ x y‖ * ‖b1A2QuarticRatioComplex 1 μ x y‖ +
            ‖b1A2LocalRieszDx μ x y‖ * ‖b1A2QuarticRatioComplexDy 1 μ x y‖ +
            ‖b1A2LocalRieszDy μ x y‖ * ‖b1A2QuarticRatioComplexDx 1 μ x y‖ +
            ‖b1A2LocalRiesz μ x y‖ * ‖b1A2QuarticRatioComplexDxy 1 μ x y‖) :=
        (norm_sub_le _ _).trans (add_le_add (le_refl _) norm_phase_four_products_le)
      _ ≤ 20 * Real.pi ^ 2 + (16 * Real.pi ^ 2 + 16 * Real.pi ^ 2 +
          16 * Real.pi ^ 2 + 20 * Real.pi ^ 2) :=
        add_le_add hJ0xy (add_le_add (add_le_add (add_le_add hB hxycross) hyxcross) hH)
      _ ≤ 200 * Real.pi ^ 2 := by nlinarith [sq_nonneg Real.pi]
  exact ⟨h0, hx, hy, hxx, hyy, hxy⟩


/-- Fixed nonsingular factor multiplying the scalar denominator error. -/
def b1A2DenominatorFactor (x y : ℝ) : ℂ := b1A2LowCutoff x y * b1A2LowPhase x y

lemma contDiff_b1A2DenominatorFactor :
    ContDiff ℝ ∞ (Function.uncurry b1A2DenominatorFactor) :=
  contDiff_b1A2LowCutoff.mul contDiff_b1A2LowPhase
lemma periodic_x_b1A2DenominatorFactor (y : ℝ) :
    Function.Periodic (fun x => b1A2DenominatorFactor x y) 1 := by
  intro x
  exact congrArg₂ (· * ·) (periodic_x_b1A2LowCutoff y x) (periodic_x_b1A2LowPhase y x)
lemma periodic_y_b1A2DenominatorFactor (x : ℝ) :
    Function.Periodic (b1A2DenominatorFactor x) 1 := by
  intro y
  exact congrArg₂ (· * ·) (periodic_y_b1A2LowCutoff x y) (periodic_y_b1A2LowPhase x y)

lemma b1A2LowDenominatorRemainder_eq_factor (μ : ℝ) :
    b1A2LowDenominatorRemainder μ = fun x y =>
      b1A2DenominatorFactor x y * b1A2DenominatorScalar μ x y := rfl

lemma exists_b1A2DenominatorFactor_bound : ∃ K : ℝ, 0 ≤ K ∧
    (∀ x y, ‖b1A2DenominatorFactor x y‖ ≤ K) ∧
    (∀ x y, ‖partialX b1A2DenominatorFactor x y‖ ≤ K) ∧
    (∀ x y, ‖partialY b1A2DenominatorFactor x y‖ ≤ K) ∧
    (∀ x y, ‖partialX (partialX b1A2DenominatorFactor) x y‖ ≤ K) ∧
    (∀ x y, ‖partialY (partialY b1A2DenominatorFactor) x y‖ ≤ K) ∧
    (∀ x y, ‖partialY (partialX b1A2DenominatorFactor) x y‖ ≤ K) := by
  let A := b1A2DenominatorFactor
  have hc := contDiff_b1A2DenominatorFactor
  have hdata := periodicMixedSecondOrder_of_contDiff hc
    periodic_x_b1A2DenominatorFactor periodic_y_b1A2DenominatorFactor
  obtain ⟨C0, h00, h0⟩ := exists_norm_bound_of_continuous_of_periodic_two
    hc.continuous hdata.periodic_x_m hdata.periodic_y_m
  obtain ⟨Cx, hx0, hx⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialX hc).continuous hdata.periodic_x_mx hdata.periodic_y_mx
  obtain ⟨Cy, hy0, hy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialY hc).continuous
    (periodicX_partialY (hc.differentiable (by simp)) hdata.periodic_x_m)
    hdata.periodic_y_my
  obtain ⟨Cxx, hxx0, hxx⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialX (contDiff_partialX hc)).continuous hdata.periodic_x_mx2
    (periodicY_partialX ((contDiff_partialX hc).differentiable (by simp)) hdata.periodic_y_mx)
  obtain ⟨Cyy, hyy0, hyy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialY (contDiff_partialY hc)).continuous
    (periodicX_partialY ((contDiff_partialY hc).differentiable (by simp))
      (periodicX_partialY (hc.differentiable (by simp)) hdata.periodic_x_m))
    (periodicY_partialY ((contDiff_partialY hc).differentiable (by simp)) hdata.periodic_y_my)
  obtain ⟨Cxy, hxy0, hxy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialY (contDiff_partialX hc)).continuous
    (periodicX_partialY ((contDiff_partialX hc).differentiable (by simp)) hdata.periodic_x_mx)
    (periodicY_partialY ((contDiff_partialX hc).differentiable (by simp)) hdata.periodic_y_mx)
  refine ⟨C0 + Cx + Cy + Cxx + Cyy + Cxy, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x y => (h0 x y).trans (by linarith)
  · exact fun x y => (hx x y).trans (by linarith)
  · exact fun x y => (hy x y).trans (by linarith)
  · exact fun x y => (hxx x y).trans (by linarith)
  · exact fun x y => (hyy x y).trans (by linarith)
  · exact fun x y => (hxy x y).trans (by linarith)

noncomputable def b1A2DenominatorFactorBound : ℝ :=
  Classical.choose exists_b1A2DenominatorFactor_bound
lemma b1A2DenominatorFactorBound_nonneg : 0 ≤ b1A2DenominatorFactorBound :=
  (Classical.choose_spec exists_b1A2DenominatorFactor_bound).1
lemma norm_b1A2DenominatorFactor_le (x y : ℝ) :
    ‖b1A2DenominatorFactor x y‖ ≤ b1A2DenominatorFactorBound :=
  (Classical.choose_spec exists_b1A2DenominatorFactor_bound).2.1 x y
lemma norm_partialX_b1A2DenominatorFactor_le (x y : ℝ) :
    ‖partialX b1A2DenominatorFactor x y‖ ≤ b1A2DenominatorFactorBound :=
  (Classical.choose_spec exists_b1A2DenominatorFactor_bound).2.2.1 x y
lemma norm_partialY_b1A2DenominatorFactor_le (x y : ℝ) :
    ‖partialY b1A2DenominatorFactor x y‖ ≤ b1A2DenominatorFactorBound :=
  (Classical.choose_spec exists_b1A2DenominatorFactor_bound).2.2.2.1 x y
lemma norm_partialXX_b1A2DenominatorFactor_le (x y : ℝ) :
    ‖partialX (partialX b1A2DenominatorFactor) x y‖ ≤ b1A2DenominatorFactorBound :=
  (Classical.choose_spec exists_b1A2DenominatorFactor_bound).2.2.2.2.1 x y
lemma norm_partialYY_b1A2DenominatorFactor_le (x y : ℝ) :
    ‖partialY (partialY b1A2DenominatorFactor) x y‖ ≤ b1A2DenominatorFactorBound :=
  (Classical.choose_spec exists_b1A2DenominatorFactor_bound).2.2.2.2.2.1 x y
lemma norm_partialXY_b1A2DenominatorFactor_le (x y : ℝ) :
    ‖partialY (partialX b1A2DenominatorFactor) x y‖ ≤ b1A2DenominatorFactorBound :=
  (Classical.choose_spec exists_b1A2DenominatorFactor_bound).2.2.2.2.2.2 x y

lemma b1A2LowDenominatorRemainder_eventually_zero {μ : ℝ} {x y : ℝ}
    (hρ : (3 / 16 : ℝ) < b1A2LowCutoffRho x y) :
    Function.uncurry (b1A2LowDenominatorRemainder μ) =ᶠ[𝓝 (x, y)] 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | (3 / 16 : ℝ) < b1A2LowCutoffRho p.1 p.2} :=
    isOpen_lt continuous_const contDiff_b1A2LowCutoffRho.continuous
  filter_upwards [hopen.mem_nhds hρ] with p hp
  change ((b1A2LowCutoffReal p.1 p.2 : ℂ) * b1A2LowPhase p.1 p.2 *
    ((b1A2DiscreteRieszReal μ p.1 p.2 - b1A2LocalRieszReal μ p.1 p.2 : ℝ) : ℂ)) = 0
  rw [b1A2LowCutoffReal_eq_zero hp.le]
  simp

lemma b1A2LowDenominatorRemainderDxx_eq_zero_of_high {μ : ℝ} {x y : ℝ}
    (hρ : (3 / 16 : ℝ) < b1A2LowCutoffRho x y) :
    partialX (partialX (b1A2LowDenominatorRemainder μ)) x y = 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | (3 / 16 : ℝ) < b1A2LowCutoffRho p.1 p.2} :=
    isOpen_lt continuous_const contDiff_b1A2LowCutoffRho.continuous
  have hx : Function.uncurry (partialX (b1A2LowDenominatorRemainder μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    exact partialX_zero_congr_phase (b1A2LowDenominatorRemainder_eventually_zero hp)
  exact partialX_zero_congr_phase hx
lemma b1A2LowDenominatorRemainderDyy_eq_zero_of_high {μ : ℝ} {x y : ℝ}
    (hρ : (3 / 16 : ℝ) < b1A2LowCutoffRho x y) :
    partialY (partialY (b1A2LowDenominatorRemainder μ)) x y = 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | (3 / 16 : ℝ) < b1A2LowCutoffRho p.1 p.2} :=
    isOpen_lt continuous_const contDiff_b1A2LowCutoffRho.continuous
  have hy : Function.uncurry (partialY (b1A2LowDenominatorRemainder μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    exact partialY_zero_congr_phase (b1A2LowDenominatorRemainder_eventually_zero hp)
  exact partialY_zero_congr_phase hy
lemma b1A2LowDenominatorRemainderDxy_eq_zero_of_high {μ : ℝ} {x y : ℝ}
    (hρ : (3 / 16 : ℝ) < b1A2LowCutoffRho x y) :
    partialY (partialX (b1A2LowDenominatorRemainder μ)) x y = 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | (3 / 16 : ℝ) < b1A2LowCutoffRho p.1 p.2} :=
    isOpen_lt continuous_const contDiff_b1A2LowCutoffRho.continuous
  have hx : Function.uncurry (partialX (b1A2LowDenominatorRemainder μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    exact partialX_zero_congr_phase (b1A2LowDenominatorRemainder_eventually_zero hp)
  exact partialY_zero_congr_phase hx

noncomputable def b1A2LowDenominatorSecondDerivativeBound : ℝ :=
  b1A2DenominatorFactorBound * (1 + 2 * (20 * Real.pi) + 200 * Real.pi ^ 2)
lemma b1A2LowDenominatorSecondDerivativeBound_nonneg :
    0 ≤ b1A2LowDenominatorSecondDerivativeBound := by
  unfold b1A2LowDenominatorSecondDerivativeBound
  exact mul_nonneg b1A2DenominatorFactorBound_nonneg (by positivity)

lemma norm_b1A2LowDenominatorRemainderDxx_support {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialX (partialX (b1A2LowDenominatorRemainder μ)) x y‖ ≤
      b1A2LowDenominatorSecondDerivativeBound := by
  obtain ⟨h0, hx, hy, hxx, hyy, hxy⟩ := b1A2DenominatorScalar_estimates hμ hρ
  rw [b1A2LowDenominatorRemainder_eq_factor,
    partialXX_mul_phase contDiff_b1A2DenominatorFactor (contDiff_b1A2DenominatorScalar hμ)]
  unfold b1A2LowDenominatorSecondDerivativeBound
  convert norm_phase_three_uniform_le b1A2DenominatorFactorBound_nonneg
    (norm_partialXX_b1A2DenominatorFactor_le x y) h0
    (norm_partialX_b1A2DenominatorFactor_le x y) hx
    (norm_b1A2DenominatorFactor_le x y) hxx using 1 <;> ring
lemma norm_b1A2LowDenominatorRemainderDyy_support {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialY (partialY (b1A2LowDenominatorRemainder μ)) x y‖ ≤
      b1A2LowDenominatorSecondDerivativeBound := by
  obtain ⟨h0, hx, hy, hxx, hyy, hxy⟩ := b1A2DenominatorScalar_estimates hμ hρ
  rw [b1A2LowDenominatorRemainder_eq_factor,
    partialYY_mul_phase contDiff_b1A2DenominatorFactor (contDiff_b1A2DenominatorScalar hμ)]
  unfold b1A2LowDenominatorSecondDerivativeBound
  convert norm_phase_three_uniform_le b1A2DenominatorFactorBound_nonneg
    (norm_partialYY_b1A2DenominatorFactor_le x y) h0
    (norm_partialY_b1A2DenominatorFactor_le x y) hy
    (norm_b1A2DenominatorFactor_le x y) hyy using 1 <;> ring
lemma norm_b1A2LowDenominatorRemainderDxy_support {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialY (partialX (b1A2LowDenominatorRemainder μ)) x y‖ ≤
      b1A2LowDenominatorSecondDerivativeBound := by
  obtain ⟨h0, hx, hy, hxx, hyy, hxy⟩ := b1A2DenominatorScalar_estimates hμ hρ
  rw [b1A2LowDenominatorRemainder_eq_factor,
    partialYX_mul_phase contDiff_b1A2DenominatorFactor (contDiff_b1A2DenominatorScalar hμ)]
  unfold b1A2LowDenominatorSecondDerivativeBound
  convert norm_phase_four_uniform_le b1A2DenominatorFactorBound_nonneg
    (norm_partialXY_b1A2DenominatorFactor_le x y) h0
    (norm_partialX_b1A2DenominatorFactor_le x y) hy
    (norm_partialY_b1A2DenominatorFactor_le x y) hx
    (norm_b1A2DenominatorFactor_le x y) hxy using 1 <;> ring

 theorem norm_b1A2LowDenominatorRemainderDxx_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖partialX (partialX (b1A2LowDenominatorRemainder μ)) x y‖ ≤
      b1A2LowDenominatorSecondDerivativeBound := by
  by_cases hρ : (3 / 16 : ℝ) < b1A2LowCutoffRho x y
  · rw [b1A2LowDenominatorRemainderDxx_eq_zero_of_high hρ, norm_zero]
    exact b1A2LowDenominatorSecondDerivativeBound_nonneg
  · exact norm_b1A2LowDenominatorRemainderDxx_support hμ (le_of_not_gt hρ)
theorem norm_b1A2LowDenominatorRemainderDyy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖partialY (partialY (b1A2LowDenominatorRemainder μ)) x y‖ ≤
      b1A2LowDenominatorSecondDerivativeBound := by
  by_cases hρ : (3 / 16 : ℝ) < b1A2LowCutoffRho x y
  · rw [b1A2LowDenominatorRemainderDyy_eq_zero_of_high hρ, norm_zero]
    exact b1A2LowDenominatorSecondDerivativeBound_nonneg
  · exact norm_b1A2LowDenominatorRemainderDyy_support hμ (le_of_not_gt hρ)
theorem norm_b1A2LowDenominatorRemainderDxy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖partialY (partialX (b1A2LowDenominatorRemainder μ)) x y‖ ≤
      b1A2LowDenominatorSecondDerivativeBound := by
  by_cases hρ : (3 / 16 : ℝ) < b1A2LowCutoffRho x y
  · rw [b1A2LowDenominatorRemainderDxy_eq_zero_of_high hρ, norm_zero]
    exact b1A2LowDenominatorSecondDerivativeBound_nonneg
  · exact norm_b1A2LowDenominatorRemainderDxy_support hμ (le_of_not_gt hρ)

/-- The three formerly open fields, with one fixed mass-independent constant. -/
theorem b1A2LowDenominatorSecondOrderData :
    B1A2LowDenominatorSecondOrderData b1A2LowDenominatorSecondDerivativeBound
      b1A2LowDenominatorSecondDerivativeBound b1A2LowDenominatorSecondDerivativeBound where
  nonneg_x := b1A2LowDenominatorSecondDerivativeBound_nonneg
  nonneg_y := b1A2LowDenominatorSecondDerivativeBound_nonneg
  nonneg_xy := b1A2LowDenominatorSecondDerivativeBound_nonneg
  bound_xx := fun hμ => norm_b1A2LowDenominatorRemainderDxx_le hμ
  bound_yy := fun hμ => norm_b1A2LowDenominatorRemainderDyy_le hμ
  bound_xy := fun hμ => norm_b1A2LowDenominatorRemainderDxy_le hμ

/-- Closed strong-(1,1) gate for the literal denominator remainder. -/
theorem hasStrongType_one_one_b1A2LowDenominatorRemainder_closed {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicKernel2 (b1A2LowDenominatorRemainder μ)))
      1 1 Measure.count Measure.count
      (ENNReal.ofReal (b1A2LowDenominatorL1Bound
        b1A2LowDenominatorSecondDerivativeBound b1A2LowDenominatorSecondDerivativeBound
        b1A2LowDenominatorSecondDerivativeBound)) :=
  hasStrongType_one_one_b1A2LowDenominatorRemainder b1A2LowDenominatorSecondOrderData hμ

end
end SquareIce.MassiveMultiplier
