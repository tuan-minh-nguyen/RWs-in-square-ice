import SquareIce.Analysis.MassiveSymbolMixedBounds

/-
Provenance: this derivative development was drafted as
`.ultramath/smwq7ag31/m8/FirstFamilyB1A2.lean` by member m8 of that earlier
swarm.  It is copied here with its literal formulas and proofs preserved;
member m3 of `smwq89bh2` independently rebuilt it and completed its bounds
in `FirstFamilyB1A2Bounds.lean`.
-/

/-!
# The mixed first-family symbol `b₁ A₂`

The literal symbol is normalized by
`-(exp(i x) - 1)^2 = exp(i x) * (2 - 2 cos x)`.
It is a bounded trigonometric polynomial times `1 - K`, where
`K = (μ + 2 - 2 cos y) / (μ + Λ)`.  This file computes coordinate partials
of `K` through total order three; subsequent sections assemble the literal
symbol.  No environmental symmetry or model multiplier is used.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section
open Transverse

/-- The numerator of `K`; it is independent of `x`. -/
def transverseMassNumerator (μ y : ℝ) : ℝ := massiveDenominator μ 0 y

/-- The transverse quotient in the exact `b₁ A₂` normalization. -/
def transverseMassQuotient (μ x y : ℝ) : ℝ :=
  transverseMassNumerator μ y / massiveDenominator μ x y

lemma transverseMassNumerator_pos {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    0 < transverseMassNumerator μ y :=
  massiveDenominator_pos (x := 0) (y := y) hμ

lemma transverseMassNumerator_le_denominator (μ x y : ℝ) :
    transverseMassNumerator μ y ≤ massiveDenominator μ x y := by
  unfold transverseMassNumerator massiveDenominator massiveLambda
  have hx : 0 ≤ 2 - 2 * Real.cos x := by
    linarith [Real.neg_one_le_cos x, Real.cos_le_one x]
  rw [Real.cos_zero]
  linarith

lemma denominator_sub_transverseMassNumerator (μ x y : ℝ) :
    massiveDenominator μ x y - transverseMassNumerator μ y = 2 - 2 * Real.cos x := by
  unfold transverseMassNumerator massiveDenominator massiveLambda
  rw [Real.cos_zero]
  ring

lemma transverseMassQuotient_nonneg {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    0 ≤ transverseMassQuotient μ x y :=
  div_nonneg (transverseMassNumerator_pos hμ y).le
    (massiveDenominator_pos (x := x) (y := y) hμ).le

lemma transverseMassQuotient_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    transverseMassQuotient μ x y ≤ 1 := by
  rw [transverseMassQuotient, div_le_one (massiveDenominator_pos (x := x) (y := y) hμ)]
  exact transverseMassNumerator_le_denominator μ x y

lemma abs_transverseMassQuotient_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    |transverseMassQuotient μ x y| ≤ 1 := by
  rw [abs_of_nonneg (transverseMassQuotient_nonneg hμ x y)]
  exact transverseMassQuotient_le_one hμ x y

lemma hasDerivAt_transverseMassNumerator_y (μ y : ℝ) :
    HasDerivAt (fun t => transverseMassNumerator μ t) (lambdaD1 y) y :=
  hasDerivAt_massiveDenominator_y μ 0 y

/-- Exact first three pure-`x` partials of `K`. -/
def transverseMassQuotientX (μ x y : ℝ) : ℝ :=
  -transverseMassNumerator μ y * lambdaD1 x / massiveDenominator μ x y ^ 2

def transverseMassQuotientX2 (μ x y : ℝ) : ℝ :=
  -transverseMassNumerator μ y * lambdaD2 x / massiveDenominator μ x y ^ 2 +
    2 * transverseMassNumerator μ y * lambdaD1 x ^ 2 / massiveDenominator μ x y ^ 3

def transverseMassQuotientX3 (μ x y : ℝ) : ℝ :=
  -transverseMassNumerator μ y * lambdaD3 x / massiveDenominator μ x y ^ 2 +
    6 * transverseMassNumerator μ y * lambdaD2 x * lambdaD1 x /
      massiveDenominator μ x y ^ 3 -
    6 * transverseMassNumerator μ y * lambdaD1 x ^ 3 / massiveDenominator μ x y ^ 4

/-- Exact first three pure-`y` partials of `K`. -/
def transverseMassQuotientY (μ x y : ℝ) : ℝ :=
  lambdaD1 y / massiveDenominator μ x y -
    transverseMassNumerator μ y * lambdaD1 y / massiveDenominator μ x y ^ 2

def transverseMassQuotientY2 (μ x y : ℝ) : ℝ :=
  lambdaD2 y / massiveDenominator μ x y -
    2 * lambdaD1 y ^ 2 / massiveDenominator μ x y ^ 2 -
    transverseMassNumerator μ y * lambdaD2 y / massiveDenominator μ x y ^ 2 +
    2 * transverseMassNumerator μ y * lambdaD1 y ^ 2 / massiveDenominator μ x y ^ 3

def transverseMassQuotientY3 (μ x y : ℝ) : ℝ :=
  lambdaD3 y / massiveDenominator μ x y -
    3 * lambdaD2 y * lambdaD1 y / massiveDenominator μ x y ^ 2 -
    3 * lambdaD1 y * lambdaD2 y / massiveDenominator μ x y ^ 2 +
    6 * lambdaD1 y ^ 3 / massiveDenominator μ x y ^ 3 -
    transverseMassNumerator μ y * lambdaD3 y / massiveDenominator μ x y ^ 2 +
    6 * transverseMassNumerator μ y * lambdaD1 y * lambdaD2 y /
      massiveDenominator μ x y ^ 3 -
    6 * transverseMassNumerator μ y * lambdaD1 y ^ 3 / massiveDenominator μ x y ^ 4

/-- Exact mixed partials `(1,1)`, `(2,1)`, and `(1,2)` of `K`. -/
def transverseMassQuotientXY (μ x y : ℝ) : ℝ :=
  -lambdaD1 y * lambdaD1 x / massiveDenominator μ x y ^ 2 +
    2 * transverseMassNumerator μ y * lambdaD1 x * lambdaD1 y /
      massiveDenominator μ x y ^ 3

def transverseMassQuotientX2Y (μ x y : ℝ) : ℝ :=
  -lambdaD1 y * lambdaD2 x / massiveDenominator μ x y ^ 2 +
    2 * transverseMassNumerator μ y * lambdaD2 x * lambdaD1 y /
      massiveDenominator μ x y ^ 3 +
    2 * lambdaD1 y * lambdaD1 x ^ 2 / massiveDenominator μ x y ^ 3 -
    6 * transverseMassNumerator μ y * lambdaD1 x ^ 2 * lambdaD1 y /
      massiveDenominator μ x y ^ 4

def transverseMassQuotientXY2 (μ x y : ℝ) : ℝ :=
  -lambdaD2 y * lambdaD1 x / massiveDenominator μ x y ^ 2 +
    4 * lambdaD1 y * lambdaD1 x * lambdaD1 y / massiveDenominator μ x y ^ 3 +
    2 * transverseMassNumerator μ y * lambdaD1 x * lambdaD2 y /
      massiveDenominator μ x y ^ 3 -
    6 * transverseMassNumerator μ y * lambdaD1 x * lambdaD1 y ^ 2 /
      massiveDenominator μ x y ^ 4

lemma hasDerivAt_transverseMassQuotient_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => transverseMassQuotient μ t y)
      (transverseMassQuotientX μ x y) x := by
  have hQ := hasDerivAt_massiveDenominator μ x y
  have hQ0 := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  have hN : HasDerivAt (fun _ : ℝ => transverseMassNumerator μ y) 0 x := hasDerivAt_const x _
  convert hN.div hQ hQ0 using 1
  all_goals try { with_unfolding_all rfl }
  all_goals try {
    funext t
    simp only [transverseMassQuotient, transverseMassQuotientX, zero_div, zero_mul,
      sub_zero, Pi.div_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring
  }
  all_goals simp only [transverseMassQuotient, transverseMassQuotientX, zero_div, zero_mul,
      sub_zero, Pi.div_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  all_goals field_simp [hQ0] <;> ring

lemma hasDerivAt_transverseMassQuotientX {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => transverseMassQuotientX μ t y)
      (transverseMassQuotientX2 μ x y) x := by
  have hQ := hasDerivAt_massiveDenominator μ x y
  have hQ0 := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  have hT := (((hasDerivAt_const x (transverseMassNumerator μ y)).mul
    (hasDerivAt_lambdaD1 x)).div (hQ.pow 2) (pow_ne_zero 2 hQ0)).neg
  convert hT using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [transverseMassQuotientX, Pi.neg_apply, Pi.div_apply, Pi.mul_apply,
      Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [transverseMassQuotientX2, Pi.neg_apply, Pi.div_apply, Pi.mul_apply,
      Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring
lemma hasDerivAt_transverseMassQuotientX2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => transverseMassQuotientX2 μ t y)
      (transverseMassQuotientX3 μ x y) x := by
  have hQ := hasDerivAt_massiveDenominator μ x y
  have hQ0 := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  have hL1 := hasDerivAt_lambdaD1 x
  have hL2 := hasDerivAt_lambdaD2 x
  have hT1 := ((hasDerivAt_const x (transverseMassNumerator μ y)).mul hL2).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)
  have hT2 := (((hasDerivAt_const x (transverseMassNumerator μ y)).mul (hL1.pow 2)).div
    (hQ.pow 3) (pow_ne_zero 3 hQ0)).const_mul (2 : ℝ)
  convert hT1.neg.add hT2 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [transverseMassQuotientX2, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
      Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [transverseMassQuotientX3, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
      Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring
lemma hasDerivAt_transverseMassQuotient_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => transverseMassQuotient μ x t)
      (transverseMassQuotientY μ x y) y := by
  have hQ := hasDerivAt_massiveDenominator_y μ x y
  have hQ0 := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  convert (hasDerivAt_transverseMassNumerator_y μ y).div hQ hQ0 using 1
  all_goals try { with_unfolding_all rfl }
  all_goals try {
    funext t
    simp only [transverseMassQuotient, transverseMassQuotientY, Pi.div_apply,
      Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring
  }
  all_goals simp only [transverseMassQuotient, transverseMassQuotientY, Pi.div_apply,
      Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  all_goals field_simp [hQ0] <;> ring

lemma hasDerivAt_transverseMassQuotientY {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => transverseMassQuotientY μ x t)
      (transverseMassQuotientY2 μ x y) y := by
  have hQ := hasDerivAt_massiveDenominator_y μ x y
  have hQ0 := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  have hN := hasDerivAt_transverseMassNumerator_y μ y
  have hL1 := hasDerivAt_lambdaD1 y
  have hT1 := hL1.div hQ hQ0
  have hT2 := (hN.mul hL1).div (hQ.pow 2) (pow_ne_zero 2 hQ0)
  convert hT1.sub hT2 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [transverseMassQuotientY2, Pi.sub_apply, Pi.add_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring
lemma hasDerivAt_transverseMassQuotientY2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => transverseMassQuotientY2 μ x t)
      (transverseMassQuotientY3 μ x y) y := by
  have hQ := hasDerivAt_massiveDenominator_y μ x y
  have hQ0 := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  have hN := hasDerivAt_transverseMassNumerator_y μ y
  have hL1 := hasDerivAt_lambdaD1 y
  have hL2 := hasDerivAt_lambdaD2 y
  have hT1 := hL2.div hQ hQ0
  have hT2 := ((hL1.pow 2).div (hQ.pow 2) (pow_ne_zero 2 hQ0)).const_mul (2 : ℝ)
  have hT3 := (hN.mul hL2).div (hQ.pow 2) (pow_ne_zero 2 hQ0)
  have hT4 := ((hN.mul (hL1.pow 2)).div (hQ.pow 3) (pow_ne_zero 3 hQ0)).const_mul (2 : ℝ)
  convert (hT1.sub hT2).sub hT3 |>.add hT4 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [transverseMassQuotientY2, Pi.add_apply, Pi.sub_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [transverseMassQuotientY3, Pi.add_apply, Pi.sub_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring

lemma hasDerivAt_transverseMassQuotientY_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => transverseMassQuotientY μ t y)
      (transverseMassQuotientXY μ x y) x := by
  have hQ := hasDerivAt_massiveDenominator μ x y
  have hQ0 := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  have hT1 := (hasDerivAt_const x (lambdaD1 y)).div hQ hQ0
  have hT2 := ((hasDerivAt_const x (transverseMassNumerator μ y)).mul_const (lambdaD1 y)).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)
  convert hT1.sub hT2 using 1
  all_goals try { with_unfolding_all rfl }
  all_goals try {
    funext t
    simp only [transverseMassQuotientY, transverseMassQuotientXY, Pi.sub_apply,
      Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring
  }
  all_goals simp only [transverseMassQuotientY, transverseMassQuotientXY, Pi.sub_apply,
      Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  all_goals field_simp [hQ0] <;> ring

lemma hasDerivAt_transverseMassQuotientXY_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => transverseMassQuotientXY μ t y)
      (transverseMassQuotientX2Y μ x y) x := by
  have hQ := hasDerivAt_massiveDenominator μ x y
  have hQ0 := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  have hL1 := hasDerivAt_lambdaD1 x
  have hT1 := (((hasDerivAt_const x (lambdaD1 y)).mul hL1).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)).neg
  have hT2 := ((((hasDerivAt_const x (transverseMassNumerator μ y)).mul hL1).mul_const
    (lambdaD1 y)).div (hQ.pow 3) (pow_ne_zero 3 hQ0)).const_mul (2 : ℝ)
  convert hT1.add hT2 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [transverseMassQuotientXY, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [transverseMassQuotientX2Y, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring

lemma hasDerivAt_transverseMassQuotientXY_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => transverseMassQuotientXY μ x t)
      (transverseMassQuotientXY2 μ x y) y := by
  have hQ := hasDerivAt_massiveDenominator_y μ x y
  have hQ0 := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  have hN := hasDerivAt_transverseMassNumerator_y μ y
  have hL1 := hasDerivAt_lambdaD1 y
  have hT1 := ((hL1.mul_const (lambdaD1 x)).div (hQ.pow 2) (pow_ne_zero 2 hQ0)).neg
  have hT2 := ((((hN.mul_const (lambdaD1 x)).mul hL1).div
    (hQ.pow 3) (pow_ne_zero 3 hQ0)).const_mul (2 : ℝ))
  convert hT1.add hT2 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [transverseMassQuotientXY, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [transverseMassQuotientXY2, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring


lemma iteratedDeriv_one_transverseMassQuotient_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 1 (fun x => transverseMassQuotient μ x y) =
      fun x => transverseMassQuotientX μ x y := by
  rw [iteratedDeriv_one]
  funext x
  exact (hasDerivAt_transverseMassQuotient_x hμ x y).deriv

lemma iteratedDeriv_two_transverseMassQuotient_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 2 (fun x => transverseMassQuotient μ x y) =
      fun x => transverseMassQuotientX2 μ x y := by
  rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_one_transverseMassQuotient_x hμ]
  funext x
  exact (hasDerivAt_transverseMassQuotientX hμ x y).deriv

lemma iteratedDeriv_three_transverseMassQuotient_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 3 (fun x => transverseMassQuotient μ x y) =
      fun x => transverseMassQuotientX3 μ x y := by
  rw [show 3 = 2 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_two_transverseMassQuotient_x hμ]
  funext x
  exact (hasDerivAt_transverseMassQuotientX2 hμ x y).deriv

lemma iteratedDeriv_one_transverseMassQuotient_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 1 (fun y => transverseMassQuotient μ x y) =
      fun y => transverseMassQuotientY μ x y := by
  rw [iteratedDeriv_one]
  funext y
  exact (hasDerivAt_transverseMassQuotient_y hμ x y).deriv

lemma iteratedDeriv_two_transverseMassQuotient_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 2 (fun y => transverseMassQuotient μ x y) =
      fun y => transverseMassQuotientY2 μ x y := by
  rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_one_transverseMassQuotient_y hμ]
  funext y
  exact (hasDerivAt_transverseMassQuotientY hμ x y).deriv

lemma iteratedDeriv_three_transverseMassQuotient_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 3 (fun y => transverseMassQuotient μ x y) =
      fun y => transverseMassQuotientY3 μ x y := by
  rw [show 3 = 2 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_two_transverseMassQuotient_y hμ]
  funext y
  exact (hasDerivAt_transverseMassQuotientY2 hμ x y).deriv

lemma mixedDeriv_one_one_transverseMassQuotient {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 1 (fun s => transverseMassQuotient μ t s) y) x =
      transverseMassQuotientXY μ x y := by
  have hy : (fun t => iteratedDeriv 1 (fun s => transverseMassQuotient μ t s) y) =
      (fun t => transverseMassQuotientY μ t y) := by
    funext t
    exact congrFun (iteratedDeriv_one_transverseMassQuotient_y hμ t) y
  rw [hy, iteratedDeriv_one]
  exact (hasDerivAt_transverseMassQuotientY_x hμ x y).deriv

lemma mixedDeriv_two_one_transverseMassQuotient {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 2
      (fun t => iteratedDeriv 1 (fun s => transverseMassQuotient μ t s) y) x =
      transverseMassQuotientX2Y μ x y := by
  have hy : (fun t => iteratedDeriv 1 (fun s => transverseMassQuotient μ t s) y) =
      (fun t => transverseMassQuotientY μ t y) := by
    funext t
    exact congrFun (iteratedDeriv_one_transverseMassQuotient_y hμ t) y
  have hfirst : iteratedDeriv 1 (fun t => transverseMassQuotientY μ t y) =
      (fun t => transverseMassQuotientXY μ t y) := by
    rw [iteratedDeriv_one]
    funext t
    exact (hasDerivAt_transverseMassQuotientY_x hμ t y).deriv
  rw [hy, show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, hfirst]
  exact (hasDerivAt_transverseMassQuotientXY_x hμ x y).deriv

lemma hasDerivAt_transverseMassQuotientY2_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => transverseMassQuotientY2 μ t y)
      (transverseMassQuotientXY2 μ x y) x := by
  have hQ := hasDerivAt_massiveDenominator μ x y
  have hQ0 := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  have hT1 := (hasDerivAt_const x (lambdaD2 y)).div hQ hQ0
  have hT2 := ((hasDerivAt_const x (lambdaD1 y ^ 2)).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)).const_mul (2 : ℝ)
  have hT3 := ((hasDerivAt_const x (transverseMassNumerator μ y)).mul_const
    (lambdaD2 y)).div (hQ.pow 2) (pow_ne_zero 2 hQ0)
  have hT4 := (((hasDerivAt_const x (transverseMassNumerator μ y)).mul_const
    (lambdaD1 y ^ 2)).div (hQ.pow 3) (pow_ne_zero 3 hQ0)).const_mul (2 : ℝ)
  convert (hT1.sub hT2).sub hT3 |>.add hT4 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [transverseMassQuotientY2, Pi.add_apply, Pi.sub_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [transverseMassQuotientXY2, Pi.add_apply, Pi.sub_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring

lemma mixedDeriv_one_two_transverseMassQuotient {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 2 (fun s => transverseMassQuotient μ t s) y) x =
      transverseMassQuotientXY2 μ x y := by
  have hy : (fun t => iteratedDeriv 2 (fun s => transverseMassQuotient μ t s) y) =
      (fun t => transverseMassQuotientY2 μ t y) := by
    funext t
    exact congrFun (iteratedDeriv_two_transverseMassQuotient_y hμ t) y
  rw [hy, iteratedDeriv_one]
  exact (hasDerivAt_transverseMassQuotientY2_x hμ x y).deriv

/-- The bounded trigonometric factor in the normalized `b₁ A₂` symbol. -/
noncomputable def firstFamilyB1A2Poly (x y : ℝ) : ℂ :=
  unitExp x * (unitExp y + 1)

/-- The literal `b₁ A₂` member of `eq:massive.multiplier.symbols`. -/
noncomputable def firstFamilyB1A2 (μ x y : ℝ) : ℂ :=
  (unitExp x - 1) * Transverse.A2 x y / (massiveDenominator μ x y : ℂ)

/-- The normalized product which will be differentiated below. -/
noncomputable def firstFamilyB1A2Factor (μ x y : ℝ) : ℂ :=
  firstFamilyB1A2Poly x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ)

theorem firstFamilyB1A2_eq_paper (μ x y : ℝ) :
    firstFamilyB1A2 μ x y =
      (unitExp x - 1) * Transverse.A2 x y /
        ((μ + complexGradientSymbol x y : ℝ) : ℂ) := by
  rw [firstFamilyB1A2, massiveDenominator, massiveLambda_eq_complexGradientSymbol]

lemma unitExp_mul_two_sub_two_cos (x : ℝ) :
    unitExp x * ((2 - 2 * Real.cos x : ℝ) : ℂ) = -(unitExp x - 1) ^ 2 := by
  rw [unitExp_eq_cos_add_sin]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, pow_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq x]

lemma one_sub_transverseMassQuotient {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ((1 - transverseMassQuotient μ x y : ℝ) : ℂ) =
      ((2 - 2 * Real.cos x : ℝ) : ℂ) / (massiveDenominator μ x y : ℂ) := by
  have hQ0R := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  have hQ0 : (massiveDenominator μ x y : ℂ) ≠ 0 := by exact_mod_cast hQ0R
  apply (eq_div_iff hQ0).2
  rw [← denominator_sub_transverseMassNumerator μ x y]
  unfold transverseMassQuotient
  push_cast
  field_simp [hQ0R]

/-- The exact factorization of the literal symbol, valid at every mass `μ > 0`. -/
theorem firstFamilyB1A2_eq_factor {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    firstFamilyB1A2 μ x y = firstFamilyB1A2Factor μ x y := by
  rw [firstFamilyB1A2Factor, one_sub_transverseMassQuotient hμ,
    firstFamilyB1A2, firstFamilyB1A2Poly, Transverse.A2]
  calc
    (unitExp x - 1) * (-(unitExp x - 1) * (unitExp y + 1)) /
        (massiveDenominator μ x y : ℂ) =
        -(unitExp x - 1) ^ 2 * (unitExp y + 1) / (massiveDenominator μ x y : ℂ) := by
      ring
    _ = (unitExp x * ((2 - 2 * Real.cos x : ℝ) : ℂ)) * (unitExp y + 1) /
        (massiveDenominator μ x y : ℂ) := by
      rw [unitExp_mul_two_sub_two_cos]
    _ = unitExp x * (unitExp y + 1) *
        (((2 - 2 * Real.cos x : ℝ) : ℂ) / (massiveDenominator μ x y : ℂ)) := by
      ring


/-- Polynomial partials used in the product formulas. -/
noncomputable def firstFamilyB1A2PolyX (x y : ℝ) : ℂ :=
  unitExp x * Complex.I * (unitExp y + 1)
noncomputable def firstFamilyB1A2PolyX2 (x y : ℝ) : ℂ :=
  -unitExp x * (unitExp y + 1)
noncomputable def firstFamilyB1A2PolyX3 (x y : ℝ) : ℂ :=
  -unitExp x * Complex.I * (unitExp y + 1)
noncomputable def firstFamilyB1A2PolyY (x y : ℝ) : ℂ :=
  unitExp x * unitExp y * Complex.I
noncomputable def firstFamilyB1A2PolyY2 (x y : ℝ) : ℂ :=
  -unitExp x * unitExp y
noncomputable def firstFamilyB1A2PolyY3 (x y : ℝ) : ℂ :=
  -unitExp x * unitExp y * Complex.I
noncomputable def firstFamilyB1A2PolyXY (x y : ℝ) : ℂ :=
  -unitExp x * unitExp y
noncomputable def firstFamilyB1A2PolyX2Y (x y : ℝ) : ℂ :=
  -unitExp x * unitExp y * Complex.I
noncomputable def firstFamilyB1A2PolyXY2 (x y : ℝ) : ℂ :=
  -unitExp x * unitExp y * Complex.I

lemma hasDerivAt_firstFamilyB1A2Poly_x (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2Poly t y) (firstFamilyB1A2PolyX x y) x := by
  simpa only [firstFamilyB1A2Poly, firstFamilyB1A2PolyX] using
    (hasDerivAt_unitExp x).mul_const (unitExp y + 1)

lemma hasDerivAt_firstFamilyB1A2PolyX_x (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2PolyX t y) (firstFamilyB1A2PolyX2 x y) x := by
  have h := ((hasDerivAt_unitExp x).mul_const Complex.I).mul_const (unitExp y + 1)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstFamilyB1A2PolyX, firstFamilyB1A2PolyX2]
  ring_nf
  simp [Complex.I_sq] <;> ring

lemma hasDerivAt_firstFamilyB1A2PolyX2_x (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2PolyX2 t y) (firstFamilyB1A2PolyX3 x y) x := by
  have h := ((hasDerivAt_unitExp x).neg).mul_const (unitExp y + 1)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstFamilyB1A2PolyX2, firstFamilyB1A2PolyX3]
  ring

lemma hasDerivAt_firstFamilyB1A2Poly_y (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2Poly x t) (firstFamilyB1A2PolyY x y) y := by
  have h := ((hasDerivAt_unitExp y).add_const 1).const_mul (unitExp x)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstFamilyB1A2Poly, firstFamilyB1A2PolyY]
  ring

lemma hasDerivAt_firstFamilyB1A2PolyY_y (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2PolyY x t) (firstFamilyB1A2PolyY2 x y) y := by
  have h := ((hasDerivAt_unitExp y).const_mul (unitExp x)).mul_const Complex.I
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstFamilyB1A2PolyY, firstFamilyB1A2PolyY2]
  ring_nf
  simp [Complex.I_sq] <;> ring

lemma hasDerivAt_firstFamilyB1A2PolyY2_y (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2PolyY2 x t) (firstFamilyB1A2PolyY3 x y) y := by
  have h := ((hasDerivAt_unitExp y).const_mul (-unitExp x))
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstFamilyB1A2PolyY2, firstFamilyB1A2PolyY3]
  ring

lemma hasDerivAt_firstFamilyB1A2PolyY_x (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2PolyY t y) (firstFamilyB1A2PolyXY x y) x := by
  have h := ((hasDerivAt_unitExp x).mul_const (unitExp y)).mul_const Complex.I
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstFamilyB1A2PolyY, firstFamilyB1A2PolyXY]
  ring_nf
  simp [Complex.I_sq] <;> ring

lemma hasDerivAt_firstFamilyB1A2PolyXY_x (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2PolyXY t y) (firstFamilyB1A2PolyX2Y x y) x := by
  have h := (hasDerivAt_unitExp x).neg.mul_const (unitExp y)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstFamilyB1A2PolyXY, firstFamilyB1A2PolyX2Y]
  ring

lemma hasDerivAt_firstFamilyB1A2PolyY2_x (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2PolyY2 t y) (firstFamilyB1A2PolyXY2 x y) x := by
  have h := (hasDerivAt_unitExp x).neg.mul_const (unitExp y)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstFamilyB1A2PolyY2, firstFamilyB1A2PolyXY2]
  ring

private lemma hasDerivAt_neg_complex_b1A2 {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun t => -f t) (-f') x := by
  have hn := h.neg
  change HasDerivAt (-f) (-f') x at hn
  exact hn

lemma hasDerivAt_one_sub_transverseMassQuotient_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => ((1 - transverseMassQuotient μ t y : ℝ) : ℂ))
      (-(transverseMassQuotientX μ x y : ℝ) : ℂ) x := by
  simpa only [Pi.sub_apply, Pi.one_apply, zero_sub, Complex.ofReal_neg] using
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_transverseMassQuotient_x hμ x y)).ofReal_comp

lemma hasDerivAt_one_sub_transverseMassQuotient_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => ((1 - transverseMassQuotient μ x t : ℝ) : ℂ))
      (-(transverseMassQuotientY μ x y : ℝ) : ℂ) y := by
  simpa only [Pi.sub_apply, Pi.one_apply, zero_sub, Complex.ofReal_neg] using
    ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_transverseMassQuotient_y hμ x y)).ofReal_comp

lemma hasDerivAt_neg_transverseMassQuotientX {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => (-(transverseMassQuotientX μ t y : ℝ) : ℂ))
      (-(transverseMassQuotientX2 μ x y : ℝ) : ℂ) x := by
  simpa only [Pi.neg_apply, Complex.ofReal_neg] using hasDerivAt_neg_complex_b1A2 (hasDerivAt_transverseMassQuotientX hμ x y).ofReal_comp

lemma hasDerivAt_neg_transverseMassQuotientX2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => (-(transverseMassQuotientX2 μ t y : ℝ) : ℂ))
      (-(transverseMassQuotientX3 μ x y : ℝ) : ℂ) x := by
  simpa only [Pi.neg_apply, Complex.ofReal_neg] using hasDerivAt_neg_complex_b1A2 (hasDerivAt_transverseMassQuotientX2 hμ x y).ofReal_comp

lemma hasDerivAt_neg_transverseMassQuotientY {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => (-(transverseMassQuotientY μ x t : ℝ) : ℂ))
      (-(transverseMassQuotientY2 μ x y : ℝ) : ℂ) y := by
  simpa only [Pi.neg_apply, Complex.ofReal_neg] using hasDerivAt_neg_complex_b1A2 (hasDerivAt_transverseMassQuotientY hμ x y).ofReal_comp

lemma hasDerivAt_neg_transverseMassQuotientY2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => (-(transverseMassQuotientY2 μ x t : ℝ) : ℂ))
      (-(transverseMassQuotientY3 μ x y : ℝ) : ℂ) y := by
  simpa only [Pi.neg_apply, Complex.ofReal_neg] using hasDerivAt_neg_complex_b1A2 (hasDerivAt_transverseMassQuotientY2 hμ x y).ofReal_comp

lemma hasDerivAt_neg_transverseMassQuotientX_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => (-(transverseMassQuotientX μ x t : ℝ) : ℂ))
      (-(transverseMassQuotientXY μ x y : ℝ) : ℂ) y := by
  have hQ := hasDerivAt_massiveDenominator_y μ x y
  have hQ0 := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  have h := (((hasDerivAt_transverseMassNumerator_y μ y).mul_const (lambdaD1 x)).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)).neg
  have h' : HasDerivAt (fun t => transverseMassQuotientX μ x t)
      (transverseMassQuotientXY μ x y) y := by
    convert h using 1
    all_goals try { with_unfolding_all rfl }
    case e'_8 =>
      funext t
      simp only [transverseMassQuotientX, Pi.neg_apply, Pi.div_apply, Pi.mul_apply,
        Pi.pow_apply]
      ring
    case e'_9 =>
      simp only [transverseMassQuotientXY, Pi.neg_apply, Pi.div_apply, Pi.mul_apply,
        Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
      field_simp [hQ0] <;> ring
  simpa only [Pi.neg_apply, Complex.ofReal_neg] using hasDerivAt_neg_complex_b1A2 h'.ofReal_comp

/-- Exact coordinate partials of the normalized product. -/
noncomputable def firstFamilyB1A2FactorD1X (μ x y : ℝ) : ℂ :=
  firstFamilyB1A2PolyX x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ) +
    firstFamilyB1A2Poly x y * (-(transverseMassQuotientX μ x y : ℝ) : ℂ)

noncomputable def firstFamilyB1A2FactorD2X (μ x y : ℝ) : ℂ :=
  firstFamilyB1A2PolyX2 x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ) +
    2 * firstFamilyB1A2PolyX x y * (-(transverseMassQuotientX μ x y : ℝ) : ℂ) +
    firstFamilyB1A2Poly x y * (-(transverseMassQuotientX2 μ x y : ℝ) : ℂ)

noncomputable def firstFamilyB1A2FactorD3X (μ x y : ℝ) : ℂ :=
  firstFamilyB1A2PolyX3 x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ) +
    3 * firstFamilyB1A2PolyX2 x y * (-(transverseMassQuotientX μ x y : ℝ) : ℂ) +
    3 * firstFamilyB1A2PolyX x y * (-(transverseMassQuotientX2 μ x y : ℝ) : ℂ) +
    firstFamilyB1A2Poly x y * (-(transverseMassQuotientX3 μ x y : ℝ) : ℂ)

noncomputable def firstFamilyB1A2FactorD1Y (μ x y : ℝ) : ℂ :=
  firstFamilyB1A2PolyY x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ) +
    firstFamilyB1A2Poly x y * (-(transverseMassQuotientY μ x y : ℝ) : ℂ)

noncomputable def firstFamilyB1A2FactorD2Y (μ x y : ℝ) : ℂ :=
  firstFamilyB1A2PolyY2 x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ) +
    2 * firstFamilyB1A2PolyY x y * (-(transverseMassQuotientY μ x y : ℝ) : ℂ) +
    firstFamilyB1A2Poly x y * (-(transverseMassQuotientY2 μ x y : ℝ) : ℂ)

noncomputable def firstFamilyB1A2FactorD3Y (μ x y : ℝ) : ℂ :=
  firstFamilyB1A2PolyY3 x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ) +
    3 * firstFamilyB1A2PolyY2 x y * (-(transverseMassQuotientY μ x y : ℝ) : ℂ) +
    3 * firstFamilyB1A2PolyY x y * (-(transverseMassQuotientY2 μ x y : ℝ) : ℂ) +
    firstFamilyB1A2Poly x y * (-(transverseMassQuotientY3 μ x y : ℝ) : ℂ)

noncomputable def firstFamilyB1A2FactorXY (μ x y : ℝ) : ℂ :=
  firstFamilyB1A2PolyXY x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ) +
    firstFamilyB1A2PolyY x y * (-(transverseMassQuotientX μ x y : ℝ) : ℂ) +
    firstFamilyB1A2PolyX x y * (-(transverseMassQuotientY μ x y : ℝ) : ℂ) +
    firstFamilyB1A2Poly x y * (-(transverseMassQuotientXY μ x y : ℝ) : ℂ)

noncomputable def firstFamilyB1A2FactorX2Y (μ x y : ℝ) : ℂ :=
  firstFamilyB1A2PolyX2Y x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ) +
    2 * firstFamilyB1A2PolyXY x y * (-(transverseMassQuotientX μ x y : ℝ) : ℂ) +
    firstFamilyB1A2PolyY x y * (-(transverseMassQuotientX2 μ x y : ℝ) : ℂ) +
    firstFamilyB1A2PolyX2 x y * (-(transverseMassQuotientY μ x y : ℝ) : ℂ) +
    2 * firstFamilyB1A2PolyX x y * (-(transverseMassQuotientXY μ x y : ℝ) : ℂ) +
    firstFamilyB1A2Poly x y * (-(transverseMassQuotientX2Y μ x y : ℝ) : ℂ)

noncomputable def firstFamilyB1A2FactorXY2 (μ x y : ℝ) : ℂ :=
  firstFamilyB1A2PolyXY2 x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ) +
    firstFamilyB1A2PolyY2 x y * (-(transverseMassQuotientX μ x y : ℝ) : ℂ) +
    2 * firstFamilyB1A2PolyXY x y * (-(transverseMassQuotientY μ x y : ℝ) : ℂ) +
    firstFamilyB1A2PolyX x y * (-(transverseMassQuotientY2 μ x y : ℝ) : ℂ) +
    2 * firstFamilyB1A2PolyY x y * (-(transverseMassQuotientXY μ x y : ℝ) : ℂ) +
    firstFamilyB1A2Poly x y * (-(transverseMassQuotientXY2 μ x y : ℝ) : ℂ)


lemma hasDerivAt_neg_transverseMassQuotientY_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => (-(transverseMassQuotientY μ t y : ℝ) : ℂ))
      (-(transverseMassQuotientXY μ x y : ℝ) : ℂ) x := by
  simpa only [Pi.neg_apply, Complex.ofReal_neg] using
    hasDerivAt_neg_complex_b1A2 (hasDerivAt_transverseMassQuotientY_x hμ x y).ofReal_comp

lemma hasDerivAt_neg_transverseMassQuotientXY_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => (-(transverseMassQuotientXY μ t y : ℝ) : ℂ))
      (-(transverseMassQuotientX2Y μ x y : ℝ) : ℂ) x := by
  simpa only [Pi.neg_apply, Complex.ofReal_neg] using
    hasDerivAt_neg_complex_b1A2 (hasDerivAt_transverseMassQuotientXY_x hμ x y).ofReal_comp

lemma hasDerivAt_neg_transverseMassQuotientY2_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => (-(transverseMassQuotientY2 μ t y : ℝ) : ℂ))
      (-(transverseMassQuotientXY2 μ x y : ℝ) : ℂ) x := by
  simpa only [Pi.neg_apply, Complex.ofReal_neg] using
    hasDerivAt_neg_complex_b1A2 (hasDerivAt_transverseMassQuotientY2_x hμ x y).ofReal_comp

lemma hasDerivAt_firstFamilyB1A2Factor_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2Factor μ t y) (firstFamilyB1A2FactorD1X μ x y) x := by
  convert (hasDerivAt_firstFamilyB1A2Poly_x x y).mul
    (hasDerivAt_one_sub_transverseMassQuotient_x hμ x y) using 1
  all_goals try { with_unfolding_all rfl }

lemma hasDerivAt_firstFamilyB1A2FactorD1X {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2FactorD1X μ t y) (firstFamilyB1A2FactorD2X μ x y) x := by
  have h1 := (hasDerivAt_firstFamilyB1A2PolyX_x x y).mul
    (hasDerivAt_one_sub_transverseMassQuotient_x hμ x y)
  have h2 := (hasDerivAt_firstFamilyB1A2Poly_x x y).mul
    (hasDerivAt_neg_transverseMassQuotientX hμ x y)
  convert h1.add h2 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [firstFamilyB1A2FactorD2X, Pi.add_apply, Pi.mul_apply]
    ring

lemma hasDerivAt_firstFamilyB1A2FactorD2X {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2FactorD2X μ t y) (firstFamilyB1A2FactorD3X μ x y) x := by
  have h1 := (hasDerivAt_firstFamilyB1A2PolyX2_x x y).mul
    (hasDerivAt_one_sub_transverseMassQuotient_x hμ x y)
  have h2 := ((hasDerivAt_firstFamilyB1A2PolyX_x x y).mul
    (hasDerivAt_neg_transverseMassQuotientX hμ x y)).const_mul (2 : ℂ)
  have h3 := (hasDerivAt_firstFamilyB1A2Poly_x x y).mul
    (hasDerivAt_neg_transverseMassQuotientX2 hμ x y)
  convert h1.add h2 |>.add h3 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [firstFamilyB1A2FactorD2X, Pi.add_apply, Pi.mul_apply]
    ring
  case e'_9 =>
    simp only [firstFamilyB1A2FactorD3X, Pi.add_apply, Pi.mul_apply]
    ring

lemma hasDerivAt_firstFamilyB1A2Factor_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2Factor μ x t) (firstFamilyB1A2FactorD1Y μ x y) y := by
  convert (hasDerivAt_firstFamilyB1A2Poly_y x y).mul
    (hasDerivAt_one_sub_transverseMassQuotient_y hμ x y) using 1
  all_goals try { with_unfolding_all rfl }

lemma hasDerivAt_firstFamilyB1A2FactorD1Y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2FactorD1Y μ x t) (firstFamilyB1A2FactorD2Y μ x y) y := by
  have h1 := (hasDerivAt_firstFamilyB1A2PolyY_y x y).mul
    (hasDerivAt_one_sub_transverseMassQuotient_y hμ x y)
  have h2 := (hasDerivAt_firstFamilyB1A2Poly_y x y).mul
    (hasDerivAt_neg_transverseMassQuotientY hμ x y)
  convert h1.add h2 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [firstFamilyB1A2FactorD2Y, Pi.add_apply, Pi.mul_apply]
    ring

lemma hasDerivAt_firstFamilyB1A2FactorD2Y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2FactorD2Y μ x t) (firstFamilyB1A2FactorD3Y μ x y) y := by
  have h1 := (hasDerivAt_firstFamilyB1A2PolyY2_y x y).mul
    (hasDerivAt_one_sub_transverseMassQuotient_y hμ x y)
  have h2 := ((hasDerivAt_firstFamilyB1A2PolyY_y x y).mul
    (hasDerivAt_neg_transverseMassQuotientY hμ x y)).const_mul (2 : ℂ)
  have h3 := (hasDerivAt_firstFamilyB1A2Poly_y x y).mul
    (hasDerivAt_neg_transverseMassQuotientY2 hμ x y)
  convert h1.add h2 |>.add h3 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [firstFamilyB1A2FactorD2Y, Pi.add_apply, Pi.mul_apply]
    ring
  case e'_9 =>
    simp only [firstFamilyB1A2FactorD3Y, Pi.add_apply, Pi.mul_apply]
    ring

lemma hasDerivAt_firstFamilyB1A2FactorD1Y_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2FactorD1Y μ t y) (firstFamilyB1A2FactorXY μ x y) x := by
  have h1 := (hasDerivAt_firstFamilyB1A2PolyY_x x y).mul
    (hasDerivAt_one_sub_transverseMassQuotient_x hμ x y)
  have h2 := (hasDerivAt_firstFamilyB1A2Poly_x x y).mul
    (hasDerivAt_neg_transverseMassQuotientY_x hμ x y)
  convert h1.add h2 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [firstFamilyB1A2FactorXY, Pi.add_apply, Pi.mul_apply]
    ring

lemma hasDerivAt_firstFamilyB1A2FactorXY_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2FactorXY μ t y) (firstFamilyB1A2FactorX2Y μ x y) x := by
  have h1 := (hasDerivAt_firstFamilyB1A2PolyXY_x x y).mul
    (hasDerivAt_one_sub_transverseMassQuotient_x hμ x y)
  have h2 := (hasDerivAt_firstFamilyB1A2PolyY_x x y).mul
    (hasDerivAt_neg_transverseMassQuotientX hμ x y)
  have h3 := (hasDerivAt_firstFamilyB1A2PolyX_x x y).mul
    (hasDerivAt_neg_transverseMassQuotientY_x hμ x y)
  have h4 := (hasDerivAt_firstFamilyB1A2Poly_x x y).mul
    (hasDerivAt_neg_transverseMassQuotientXY_x hμ x y)
  convert h1.add h2 |>.add h3 |>.add h4 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [firstFamilyB1A2FactorX2Y, Pi.add_apply, Pi.mul_apply]
    ring

lemma hasDerivAt_firstFamilyB1A2FactorD2Y_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2FactorD2Y μ t y) (firstFamilyB1A2FactorXY2 μ x y) x := by
  have h1 := (hasDerivAt_firstFamilyB1A2PolyY2_x x y).mul
    (hasDerivAt_one_sub_transverseMassQuotient_x hμ x y)
  have h2 := ((hasDerivAt_firstFamilyB1A2PolyY_x x y).mul
    (hasDerivAt_neg_transverseMassQuotientY_x hμ x y)).const_mul (2 : ℂ)
  have h3 := (hasDerivAt_firstFamilyB1A2Poly_x x y).mul
    (hasDerivAt_neg_transverseMassQuotientY2_x hμ x y)
  convert h1.add h2 |>.add h3 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [firstFamilyB1A2FactorD2Y, Pi.add_apply, Pi.mul_apply]
    ring
  case e'_9 =>
    simp only [firstFamilyB1A2FactorXY2, Pi.add_apply, Pi.mul_apply]
    ring


/-- The literal-symbol partials, as aliases of the normalized formulas. -/
noncomputable def firstFamilyB1A2D1X := firstFamilyB1A2FactorD1X
noncomputable def firstFamilyB1A2D2X := firstFamilyB1A2FactorD2X
noncomputable def firstFamilyB1A2D3X := firstFamilyB1A2FactorD3X
noncomputable def firstFamilyB1A2D1Y := firstFamilyB1A2FactorD1Y
noncomputable def firstFamilyB1A2D2Y := firstFamilyB1A2FactorD2Y
noncomputable def firstFamilyB1A2D3Y := firstFamilyB1A2FactorD3Y
noncomputable def firstFamilyB1A2XY := firstFamilyB1A2FactorXY
noncomputable def firstFamilyB1A2X2Y := firstFamilyB1A2FactorX2Y
noncomputable def firstFamilyB1A2XY2 := firstFamilyB1A2FactorXY2

lemma hasDerivAt_firstFamilyB1A2_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2 μ t y) (firstFamilyB1A2D1X μ x y) x := by
  simpa only [firstFamilyB1A2_eq_factor hμ, firstFamilyB1A2D1X] using
    hasDerivAt_firstFamilyB1A2Factor_x hμ x y

lemma hasDerivAt_firstFamilyB1A2D1X {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2D1X μ t y) (firstFamilyB1A2D2X μ x y) x := by
  simpa only [firstFamilyB1A2D1X, firstFamilyB1A2D2X] using
    hasDerivAt_firstFamilyB1A2FactorD1X hμ x y

lemma hasDerivAt_firstFamilyB1A2D2X {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2D2X μ t y) (firstFamilyB1A2D3X μ x y) x := by
  simpa only [firstFamilyB1A2D2X, firstFamilyB1A2D3X] using
    hasDerivAt_firstFamilyB1A2FactorD2X hμ x y

lemma hasDerivAt_firstFamilyB1A2_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2 μ x t) (firstFamilyB1A2D1Y μ x y) y := by
  simpa only [firstFamilyB1A2_eq_factor hμ, firstFamilyB1A2D1Y] using
    hasDerivAt_firstFamilyB1A2Factor_y hμ x y

lemma hasDerivAt_firstFamilyB1A2D1Y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2D1Y μ x t) (firstFamilyB1A2D2Y μ x y) y := by
  simpa only [firstFamilyB1A2D1Y, firstFamilyB1A2D2Y] using
    hasDerivAt_firstFamilyB1A2FactorD1Y hμ x y

lemma hasDerivAt_firstFamilyB1A2D2Y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2D2Y μ x t) (firstFamilyB1A2D3Y μ x y) y := by
  simpa only [firstFamilyB1A2D2Y, firstFamilyB1A2D3Y] using
    hasDerivAt_firstFamilyB1A2FactorD2Y hμ x y

lemma hasDerivAt_firstFamilyB1A2D1Y_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2D1Y μ t y) (firstFamilyB1A2XY μ x y) x := by
  simpa only [firstFamilyB1A2D1Y, firstFamilyB1A2XY] using
    hasDerivAt_firstFamilyB1A2FactorD1Y_x hμ x y

lemma hasDerivAt_firstFamilyB1A2XY_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2XY μ t y) (firstFamilyB1A2X2Y μ x y) x := by
  simpa only [firstFamilyB1A2XY, firstFamilyB1A2X2Y] using
    hasDerivAt_firstFamilyB1A2FactorXY_x hμ x y

lemma hasDerivAt_firstFamilyB1A2D2Y_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2D2Y μ t y) (firstFamilyB1A2XY2 μ x y) x := by
  simpa only [firstFamilyB1A2D2Y, firstFamilyB1A2XY2] using
    hasDerivAt_firstFamilyB1A2FactorD2Y_x hμ x y

lemma iteratedDeriv_zero_firstFamilyB1A2_x (μ y : ℝ) :
    iteratedDeriv 0 (fun x => firstFamilyB1A2 μ x y) = fun x => firstFamilyB1A2 μ x y :=
  iteratedDeriv_zero

lemma iteratedDeriv_one_firstFamilyB1A2_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 1 (fun x => firstFamilyB1A2 μ x y) = fun x => firstFamilyB1A2D1X μ x y := by
  rw [iteratedDeriv_one]
  funext x
  exact (hasDerivAt_firstFamilyB1A2_x hμ x y).deriv

lemma iteratedDeriv_two_firstFamilyB1A2_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 2 (fun x => firstFamilyB1A2 μ x y) = fun x => firstFamilyB1A2D2X μ x y := by
  rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one_firstFamilyB1A2_x hμ]
  funext x
  exact (hasDerivAt_firstFamilyB1A2D1X hμ x y).deriv

lemma iteratedDeriv_three_firstFamilyB1A2_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 3 (fun x => firstFamilyB1A2 μ x y) = fun x => firstFamilyB1A2D3X μ x y := by
  rw [show 3 = 2 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_two_firstFamilyB1A2_x hμ]
  funext x
  exact (hasDerivAt_firstFamilyB1A2D2X hμ x y).deriv

lemma iteratedDeriv_zero_firstFamilyB1A2_y (μ x : ℝ) :
    iteratedDeriv 0 (fun y => firstFamilyB1A2 μ x y) = fun y => firstFamilyB1A2 μ x y :=
  iteratedDeriv_zero

lemma iteratedDeriv_one_firstFamilyB1A2_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 1 (fun y => firstFamilyB1A2 μ x y) = fun y => firstFamilyB1A2D1Y μ x y := by
  rw [iteratedDeriv_one]
  funext y
  exact (hasDerivAt_firstFamilyB1A2_y hμ x y).deriv

lemma iteratedDeriv_two_firstFamilyB1A2_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 2 (fun y => firstFamilyB1A2 μ x y) = fun y => firstFamilyB1A2D2Y μ x y := by
  rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one_firstFamilyB1A2_y hμ]
  funext y
  exact (hasDerivAt_firstFamilyB1A2D1Y hμ x y).deriv

lemma iteratedDeriv_three_firstFamilyB1A2_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 3 (fun y => firstFamilyB1A2 μ x y) = fun y => firstFamilyB1A2D3Y μ x y := by
  rw [show 3 = 2 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_two_firstFamilyB1A2_y hμ]
  funext y
  exact (hasDerivAt_firstFamilyB1A2D2Y hμ x y).deriv

lemma mixedDeriv_one_one_firstFamilyB1A2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1 (fun t => iteratedDeriv 1 (fun s => firstFamilyB1A2 μ t s) y) x =
      firstFamilyB1A2XY μ x y := by
  have hy : (fun t => iteratedDeriv 1 (fun s => firstFamilyB1A2 μ t s) y) =
      (fun t => firstFamilyB1A2D1Y μ t y) := by
    funext t
    exact congrFun (iteratedDeriv_one_firstFamilyB1A2_y hμ t) y
  rw [hy, iteratedDeriv_one]
  exact (hasDerivAt_firstFamilyB1A2D1Y_x hμ x y).deriv

lemma mixedDeriv_two_one_firstFamilyB1A2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 2 (fun t => iteratedDeriv 1 (fun s => firstFamilyB1A2 μ t s) y) x =
      firstFamilyB1A2X2Y μ x y := by
  have hy : (fun t => iteratedDeriv 1 (fun s => firstFamilyB1A2 μ t s) y) =
      (fun t => firstFamilyB1A2D1Y μ t y) := by
    funext t
    exact congrFun (iteratedDeriv_one_firstFamilyB1A2_y hμ t) y
  have hfirst : iteratedDeriv 1 (fun t => firstFamilyB1A2D1Y μ t y) =
      (fun t => firstFamilyB1A2XY μ t y) := by
    rw [iteratedDeriv_one]
    funext t
    exact (hasDerivAt_firstFamilyB1A2D1Y_x hμ t y).deriv
  rw [hy, show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, hfirst]
  exact (hasDerivAt_firstFamilyB1A2XY_x hμ x y).deriv

lemma mixedDeriv_one_two_firstFamilyB1A2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1 (fun t => iteratedDeriv 2 (fun s => firstFamilyB1A2 μ t s) y) x =
      firstFamilyB1A2XY2 μ x y := by
  have hy : (fun t => iteratedDeriv 2 (fun s => firstFamilyB1A2 μ t s) y) =
      (fun t => firstFamilyB1A2D2Y μ t y) := by
    funext t
    exact congrFun (iteratedDeriv_two_firstFamilyB1A2_y hμ t) y
  rw [hy, iteratedDeriv_one]
  exact (hasDerivAt_firstFamilyB1A2D2Y_x hμ x y).deriv

end
end MassiveMultiplier
end SquareIce
