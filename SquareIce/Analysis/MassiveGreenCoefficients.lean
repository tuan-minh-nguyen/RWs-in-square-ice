import SquareIce.Analysis.HeatFirstDifference
import SquareIce.Analysis.HeatSecondDifference
import SquareIce.InfiniteVolume.PhaseAugmented

/-!
# Massive Green coefficients of the classical walk

This module integrates the actual two-dimensional classical-walk heat kernel
against `exp (-μs)` on `(0,∞)`. It proves the first- and second-difference
`ℓ¹` bounds used in the coefficient-representation paragraph after `eq:mul3`
in Nguyen's `main.tex`. It does not invoke, or claim to prove, a Mikhlin
multiplier theorem.

The finite-partial-sum argument proves summability and the quantitative bound
at the same time; in particular, no non-summable `tsum` is assigned a norm.
-/

open scoped BigOperators Topology Real ENNReal
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveHeat

noncomputable section

/-- Measurability in the time variable of the canonical Bessel walk kernel. -/
lemma measurable_classicalWalkKernel_time (k : ℤ) :
    Measurable (fun s : ℝ => classicalWalkKernel s k) := by
  unfold classicalWalkKernel modifiedBesselI
  apply Measurable.mul
  · fun_prop
  · apply Measurable.tsum
    intro j
    unfold besselSeriesTerm
    fun_prop

/-- Measurability in time of the two-dimensional product walk kernel. -/
lemma measurable_productKernel_classicalWalkKernel_time (z : ℤ × ℤ) :
    Measurable (fun s : ℝ => productKernel (classicalWalkKernel s) z) := by
  exact (measurable_classicalWalkKernel_time z.1).mul
    (measurable_classicalWalkKernel_time z.2)

lemma productKernel_classicalWalkKernel_nonneg {s : ℝ} (hs : 0 ≤ s)
    (z : ℤ × ℤ) : 0 ≤ productKernel (classicalWalkKernel s) z :=
  mul_nonneg (classicalWalkKernel_nonneg hs z.1)
    (classicalWalkKernel_nonneg hs z.2)

/-- Every product-kernel mass is at most its total mass, namely one. -/
lemma productKernel_classicalWalkKernel_le_one {s : ℝ} (hs : 0 ≤ s)
    (z : ℤ × ℤ) : productKernel (classicalWalkKernel s) z ≤ 1 := by
  calc
    productKernel (classicalWalkKernel s) z
        ≤ ∑' w, productKernel (classicalWalkKernel s) w :=
      (summable_productKernel_classicalWalkKernel s).le_tsum z
        (fun w _ => productKernel_classicalWalkKernel_nonneg hs w)
    _ = 1 := tsum_productKernel_classicalWalkKernel s

lemma integrableOn_damped_exp {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun s : ℝ => Real.exp (-(μ * s))) (Ioi 0) := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -μ) (by linarith) 0

/-- Time integrability of every fixed massive Green coefficient. -/
lemma integrableOn_damped_productKernel {μ : ℝ} (hμ : 0 < μ) (z : ℤ × ℤ) :
    IntegrableOn (fun s : ℝ => Real.exp (-(μ * s)) *
      productKernel (classicalWalkKernel s) z) (Ioi 0) := by
  apply (integrableOn_damped_exp hμ).mono'
  · exact ((by fun_prop : Measurable (fun s : ℝ => Real.exp (-(μ * s)))).mul
      (measurable_productKernel_classicalWalkKernel_time z)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
      abs_of_nonneg (productKernel_classicalWalkKernel_nonneg hs.le z)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _)
      (productKernel_classicalWalkKernel_le_one hs.le z)

/-- A damped first heat difference. -/
def dampedFirstDifference (μ : ℝ) (a : CardinalDirection)
    (s : ℝ) (z : ℤ × ℤ) : ℝ :=
  Real.exp (-(μ * s)) * difference (directionVector a)
    (productKernel (classicalWalkKernel s)) z

/-- A damped second heat difference. -/
def dampedSecondDifference (μ : ℝ) (a b : CardinalDirection)
    (s : ℝ) (z : ℤ × ℤ) : ℝ :=
  Real.exp (-(μ * s)) * difference (directionVector b)
    (difference (directionVector a) (productKernel (classicalWalkKernel s))) z

lemma integrableOn_dampedFirstDifference {μ : ℝ} (hμ : 0 < μ)
    (a : CardinalDirection) (z : ℤ × ℤ) :
    IntegrableOn (dampedFirstDifference μ a · z) (Ioi 0) := by
  have h₁ := integrableOn_damped_productKernel hμ (z + directionVector a)
  have h₂ := integrableOn_damped_productKernel hμ z
  apply (h₁.sub h₂).congr
  filter_upwards with s
  simp only [Pi.sub_apply, dampedFirstDifference, difference]
  ring

lemma integrableOn_dampedSecondDifference {μ : ℝ} (hμ : 0 < μ)
    (a b : CardinalDirection) (z : ℤ × ℤ) :
    IntegrableOn (dampedSecondDifference μ a b · z) (Ioi 0) := by
  have h₁ := integrableOn_dampedFirstDifference hμ a (z + directionVector b)
  have h₂ := integrableOn_dampedFirstDifference hμ a z
  apply (h₁.sub h₂).congr
  filter_upwards with s
  simp only [Pi.sub_apply, dampedSecondDifference, dampedFirstDifference, difference]
  ring

/-- Tonelli/finite-sum comparison for a family of integrated lattice
coefficients. The pointwise-in-time `ℓ¹` hypotheses are exactly the form
supplied by the heat-difference theorems. -/
lemma summable_integral_norm_and_tsum_le_of_time_bounds
    {f : (ℤ × ℤ) → ℝ → ℝ} {w : ℝ → ℝ} {B : ℝ}
    (hf : ∀ z, IntegrableOn (f z) (Ioi 0))
    (hw : IntegrableOn w (Ioi 0))
    (hsum : ∀ s, 0 < s → Summable (fun z => |f z s|))
    (hbound : ∀ s, 0 < s → (∑' z, |f z s|) ≤ w s)
    (hB : (∫ s in Ioi 0, w s) ≤ B) :
    Summable (fun z => ‖∫ s in Ioi 0, f z s‖) ∧
      (∑' z, ‖∫ s in Ioi 0, f z s‖) ≤ B := by
  have hfinite : ∀ u : Finset (ℤ × ℤ),
      ∑ z ∈ u, ‖∫ s in Ioi 0, f z s‖ ≤ B := by
    intro u
    calc
      ∑ z ∈ u, ‖∫ s in Ioi 0, f z s‖
          ≤ ∑ z ∈ u, ∫ s in Ioi 0, ‖f z s‖ := by
        exact Finset.sum_le_sum fun z _ => norm_integral_le_integral_norm _
      _ = ∫ s in Ioi 0, ∑ z ∈ u, ‖f z s‖ := by
        symm
        exact integral_finsetSum u (fun z _ => (hf z).norm)
      _ ≤ ∫ s in Ioi 0, w s := by
        apply integral_mono_ae
        · exact integrable_finsetSum u (fun z _ => (hf z).norm)
        · exact hw
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          change 0 < s at hs
          calc
            ∑ z ∈ u, ‖f z s‖ = ∑ z ∈ u, |f z s| := by
              simp only [Real.norm_eq_abs]
            _ ≤ ∑' z, |f z s| :=
              (hsum s hs).sum_le_tsum u (fun z _ => abs_nonneg _)
            _ ≤ w s := hbound s hs
      _ ≤ B := hB
  exact ⟨summable_of_sum_le (fun z => norm_nonneg _) hfinite,
    Real.tsum_le_of_sum_le (fun z => norm_nonneg _) hfinite⟩

/-- The pointwise massive Green function obtained from the actual classical
walk, not from an abstract resolvent-kernel class. -/
noncomputable def massiveWalkKernel (μ : ℝ) (z : ℤ × ℤ) : ℝ :=
  ∫ s in Ioi 0, Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z

/-- Time-integrated first-difference coefficients. -/
noncomputable def massiveFirstDifferenceKernel (μ : ℝ)
    (a : CardinalDirection) (z : ℤ × ℤ) : ℝ :=
  ∫ s in Ioi 0, dampedFirstDifference μ a s z

/-- Time-integrated second-difference coefficients. -/
noncomputable def massiveSecondDifferenceKernel (μ : ℝ)
    (a b : CardinalDirection) (z : ℤ × ℤ) : ℝ :=
  ∫ s in Ioi 0, dampedSecondDifference μ a b s z

lemma massiveFirstDifferenceKernel_eq_difference {μ : ℝ} (hμ : 0 < μ)
    (a : CardinalDirection) (z : ℤ × ℤ) :
    massiveFirstDifferenceKernel μ a z =
      difference (directionVector a) (massiveWalkKernel μ) z := by
  have h₁ := integrableOn_damped_productKernel hμ (z + directionVector a)
  have h₂ := integrableOn_damped_productKernel hμ z
  rw [massiveFirstDifferenceKernel, difference, massiveWalkKernel,
    massiveWalkKernel]
  rw [show (fun s => dampedFirstDifference μ a s z) = fun s =>
      Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s)
          (z + directionVector a) -
        Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z by
    funext s
    simp only [dampedFirstDifference, difference]
    ring]
  exact integral_sub h₁ h₂

lemma massiveSecondDifferenceKernel_eq_difference {μ : ℝ} (hμ : 0 < μ)
    (a b : CardinalDirection) (z : ℤ × ℤ) :
    massiveSecondDifferenceKernel μ a b z =
      difference (directionVector b)
        (difference (directionVector a) (massiveWalkKernel μ)) z := by
  have h₁ := integrableOn_dampedFirstDifference hμ a (z + directionVector b)
  have h₂ := integrableOn_dampedFirstDifference hμ a z
  rw [massiveSecondDifferenceKernel]
  change _ = difference (directionVector a) (massiveWalkKernel μ)
      (z + directionVector b) - difference (directionVector a) (massiveWalkKernel μ) z
  rw [← massiveFirstDifferenceKernel_eq_difference hμ a (z + directionVector b),
    ← massiveFirstDifferenceKernel_eq_difference hμ a z]
  rw [show (fun s => dampedSecondDifference μ a b s z) = fun s =>
      dampedFirstDifference μ a s (z + directionVector b) -
        dampedFirstDifference μ a s z by
    funext s
    simp only [dampedSecondDifference, dampedFirstDifference, difference]
    ring]
  exact integral_sub h₁ h₂

end
end MassiveHeat
end SquareIce


open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented

namespace SquareIce.MassiveHeat

noncomputable section

lemma summable_abs_dampedFirstDifference_time (μ : ℝ) (a : CardinalDirection)
    {s : ℝ} (_hs : 0 ≤ s) :
    Summable (fun z => |dampedFirstDifference μ a s z|) := by
  have h := (summable_difference (summable_productKernel_classicalWalkKernel s)
    (directionVector a)).abs.mul_left (Real.exp (-(μ * s)))
  simpa only [dampedFirstDifference, abs_mul, abs_of_nonneg (Real.exp_nonneg _)] using h

lemma summable_abs_dampedSecondDifference_time (μ : ℝ)
    (a b : CardinalDirection) {s : ℝ} (hs : 0 ≤ s) :
    Summable (fun z => |dampedSecondDifference μ a b s z|) := by
  have h := (classicalWalkKernel_secondDifference_le hs a b).1.mul_left
    (Real.exp (-(μ * s)))
  simpa only [dampedSecondDifference, abs_mul, abs_of_nonneg (Real.exp_nonneg _)] using h

lemma tsum_abs_dampedFirstDifference_le (μ : ℝ) (a : CardinalDirection)
    {s : ℝ} (hs : 0 ≤ s) :
    (∑' z, |dampedFirstDifference μ a s z|) ≤ 4 * firstDifferenceWeight μ s := by
  calc
    (∑' z, |dampedFirstDifference μ a s z|) =
        Real.exp (-(μ * s)) * ∑' z, |difference (directionVector a)
          (productKernel (classicalWalkKernel s)) z| := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro z
      simp only [dampedFirstDifference, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ Real.exp (-(μ * s)) * (4 / √(1 + s)) :=
      mul_le_mul_of_nonneg_left (classicalWalkKernel_firstDifference_le hs a)
        (Real.exp_nonneg _)
    _ = 4 * firstDifferenceWeight μ s := by
      unfold firstDifferenceWeight
      rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (by positivity)]
      ring

lemma tsum_abs_dampedSecondDifference_le (μ : ℝ)
    (a b : CardinalDirection) {s : ℝ} (hs : 0 ≤ s) :
    (∑' z, |dampedSecondDifference μ a b s z|) ≤
      32 * secondDifferenceWeight μ s := by
  calc
    (∑' z, |dampedSecondDifference μ a b s z|) =
        Real.exp (-(μ * s)) * ∑' z, |difference (directionVector b)
          (difference (directionVector a) (productKernel (classicalWalkKernel s))) z| := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro z
      simp only [dampedSecondDifference, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ Real.exp (-(μ * s)) * (32 / (1 + s)) :=
      mul_le_mul_of_nonneg_left (classicalWalkKernel_secondDifference_le hs a b).2
        (Real.exp_nonneg _)
    _ = 32 * secondDifferenceWeight μ s := by
      unfold secondDifferenceWeight
      ring

/-- Unconditional integrated first-difference coefficients, with the exact
`μ^(-1/2)` scaling (written using the square root). -/
theorem massiveFirstDifferenceKernel_summable_and_tsum_abs_le
    {μ : ℝ} (hμ : 0 < μ) (a : CardinalDirection) :
    Summable (massiveFirstDifferenceKernel μ a) ∧
      (∑' z, |massiveFirstDifferenceKernel μ a z|) ≤ 4 * √(Real.pi / μ) := by
  have h := summable_integral_norm_and_tsum_le_of_time_bounds
    (f := fun z s => dampedFirstDifference μ a s z)
    (w := fun s => 4 * firstDifferenceWeight μ s)
    (B := 4 * √(Real.pi / μ))
    (fun z => integrableOn_dampedFirstDifference hμ a z)
    ((integrable_firstDifferenceWeight hμ).const_mul 4)
    (fun _ hs => summable_abs_dampedFirstDifference_time μ a hs.le)
    (fun _ hs => tsum_abs_dampedFirstDifference_le μ a hs.le)
    (by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_firstDifferenceWeight_le_sqrt hμ)
        (by norm_num))
  constructor
  · exact h.1.of_norm
  · simpa only [massiveFirstDifferenceKernel, Real.norm_eq_abs] using h.2

/-- Unconditional integrated second-difference coefficients, with mass scaling
`32 / μ`. This is the `ℓ¹` input to the coefficient representation in
`lem:mult`; no Mikhlin hypothesis occurs here. -/
theorem massiveSecondDifferenceKernel_summable_and_tsum_abs_le
    {μ : ℝ} (hμ : 0 < μ) (a b : CardinalDirection) :
    Summable (massiveSecondDifferenceKernel μ a b) ∧
      (∑' z, |massiveSecondDifferenceKernel μ a b z|) ≤ 32 * μ⁻¹ := by
  have h := summable_integral_norm_and_tsum_le_of_time_bounds
    (f := fun z s => dampedSecondDifference μ a b s z)
    (w := fun s => 32 * secondDifferenceWeight μ s)
    (B := 32 * μ⁻¹)
    (fun z => integrableOn_dampedSecondDifference hμ a b z)
    ((integrable_secondDifferenceWeight hμ).const_mul 32)
    (fun _ hs => summable_abs_dampedSecondDifference_time μ a b hs.le)
    (fun _ hs => tsum_abs_dampedSecondDifference_le μ a b hs.le)
    (by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_secondDifferenceWeight_le hμ)
        (by norm_num))
  constructor
  · exact h.1.of_norm
  · simpa only [massiveSecondDifferenceKernel, Real.norm_eq_abs] using h.2

/-- The first differences of the massive Green function itself are summable
and satisfy the quantitative `ℓ¹` estimate. -/
theorem summable_massiveWalkKernel_firstDifference {μ : ℝ} (hμ : 0 < μ)
    (a : CardinalDirection) :
    Summable (difference (directionVector a) (massiveWalkKernel μ)) := by
  apply (massiveFirstDifferenceKernel_summable_and_tsum_abs_le hμ a).1.congr
  intro z
  exact massiveFirstDifferenceKernel_eq_difference hμ a z

theorem tsum_abs_massiveWalkKernel_firstDifference_le {μ : ℝ} (hμ : 0 < μ)
    (a : CardinalDirection) :
    (∑' z, |difference (directionVector a) (massiveWalkKernel μ) z|) ≤
      4 * √(Real.pi / μ) := by
  calc
    (∑' z, |difference (directionVector a) (massiveWalkKernel μ) z|) =
        ∑' z, |massiveFirstDifferenceKernel μ a z| := by
      apply tsum_congr
      intro z
      rw [massiveFirstDifferenceKernel_eq_difference hμ a z]
    _ ≤ 4 * √(Real.pi / μ) :=
      (massiveFirstDifferenceKernel_summable_and_tsum_abs_le hμ a).2

/-- The second differences of the massive Green function itself are summable
and satisfy the quantitative `ℓ¹` estimate. -/
theorem summable_massiveWalkKernel_secondDifference {μ : ℝ} (hμ : 0 < μ)
    (a b : CardinalDirection) :
    Summable (difference (directionVector b)
      (difference (directionVector a) (massiveWalkKernel μ))) := by
  apply (massiveSecondDifferenceKernel_summable_and_tsum_abs_le hμ a b).1.congr
  intro z
  exact massiveSecondDifferenceKernel_eq_difference hμ a b z

theorem tsum_abs_massiveWalkKernel_secondDifference_le {μ : ℝ} (hμ : 0 < μ)
    (a b : CardinalDirection) :
    (∑' z, |difference (directionVector b)
      (difference (directionVector a) (massiveWalkKernel μ)) z|) ≤ 32 * μ⁻¹ := by
  calc
    (∑' z, |difference (directionVector b)
        (difference (directionVector a) (massiveWalkKernel μ)) z|) =
        ∑' z, |massiveSecondDifferenceKernel μ a b z| := by
      apply tsum_congr
      intro z
      rw [massiveSecondDifferenceKernel_eq_difference hμ a b z]
    _ ≤ 32 * μ⁻¹ :=
      (massiveSecondDifferenceKernel_summable_and_tsum_abs_le hμ a b).2

end
end SquareIce.MassiveHeat


namespace SquareIce.MassiveHeat

open InfiniteVolume InfiniteVolume.PhaseAugmented

noncomputable section

/-- Complex scalar coefficients for the actual phase-augmented action. -/
noncomputable def complexMassiveWalkKernelFirstDifference (μ : ℝ)
    (a : CardinalDirection) : Lattice → ℂ :=
  fun z => (difference (directionVector a) (massiveWalkKernel μ) z : ℂ)

/-- Complex second-difference coefficients for the actual phase-augmented
action. -/
noncomputable def complexMassiveWalkKernelSecondDifference (μ : ℝ)
    (a b : CardinalDirection) : Lattice → ℂ :=
  fun z => (difference (directionVector b)
    (difference (directionVector a) (massiveWalkKernel μ)) z : ℂ)

lemma summable_complexMassiveWalkKernelFirstDifference {μ : ℝ} (hμ : 0 < μ)
    (a : CardinalDirection) :
    Summable (complexMassiveWalkKernelFirstDifference μ a) := by
  exact Complex.summable_ofReal.2 (summable_massiveWalkKernel_firstDifference hμ a)

lemma summable_complexMassiveWalkKernelSecondDifference {μ : ℝ} (hμ : 0 < μ)
    (a b : CardinalDirection) :
    Summable (complexMassiveWalkKernelSecondDifference μ a b) := by
  exact Complex.summable_ofReal.2 (summable_massiveWalkKernel_secondDifference hμ a b)

/-- Operator-norm transfer of the actual massive first-difference coefficients.
This is deterministic convolution/transference only, not a Mikhlin bound. -/
theorem norm_convolutionOperator_massiveFirstDifference_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (a : CardinalDirection) :
    ‖convolutionOperator D p (complexMassiveWalkKernelFirstDifference μ a)‖ ≤
      4 * √(Real.pi / μ) := by
  calc
    ‖convolutionOperator D p (complexMassiveWalkKernelFirstDifference μ a)‖
        ≤ ∑' z, ‖complexMassiveWalkKernelFirstDifference μ a z‖ :=
      norm_convolutionOperator_le D p (summable_complexMassiveWalkKernelFirstDifference hμ a)
    _ = ∑' z, |difference (directionVector a) (massiveWalkKernel μ) z| := by
      apply tsum_congr
      intro z
      exact RCLike.norm_ofReal _
    _ ≤ 4 * √(Real.pi / μ) := tsum_abs_massiveWalkKernel_firstDifference_le hμ a

/-- Operator-norm transfer of the actual massive second-difference
coefficients, retaining the factor `μ⁻¹`. -/
theorem norm_convolutionOperator_massiveSecondDifference_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (a b : CardinalDirection) :
    ‖convolutionOperator D p (complexMassiveWalkKernelSecondDifference μ a b)‖ ≤
      32 * μ⁻¹ := by
  calc
    ‖convolutionOperator D p (complexMassiveWalkKernelSecondDifference μ a b)‖
        ≤ ∑' z, ‖complexMassiveWalkKernelSecondDifference μ a b z‖ :=
      norm_convolutionOperator_le D p
        (summable_complexMassiveWalkKernelSecondDifference hμ a b)
    _ = ∑' z, |difference (directionVector b)
        (difference (directionVector a) (massiveWalkKernel μ)) z| := by
      apply tsum_congr
      intro z
      exact RCLike.norm_ofReal _
    _ ≤ 32 * μ⁻¹ := tsum_abs_massiveWalkKernel_secondDifference_le hμ a b

#print axioms massiveFirstDifferenceKernel_summable_and_tsum_abs_le
#print axioms massiveSecondDifferenceKernel_summable_and_tsum_abs_le
#print axioms summable_massiveWalkKernel_firstDifference
#print axioms summable_massiveWalkKernel_secondDifference
#print axioms norm_convolutionOperator_massiveFirstDifference_le
#print axioms norm_convolutionOperator_massiveSecondDifference_le

end
end SquareIce.MassiveHeat
