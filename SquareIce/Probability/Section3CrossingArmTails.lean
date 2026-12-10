import SquareIce.TorusLimit.DKKLMPlaneSpinLaw
import SquareIce.Components.ActualContinuousCircuitDefect
import SquareIce.Components.OrderedRectangleCrossings

/-! Proposition 3.4 on the square-ice arrow law, using the full-plane,
unconditional specializations of DKKLM Lemma 19.1 and Theorem 19.7
(arXiv:2603.06268v1) at weight one. -/

set_option autoImplicit false
set_option warningAsError true

open scoped ENNReal
open MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

open InfiniteVolume OrderedRectangleCrossings

private theorem planeHeight_false (ω : Environment) :
    planeHeight (ω, false) = normalizedHeight ω := by
  funext z
  simp [planeHeight]

/-- The two estimates used in Proposition 3.4 retain their real rectangle
and annulus arguments. The constants are uniform in the centres and scales. -/
theorem exists_crossing_and_arm_tails_of_DKKLM
    (π : ProbabilityMeasure Environment) {c β : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (hβ : 0 < β)
    (hcross : ∀ (d : Fin 4) (a b w ℓ : ℝ), 1 ≤ w → w ≤ ℓ → ℓ ≤ 48 * w →
      ∀ m : ℕ, (planeSpinLaw π : Measure PlaneSpinState)
        {s | 2 * m ≤ realOrderedCrossingCount (planeHeight s) d a b w ℓ} ≤
        ENNReal.ofReal ((1 - c ^ (ℓ / w)) ^ m))
    (harm : ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
      ∀ (hshift : r + 1 ≤ R - 1) (m : ℕ), (planeSpinLaw π : Measure PlaneSpinState)
        {s | m ≤ continuousSignedK (planeHeight s) x r R hshift 1 (-1)} ≤
        ENNReal.ofReal ((r / R) ^ (β * (m : ℝ) ^ 2))) :
    ∃ q : ℝ, q ∈ Ioo (0 : ℝ) 1 ∧ 0 < β ∧
      (∀ (d : Fin 4) (a b w ℓ : ℝ), 1 ≤ w → w ≤ ℓ → ℓ ≤ 48 * w →
        ∀ m : ℕ, (π : Measure Environment)
          {ω | 2 * m ≤ realOrderedCrossingCount (normalizedHeight ω) d a b w ℓ} ≤
          2 * ENNReal.ofReal (q ^ m)) ∧
      (∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
        ∀ (hshift : r + 1 ≤ R - 1) (m : ℕ), (π : Measure Environment)
          {ω | m ≤ actualContinuousK ω x r R hshift} ≤
          2 * ENNReal.ofReal ((r / R) ^ (β * (m : ℝ) ^ 2))) := by
  let q : ℝ := 1 - c ^ (48 : ℝ)
  have hq : q ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (Real.rpow_lt_one hc.1.le hc.2 (by norm_num)),
      sub_lt_self _ (Real.rpow_pos_of_pos hc.1 _)⟩
  refine ⟨q, hq, hβ, ?_, ?_⟩
  · intro d a b w ℓ hw hwl hℓ m
    have hw₀ : 0 < w := by linarith
    have hρ : ℓ / w ≤ 48 := (div_le_iff₀ hw₀).2 hℓ
    have hρ₀ : 0 < ℓ / w := div_pos (hw₀.trans_le hwl) hw₀
    have hb : 0 ≤ 1 - c ^ (ℓ / w) :=
      (sub_pos.mpr (Real.rpow_lt_one hc.1.le hc.2 hρ₀)).le
    have hle : 1 - c ^ (ℓ / w) ≤ q :=
      sub_le_sub_left (Real.rpow_le_rpow_of_exponent_ge hc.1 hc.2.le hρ) 1
    apply (measure_le_two_mul_planeSpinLaw π (B :=
      {s | 2 * m ≤ realOrderedCrossingCount (planeHeight s) d a b w ℓ}) ?_).trans
    · exact mul_le_mul_right ((hcross d a b w ℓ hw hwl hℓ m).trans
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hb hle m))) _
    · intro ω hω
      change 2 * m ≤ realOrderedCrossingCount (planeHeight (ω, false)) d a b w ℓ
      rw [planeHeight_false]
      exact hω
  · intro x r R hr hR hshift m
    apply (measure_le_two_mul_planeSpinLaw π (B :=
      {s | m ≤ continuousSignedK (planeHeight s) x r R hshift 1 (-1)}) ?_).trans
    · exact mul_le_mul_right (harm x r R hr hR hshift m) _
    · intro ω hω
      change m ≤ continuousSignedK (planeHeight (ω, false)) x r R hshift 1 (-1)
      rw [planeHeight_false]
      exact hω

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
