import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Positivity

/-!
# Conditional component tail estimates

This module isolates the probabilistic input used in the square-ice component
estimates.  The crossing and arm estimates are fields of `CrossingArmTails`;
they are not proved here.  All subsequent estimates are theorems.
-/

open scoped ENNReal NNReal BigOperators
open MeasureTheory

namespace SquareIce

/-- Abstract indices for the quadratic alternating-arm bound and the four
rectangle-crossing bounds. `K ω v R r` and `Z ω x t d` are nonnegative integer
counting variables; their geometric definitions are deliberately outside this
algebraic interface. -/
structure CrossingArmTails (Ω V X : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) where
  beta : ℝ
  beta_pos : 0 < beta
  q : ℝ
  q_pos : 0 < q
  q_lt_one : q < 1
  K : Ω → V → ℝ → ℝ → ℕ
  Z : Ω → X → ℝ → Fin 4 → ℕ
  quadratic_arm_tail : ∀ (v : V) (R r : ℝ) (m : ℕ),
    4 ≤ r → r ≤ R / 2 →
    μ {ω | m ≤ K ω v R r} ≤
      ENNReal.ofReal (2 * Real.rpow (r / R) (beta * (m : ℝ) ^ 2))
  rectangle_crossing_tail : ∀ (x : X) (t : ℝ) (d : Fin 4) (m : ℕ),
    32 ≤ t → μ {ω | 2 * m ≤ Z ω x t d} ≤ ENNReal.ofReal (2 * q ^ m)

/-- The extra deterministic geometric input for the radius estimate: absence
of arms, `K = 0`, traps the component at scale `L`. -/
structure RadiusTailData (Ω V X : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) extends CrossingArmTails Ω V X μ where
  radius : Ω → V → ℝ
  radius_le_of_K_eq_zero : ∀ (ω : Ω) (v : V) (L : ℝ), 64 ≤ L →
    K ω v (L / 8) 4 = 0 → radius ω v ≤ L

namespace RadiusTailData

variable {Ω V X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The exact intermediate estimate in the proof of `lem:radius.tail`. -/
theorem measure_radius_gt_le (D : RadiusTailData Ω V X μ)
    (v : V) {L : ℝ} (hL : 64 ≤ L) :
    μ {ω | L < D.radius ω v} ≤ ENNReal.ofReal (2 * Real.rpow (32 / L) D.beta) := by
  have hR : (4 : ℝ) ≤ (L / 8) / 2 := by linarith
  have hsub : {ω | L < D.radius ω v} ⊆ {ω | 1 ≤ D.K ω v (L / 8) 4} := by
    intro ω hω
    by_contra hK
    have hK0 : D.K ω v (L / 8) 4 = 0 :=
      Nat.eq_zero_of_not_pos (fun hpos => hK (by omega : 1 ≤ D.K ω v (L / 8) 4))
    exact (not_lt_of_ge (D.radius_le_of_K_eq_zero ω v L hL hK0)) hω
  calc
    μ {ω | L < D.radius ω v} ≤ μ {ω | 1 ≤ D.K ω v (L / 8) 4} := measure_mono hsub
    _ ≤ ENNReal.ofReal
        (2 * Real.rpow (4 / (L / 8)) (D.beta * ((1 : ℕ) : ℝ) ^ 2)) :=
      D.quadratic_arm_tail v (L / 8) 4 1 (by norm_num) hR
    _ = ENNReal.ofReal (2 * Real.rpow (32 / L) D.beta) := by
      have hbase : 4 / (L / 8) = 32 / L := by ring
      simp only [Nat.cast_one, one_pow, mul_one, hbase]

/-- `lem:radius.tail`, conditional on the explicitly named geometric and arm
inputs. No finiteness constant is left implicit. -/
theorem radius_tail (D : RadiusTailData Ω V X μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : V) (L : ℝ), 64 ≤ L →
      μ {ω | L < D.radius ω v} ≤ ENNReal.ofReal (C * Real.rpow L (-D.beta)) := by
  refine ⟨2 * Real.rpow 32 D.beta,
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _), ?_⟩
  intro v L hL
  have hL0 : 0 < L := by linarith
  calc
    μ {ω | L < D.radius ω v} ≤ ENNReal.ofReal (2 * Real.rpow (32 / L) D.beta) :=
      D.measure_radius_gt_le v hL
    _ = ENNReal.ofReal
        ((2 * Real.rpow 32 D.beta) * Real.rpow L (-D.beta)) := by
      congr 1
      change 2 * ((32 / L) ^ D.beta) = 2 * (32 : ℝ) ^ D.beta * L ^ (-D.beta)
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 32) hL0.le]
      rw [Real.rpow_neg hL0.le]
      field_simp

end RadiusTailData
end SquareIce


namespace SquareIce

/-- Finite-family interface for the same-scale count. The first field after
`N` is the deterministic finite-box bound used only for `1 ≤ t < 32`. The
large-scale inequality is exactly the conclusion of the geometric interface
lemma; its circuit/crossing proof is not an input to the algebra below. -/
structure ComponentCountData (Ω V X : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) extends CrossingArmTails Ω V X μ where
  N : Ω → X → ℝ → ℕ
  smallScaleBound : ℕ
  large_scale_interface : ∀ (ω : Ω) (x : X) (t : ℝ), 32 ≤ t →
    N ω x t ≤ 2 + ∑ d, Z ω x t d
  small_scale_interface : ∀ (ω : Ω) (x : X) (t : ℝ), 1 ≤ t → t < 32 →
    N ω x t ≤ smallScaleBound

/-- Integer division by eight is the index conversion forced by the four-way
union bound and the deletion of at most two circuits. -/
def crossingIndex (m : ℕ) : ℕ := (m - 2) / 8

lemma exists_large_crossing {n m : ℕ} {z : Fin 4 → ℕ}
    (hmn : m ≤ n) (hn : n ≤ 2 + ∑ d, z d) :
    ∃ d, 2 * crossingIndex m ≤ z d := by
  by_contra h
  push Not at h
  have hmsub : m - 2 ≤ ∑ d, z d := by omega
  have hdiv : 8 * crossingIndex m ≤ m - 2 := by
    simpa [crossingIndex, Nat.mul_comm] using Nat.div_mul_le_self (m - 2) 8
  rw [Fin.sum_univ_four] at hmsub
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  omega

namespace ComponentCountData

variable {Ω V X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The four rectangles give the exact bound `8 * q ^ crossingIndex m`, with no
probabilistic independence assumption. -/
theorem measure_count_ge_le_pow (D : ComponentCountData Ω V X μ)
    (x : X) {t : ℝ} (ht : 32 ≤ t) (m : ℕ) :
    μ {ω | m ≤ D.N ω x t} ≤ ENNReal.ofReal (8 * D.q ^ crossingIndex m) := by
  let k := crossingIndex m
  have hsub : {ω | m ≤ D.N ω x t} ⊆
      ⋃ d, {ω | 2 * k ≤ D.Z ω x t d} := by
    intro ω hω
    obtain ⟨d, hd⟩ := exists_large_crossing hω (D.large_scale_interface ω x t ht)
    exact Set.mem_iUnion.mpr ⟨d, hd⟩
  calc
    μ {ω | m ≤ D.N ω x t} ≤ μ (⋃ d, {ω | 2 * k ≤ D.Z ω x t d}) := measure_mono hsub
    _ ≤ ∑ d, μ {ω | 2 * k ≤ D.Z ω x t d} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _d : Fin 4, ENNReal.ofReal (2 * D.q ^ k) := by
      exact Finset.sum_le_sum (fun d _ => D.rectangle_crossing_tail x t d k ht)
    _ = ENNReal.ofReal (8 * D.q ^ k) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast]
      change ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal (2 * D.q ^ k) = _
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      ring

end ComponentCountData
end SquareIce


namespace SquareIce.ComponentCountData

variable {Ω V X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The rate obtained from `q`, after the eightfold loss in the integer
union-bound index. -/
noncomputable def countRate (D : ComponentCountData Ω V X μ) : ℝ :=
  -Real.log D.q / 8

lemma countRate_pos (D : ComponentCountData Ω V X μ) : 0 < countRate D := by
  unfold countRate
  have hlog := Real.log_neg D.q_pos D.q_lt_one
  exact div_pos (neg_pos.mpr hlog) (by norm_num)

lemma le_eight_mul_crossingIndex_add_nine (m : ℕ) :
    m ≤ 8 * crossingIndex m + 9 := by
  have hmod := Nat.mod_lt (m - 2) (by norm_num : 0 < 8)
  have hdivmod := Nat.div_add_mod (m - 2) 8
  unfold crossingIndex
  omega

/-- Conversion of the discrete geometric bound to an exponential in `m`.
The factor `exp (9 * countRate D)` is exactly the rounding loss. -/
lemma eight_mul_q_pow_le (D : ComponentCountData Ω V X μ) (m : ℕ) :
    8 * D.q ^ crossingIndex m ≤
      (8 * Real.exp (9 * countRate D)) * Real.exp (-countRate D * m) := by
  let k := crossingIndex m
  have hnat : m ≤ 8 * k + 9 := le_eight_mul_crossingIndex_add_nine m
  have hm : (m : ℝ) ≤ 8 * (k : ℝ) + 9 := by exact_mod_cast hnat
  have hlog : Real.log D.q < 0 := Real.log_neg D.q_pos D.q_lt_one
  have hk : ((m : ℝ) - 9) / 8 ≤ (k : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonpos_left hk hlog.le
  have hexponent : Real.log D.q * (k : ℝ) ≤
      9 * countRate D + (-countRate D * (m : ℝ)) := by
    calc
      Real.log D.q * (k : ℝ) ≤ Real.log D.q * (((m : ℝ) - 9) / 8) := hmul
      _ = 9 * countRate D + (-countRate D * (m : ℝ)) := by
        unfold countRate
        ring
  calc
    8 * D.q ^ k = 8 * Real.exp (Real.log D.q * (k : ℝ)) := by
      congr 1
      calc
        D.q ^ k = D.q ^ (k : ℝ) := (Real.rpow_natCast D.q k).symm
        _ = Real.exp (Real.log D.q * (k : ℝ)) := Real.rpow_def_of_pos D.q_pos _
    _ ≤ 8 * Real.exp (9 * countRate D + (-countRate D * (m : ℝ))) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by norm_num)
    _ = (8 * Real.exp (9 * countRate D)) * Real.exp (-countRate D * m) := by
      rw [Real.exp_add]
      ring

/-- A single explicit constant works for both scale regimes. The final `+ 1`
is not needed in either individual branch, but makes the combination
transparent and strictly positive. -/
noncomputable def uniformTailPrefactor (D : ComponentCountData Ω V X μ) : ℝ :=
  8 * Real.exp (9 * countRate D) +
    Real.exp (countRate D * D.smallScaleBound) + 1

lemma uniformTailPrefactor_pos (D : ComponentCountData Ω V X μ) :
    0 < uniformTailPrefactor D := by
  unfold uniformTailPrefactor
  positivity

/-- `eq:same.scale.exponential.tail`, including the small-scale box bound and
all rounding constants. -/
theorem measure_count_ge_le_exp (D : ComponentCountData Ω V X μ)
    [IsProbabilityMeasure μ] (x : X) {t : ℝ} (ht : 1 ≤ t) (m : ℕ) :
    μ {ω | m ≤ D.N ω x t} ≤
      ENNReal.ofReal (uniformTailPrefactor D * Real.exp (-countRate D * m)) := by
  by_cases ht32 : 32 ≤ t
  · calc
      μ {ω | m ≤ D.N ω x t} ≤ ENNReal.ofReal (8 * D.q ^ crossingIndex m) :=
        D.measure_count_ge_le_pow x ht32 m
      _ ≤ ENNReal.ofReal
          ((8 * Real.exp (9 * countRate D)) * Real.exp (-countRate D * m)) :=
        ENNReal.ofReal_le_ofReal (eight_mul_q_pow_le D m)
      _ ≤ ENNReal.ofReal
          (uniformTailPrefactor D * Real.exp (-countRate D * m)) := by
        apply ENNReal.ofReal_le_ofReal
        have he : 0 ≤ Real.exp (-countRate D * (m : ℝ)) := (Real.exp_pos _).le
        unfold uniformTailPrefactor
        nlinarith [Real.exp_pos (countRate D * (D.smallScaleBound : ℝ))]
  · have htsmall : t < 32 := lt_of_not_ge ht32
    have hN : ∀ ω, D.N ω x t ≤ D.smallScaleBound := fun ω =>
      D.small_scale_interface ω x t ht htsmall
    by_cases hm : m ≤ D.smallScaleBound
    · have hmeasure : μ {ω | m ≤ D.N ω x t} ≤ 1 := by
        calc
          μ {ω | m ≤ D.N ω x t} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have hexp : (1 : ℝ) ≤
          Real.exp (countRate D * (D.smallScaleBound : ℝ)) *
            Real.exp (-countRate D * (m : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have hmreal : (m : ℝ) ≤ D.smallScaleBound := by exact_mod_cast hm
        have hc := (countRate_pos D).le
        nlinarith
      calc
        μ {ω | m ≤ D.N ω x t} ≤ 1 := hmeasure
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal
            (Real.exp (countRate D * (D.smallScaleBound : ℝ)) *
              Real.exp (-countRate D * m)) := ENNReal.ofReal_le_ofReal hexp
        _ ≤ ENNReal.ofReal
            (uniformTailPrefactor D * Real.exp (-countRate D * m)) := by
          apply ENNReal.ofReal_le_ofReal
          have he : 0 ≤ Real.exp (-countRate D * (m : ℝ)) := (Real.exp_pos _).le
          unfold uniformTailPrefactor
          nlinarith [Real.exp_pos (9 * countRate D)]
    · have hempty : {ω | m ≤ D.N ω x t} = (∅ : Set Ω) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hω => hm (le_trans hω (hN ω))
      rw [hempty, measure_empty]
      exact bot_le

end SquareIce.ComponentCountData
