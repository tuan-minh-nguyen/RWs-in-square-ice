import SquareIce.Analysis.ReversibleExplicitSimpleWalk
import SquareIce.Analysis.ReversibleHeightSource

/-!
# Geometric-time reversible height identity on the original drift

The random walk in this file is the explicit uniform law on paths
`Fin n → Fin 4`.  All finite-path exchanges precede the absolutely convergent
geometric `tsum` step.  No height log estimate, covariance sign assumption, or
independence premise is introduced.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter
open Classical

namespace SquareIce.Analysis.ReversibleGeometricTime

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight
open SquareIce.Analysis.ReversibleSimpleWalk
open SquareIce.Analysis.ReversibleHeightIdentity
open SquareIce.Analysis.ReversibleHeightResolvent

noncomputable section

/-- One explicit step is a nearest-neighbor edge in the canonical path sense. -/
lemma adjacent_walkStep (u : Fin 4) (z : Lattice) :
    Adjacent z (walkStep u + z) := by
  fin_cases u
  · left
    change (1, 0) + z = z + (1, 0)
    abel
  · right; left
    change z = (-(1 : ℤ), 0) + z + (1, 0)
    abel
  · right; right; left
    change (0, 1) + z = z + (0, 1)
    abel
  · right; right; right
    change z = (0, -(1 : ℤ)) + z + (0, 1)
    abel

/-- Every sampled endpoint really is the endpoint of the canonical inductive
nearest-neighbor path with exactly `n` edges. -/
theorem walkPositionPath {n : ℕ} (p : Fin n → Fin 4) :
    SimpleWalkPath n 0 (walkPosition p) := by
  induction n with
  | zero =>
      convert SimpleWalkPath.zero 0 using 1
      simp [walkPosition]
  | succ n ih =>
      rw [← Fin.cons_self_tail p, walkPosition_cons]
      exact SimpleWalkPath.cons (ih (Fin.tail p)) (adjacent_walkStep (p 0) _)

/-- The pointwise sampled-height bound implied by the actual path, before any
expectation or sum interchange. -/
lemma abs_V_walkPosition (D : StationaryModel) {n : ℕ} (p : Fin n → Fin 4) :
    |V D (walkPosition p)| ≤ (n : ℝ) ^ 2 := by
  have h := abs_V_sub_le_sq_of_simpleWalkPath D (walkPositionPath p)
  simpa using h

lemma abs_walkExpected_of_bound {v : Lattice → ℝ} (n : ℕ)
    (hv : ∀ p : Fin n → Fin 4, |v (walkPosition p)| ≤ (n : ℝ) ^ 2) :
    |walkExpected v n| ≤ (n : ℝ) ^ 2 := by
  rw [walkExpected, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) _)]
  have hsum : |∑ p : Fin n → Fin 4, v (walkPosition p)| ≤
      ∑ _p : Fin n → Fin 4, (n : ℝ) ^ 2 := by
    calc
      |∑ p : Fin n → Fin 4, v (walkPosition p)| ≤
          ∑ p : Fin n → Fin 4, |v (walkPosition p)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum (fun p _ => hv p)
  calc
    (1 / 4 : ℝ) ^ n * |∑ p : Fin n → Fin 4, v (walkPosition p)| ≤
        (1 / 4 : ℝ) ^ n * ∑ _p : Fin n → Fin 4, (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum (pow_nonneg (by norm_num) _)
    _ = (n : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num only [Nat.cast_pow, Nat.cast_ofNat]
      calc
        (1 / 4 : ℝ) ^ n * ((4 : ℝ) ^ n * (n : ℝ) ^ 2) =
            (((1 / 4 : ℝ) * 4) ^ n) * (n : ℝ) ^ 2 := by rw [mul_pow]; ring
        _ = _ := by norm_num

/-- The geometric series is absolutely summable for the genuine sampled height
second moment, not for an asymptotic substitute. -/
theorem summable_geometric_walkExpected_V (D : StationaryModel) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n => r ^ n * walkExpected (V D) n) := by
  apply summable_geometric_mul_of_sq_bound hr0 hr1
  intro n
  exact abs_walkExpected_of_bound n (fun p => abs_V_walkPosition D p)

lemma walkExpected_add (v w : Lattice → ℝ) (n : ℕ) :
    walkExpected (fun z => v z + w z) n = walkExpected v n + walkExpected w n := by
  simp only [walkExpected, Finset.sum_add_distrib, mul_add]

lemma walkExpected_const_mul (c : ℝ) (v : Lattice → ℝ) (n : ℕ) :
    walkExpected (fun z => c * v z) n = c * walkExpected v n := by
  simp only [walkExpected, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

lemma walkExpected_sum {ι : Type*} [Fintype ι] (v : ι → Lattice → ℝ) (n : ℕ) :
    walkExpected (fun z => ∑ i, v i z) n = ∑ i, walkExpected (v i) n := by
  simp only [walkExpected, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma walkExpected_latticeAverage (D : StationaryModel) (n : ℕ) :
    walkExpected (ReversibleHeight.latticeAverage (V D)) n = (1 / 4 : ℝ) * ∑ j : Axis,
      (walkExpected (fun z => V D (z + step j)) n +
       walkExpected (fun z => V D (z - step j)) n) := by
  unfold ReversibleHeight.latticeAverage
  rw [walkExpected_const_mul, walkExpected_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact walkExpected_add _ _ n

lemma walkExpected_succ_eq_latticeAverage (D : StationaryModel) (n : ℕ) :
    walkExpected (V D) (n + 1) = walkExpected (ReversibleHeight.latticeAverage (V D)) n := by
  rw [walkExpected_latticeAverage, walkExpected_succ_expand]
  have hp (j : Axis) (z : Lattice) : step j + z = z + step j := add_comm _ _
  have hm (j : Axis) (z : Lattice) : -step j + z = z - step j := by abel
  simp_rw [hp, hm]

lemma re_inner_walkTranslateAverage (D : StationaryModel) (j : Axis) (n : ℕ) :
    re ⟪b D j, walkTranslateAverage D n (b D j)⟫_ℂ =
      (1 / 4 : ℝ) ^ n * ∑ p : Fin n → Fin 4,
        re ⟪b D j, D.translateL (walkPosition p) (b D j)⟫_ℂ := by
  rw [walkTranslateAverage, inner_smul_right]
  change re ((((1 / 4 : ℝ) ^ n : ℝ) : ℂ) *
    (innerSL ℂ (b D j)) (∑ p : Fin n → Fin 4,
      D.translateL (walkPosition p) (b D j))) = _
  rw [map_sum]
  have hreal (z : ℂ) : re (((((1 / 4 : ℝ) ^ n : ℝ) : ℂ)) * z) =
      (1 / 4 : ℝ) ^ n * re z := RCLike.re_ofReal_mul _ _
  rw [hreal]
  congr 1
  change Complex.reCLM (∑ p : Fin n → Fin 4,
    ⟪b D j, D.translateL (walkPosition p) (b D j)⟫_ℂ) = _
  rw [map_sum]
  simp only [RCLike.re_eq_complex_re, Complex.reCLM_apply]

/-- The exact finite-time second-difference covariance identity for the two
original height increments, evaluated on the actual simple-walk paths. -/
theorem sum_re_inner_simpleWalkOperator_pow_b (D : StationaryModel) (n : ℕ) :
    (∑ j : Axis, re ⟪b D j, (simpleWalkOperator D ^ n) (b D j)⟫_ℂ) =
      2 * (walkExpected (V D) (n + 1) - walkExpected (V D) n) := by
  rw [walkExpected_succ_eq_latticeAverage]
  calc
    (∑ j : Axis, re ⟪b D j, (simpleWalkOperator D ^ n) (b D j)⟫_ℂ) =
        ∑ j : Axis, (1 / 4 : ℝ) ^ n * ∑ p : Fin n → Fin 4,
          re ⟪b D j, D.translateL (walkPosition p) (b D j)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [simpleWalkOperator_pow_apply, re_inner_walkTranslateAverage]
    _ = ∑ p : Fin n → Fin 4, (1 / 4 : ℝ) ^ n *
        ∑ j : Axis, re ⟪b D j, D.translateL (walkPosition p) (b D j)⟫_ℂ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ p : Fin n → Fin 4, (1 / 4 : ℝ) ^ n *
        (2 * (ReversibleHeight.latticeAverage (V D) (walkPosition p) -
          V D (walkPosition p))) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [sum_re_inner_b_translate]
    _ = 2 * (walkExpected (ReversibleHeight.latticeAverage (V D)) n -
      walkExpected (V D) n) := by
      simp only [walkExpected, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      ring

/-- Probability mass at time `n` for the geometric clock used by the
resolvent series. -/
noncomputable def geometricTimeWeight (lambda : ℝ) (n : ℕ) : ℝ :=
  (1 - geometricRatio lambda) * geometricRatio lambda ^ n

lemma one_sub_geometricRatio_pos {lambda : ℝ} (hlambda : 0 < lambda) :
    0 < 1 - geometricRatio lambda := sub_pos.mpr (geometricRatio_lt_one hlambda)

lemma geometricTimeWeight_nonneg {lambda : ℝ} (hlambda : 0 < lambda) (n : ℕ) :
    0 ≤ geometricTimeWeight lambda n := by
  exact mul_nonneg (one_sub_geometricRatio_pos hlambda).le
    (pow_nonneg (geometricRatio_pos hlambda).le n)

lemma geometricTimeWeight_eq_lambda_ratio {lambda : ℝ}
    (hlambda : 0 < lambda) (n : ℕ) :
    geometricTimeWeight lambda n =
      (lambda / (lambda + 2)) * geometricRatio lambda ^ n := by
  rw [geometricTimeWeight, one_sub_geometricRatio hlambda]

/-- The explicit geometric clock has unit total mass. -/
theorem tsum_geometricTimeWeight {lambda : ℝ} (hlambda : 0 < lambda) :
    ∑' n, geometricTimeWeight lambda n = 1 := by
  have hr0 : 0 ≤ geometricRatio lambda := (geometricRatio_pos hlambda).le
  have hr1 : geometricRatio lambda < 1 := geometricRatio_lt_one hlambda
  unfold geometricTimeWeight
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  field_simp [ne_of_gt (one_sub_geometricRatio_pos hlambda)]

lemma geometric_walkExpected_eq_tsum_weight (D : StationaryModel)
    {lambda : ℝ} (_hlambda : 0 < lambda) :
    (1 - geometricRatio lambda) *
        ∑' n, geometricRatio lambda ^ n * walkExpected (V D) n =
      ∑' n, geometricTimeWeight lambda n * walkExpected (V D) n := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [geometricTimeWeight]
  ring

/-- **Appendix B's geometric-time reversible identity, on the original
`StationaryModel.phi`.**  The two source signs and both translated corrections
are the physical ones. -/
theorem sum_phi_hMinusEnergy_eq_geometric_walkExpected_sub_corrections
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) :
    (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) =
      (1 - geometricRatio lambda) *
          ∑' n, geometricRatio lambda ^ n * walkExpected (V D) n -
        (1 / 4 : ℝ) *
          (D.dissipativeSkewPair.hMinusEnergy hlambda
              (b D 1 - D.translateL (-step 0) (b D 1)) +
           D.dissipativeSkewPair.hMinusEnergy hlambda
              (b D 0 - D.translateL (-step 1) (b D 0))) := by
  have hp0 : D.phi 0 = ((1 / 2 : ℝ) : ℂ) •
      (b D 1 + D.translateL (-step 0) (b D 1)) := by
    simpa only [one_div, Complex.ofReal_inv, Complex.ofReal_one,
      Complex.ofReal_ofNat] using phi_zero_eq_b D
  have hp1 : D.phi 1 = -(((1 / 2 : ℝ) : ℂ) •
      (b D 0 + D.translateL (-step 1) (b D 0))) := by
    simpa only [one_div, Complex.ofReal_inv, Complex.ofReal_one,
      Complex.ofReal_ofNat] using phi_one_eq_b D
  have hsource := sum_phi_hMinusEnergy_eq_sources_sub_corrections
    D hlambda (b D) hp0 hp1
  have hbase := sum_hMinusEnergy_eq_geometric_walkMoment D hlambda (b D)
    (walkExpected (V D))
    (fun n => abs_walkExpected_of_bound n (fun p => abs_V_walkPosition D p))
    (by rw [walkExpected_zero, V_zero]) (fun n => by
      rw [← simpleWalkOperator_eq_resolventLatticeAverage D]
      exact sum_re_inner_simpleWalkOperator_pow_b D n)
  rw [Fin.sum_univ_two] at hbase
  calc
    (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) =
        (D.dissipativeSkewPair.hMinusEnergy hlambda (b D 0) +
          D.dissipativeSkewPair.hMinusEnergy hlambda (b D 1)) - _ := hsource
    _ = _ := by rw [hbase]

/-- The same identity with the geometric-time expectation written directly as
an expected value against the explicit law of `N_lambda`. -/
theorem sum_phi_hMinusEnergy_eq_geometricTimeWeight_sub_corrections
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) :
    (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) =
      (∑' n, geometricTimeWeight lambda n * walkExpected (V D) n) -
        (1 / 4 : ℝ) *
          (D.dissipativeSkewPair.hMinusEnergy hlambda
              (b D 1 - D.translateL (-step 0) (b D 1)) +
           D.dissipativeSkewPair.hMinusEnergy hlambda
              (b D 0 - D.translateL (-step 1) (b D 0))) := by
  rw [← geometric_walkExpected_eq_tsum_weight D hlambda]
  exact sum_phi_hMinusEnergy_eq_geometric_walkExpected_sub_corrections D hlambda

lemma norm_b (D : StationaryModel) (j : Axis) : ‖b D j‖ = 1 := by
  have hs := norm_sq_b D j
  have hn := norm_nonneg (b D j)
  nlinarith

/-- The subtracted expression, including its factor `1/4`, lies in `[0,1]`. -/
theorem physical_correction_mem_unit_interval_actual (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    (1 / 4 : ℝ) *
      (D.dissipativeSkewPair.hMinusEnergy hlambda
          (b D 1 - D.translateL (-step 0) (b D 1)) +
       D.dissipativeSkewPair.hMinusEnergy hlambda
          (b D 0 - D.translateL (-step 1) (b D 0))) ∈ Set.Icc (0 : ℝ) 1 := by
  exact physical_correction_mem_unit_interval D hlambda (b D) (norm_b D 0) (norm_b D 1)

end

end SquareIce.Analysis.ReversibleGeometricTime
