import SquareIce.Analysis.PlanarCurrentCrossing
import SquareIce.Analysis.PlanarCorrectorComparison
import SquareIce.Analysis.PlanarJumpSummability
import SquareIce.Analysis.PlanarBracketQuenched

/-! # The quenched maximum of the corrected compensated walk

We truncate the corrected increments at the spatial scale. Before any
larger jump, we bound the discrepancy of the compensated sums by the
terminal bracket divided by the truncation level. We then apply the
exponential inequality on the doubled cell.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

open Filter MeasureTheory Set
open scoped NNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning QuenchedJ1
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

section Truncation

variable (U : ℕ → Rect) (n : ℕ) (R : ℝ) (P : Datum2) (b : ℝ)

private def smallIncrement (x : ℝ) : ℝ := if |x| ≤ b then x else 0

private theorem smallIncrement_error {b : ℝ} (hb : 0 < b) (x : ℝ) :
    |x - smallIncrement b x| ≤ x ^ 2 / b := by
  unfold smallIncrement
  split
  · rw [sub_self, abs_zero]
    positivity
  · rename_i h
    rw [sub_zero, le_div_iff₀ hb]
    exact (mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg x)).trans_eq
      (by rw [← sq, sq_abs])

private def truncatedGradient (i : Axis) (a : Environment × GridOffset (doubleCell (U n))) : ℝ :=
  smallIncrement b (augmentedLocalEdgeValue (planarAugmentedFaceField R) (U n)
    (fun g => localGradient (U n) 1 one_pos g P) i (phaseOffsetMap (U n) a) 0)

private theorem projection_translate {w a} (h : commonProjection U n w = phaseOffsetMap (U n) a)
    (x : Lattice) :
    commonProjection U n (commonTranslate U x w) =
      phaseOffsetMap (U n) (jointTranslate (doubleCell (U n)) x a) := by
  rw [commonProjection_translate, phaseOffsetMap_translate, h]

private theorem truncated_signed_jump {w a} (h : commonProjection U n w = phaseOffsetMap (U n) a)
    (c : Choice) :
    qfbSignedJump (truncatedGradient U n R P b) a c =
      smallIncrement b (commonSignedJump U (commonGradient U n R P) w c) := by
  rcases c with ⟨i, d⟩
  cases d <;> simp [commonSignedJump, qfbSignedJump, qfbCurrentTranslate, truncatedGradient,
    commonGradient, h, projection_translate U n h, smallIncrement]
  split <;> simp

private theorem truncated_rates {b : ℝ} (hb : 0 < b) {w a}
    (h : commonProjection U n w = phaseOffsetMap (U n) a) :
    let V := truncatedGradient U n R P b
    let Q := commonBracketDensity U n R P w
    |commonJumpDrift U (commonGradient U n R P) w -
      qfbForwardCompensator (doubleCell (U n)) V a| ≤ Q / b ∧
      qfbForwardBracketDensity (doubleCell (U n)) V a ≤ Q := by
  intro V Q
  have hd := qfbSignedJump_weightedMean V a
  have hv := qfbSignedJump_weightedSecondMoment V a
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div] at hd hv
  have ha : w.1.1 = a.1 := congrArg (fun u => u.1.1) h
  unfold Q
  rw [← (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp hd,
    ← (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp hv,
    ← commonSignedJump_sq_sum, commonJumpDrift, ha, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (currentRate_nonneg ..),
      truncated_signed_jump U n R P b h, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (smallIncrement_error hb _) (currentRate_nonneg ..)
  · apply Finset.sum_le_sum
    intro c _
    rw [truncated_signed_jump U n R P b h]
    apply mul_le_mul_of_nonneg_left _ (currentRate_nonneg ..)
    unfold smallIncrement
    split <;> simp [sq_nonneg]

private theorem truncated_occupation {b : ℝ} (hb : 0 < b) {w a}
    (h : commonProjection U n w = phaseOffsetMap (U n) a) (t : ℝ) (z : QuenchedSpace) :
    let W := doubleCell (U n)
    let V := truncatedGradient U n R P b
    let Q := commonOccupation U (commonBracketDensity U n R P) w 0 t z
    |commonOccupation U (commonJumpDrift U (commonGradient U n R P)) w 0 t z -
      qfbCurrentOccupation W (qfbForwardCompensator W V) a 0 t z| ≤ Q / b ∧
      qfbCurrentOccupation W (qfbForwardBracketDensity W V) a 0 t z ≤ Q := by
  intro W V Q
  let X (k : ℕ) := commonTranslate U (walkState 0 z.2 k) w
  let Y (k : ℕ) := jointTranslate W (walkState 0 z.2 k) a
  let N (u : ℝ) := (realizedJumpClock z.1).count u
  let ν := volume.restrict (Ioc 0 t)
  let D := commonJumpDrift U (commonGradient U n R P)
  let B := commonBracketDensity U n R P
  let d := qfbForwardCompensator W V
  let v := qfbForwardBracketDensity W V
  have hi (F : ℕ → ℝ) : Integrable (fun u => F (N u)) ν :=
    (realizedJumpClock z.1).integrableOn_Ioc_subordinate F
  have hr (u : ℝ) := truncated_rates U n R P hb (projection_translate U n h (walkState 0 z.2 (N u)))
  constructor
  · change |(∫ u, (D ∘ X) (N u) ∂ν) - ∫ u, (d ∘ Y) (N u) ∂ν| ≤ (∫ u, B (X (N u)) ∂ν) / b
    rw [← integral_sub (hi (D ∘ X)) (hi (d ∘ Y)), ← integral_div]
    exact abs_integral_le_integral_abs.trans (integral_mono
      ((hi (D ∘ X)).sub (hi (d ∘ Y))).abs ((hi (B ∘ X)).div_const b) (fun u => (hr u).1))
  · exact integral_mono (hi (v ∘ Y)) (hi (B ∘ X)) fun u => (hr u).2

end Truncation

section Maximum

variable (U : ℕ → Rect) (n : ℕ) (R s : ℝ) (w : CommonEnvironment U)

private theorem small_jumps {b T t : ℝ} (hb : 0 < b) {a}
    (h : commonProjection U n w = phaseOffsetMap (U n) a) (i : Axis)
    (z : QuenchedSpace) (ht : t ≤ T) (hj : commonMaxJumpSquare U n R s T (w,z) ≤ b ^ 2) :
    commonJumpSum U (commonGradient U n R (jumpDatum s i)) w 0 t z =
      qfbSignedJumpSum (doubleCell (U n)) (truncatedGradient U n R (jumpDatum s i) b) a 0
        ((realizedJumpClock z.1).count t) z.2 := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le
    ((realizedJumpClock z.1).monotone_count ht))
  have hmax : commonJumpSquare U n R s k (w,z) ≤ commonMaxJumpSquare U n R s T (w,z) := by
    rw [← Real.coe_toNNReal _ (commonJumpSquare_nonneg U n R s k (w,z))]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j =>
      Real.toNNReal (commonJumpSquare U n R s j (w,z))) hk')
  rw [tiledSkeletonState, truncated_signed_jump U n R _ b
    (projection_translate U n h (walkState 0 z.2 k))]
  refine (if_pos ?_).symm
  rw [← sq_le_sq₀ (abs_nonneg _) hb.le, sq_abs]
  exact (Finset.single_le_sum (f := fun j => commonSignedJump U
    (commonGradient U n R (jumpDatum s j)) (commonStepState U 0 k (w,z)) (z.2 k) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hmax.trans hj)



/-- On paths with terminal bracket at most $v b^2$ and jumps of norm
at most $b$, we control the entire compensated coordinate up to $T$. -/
theorem common_compensated_exponential_le (ho : Odd (U n).m) (ho' : Odd (U n).n)
    {b : ℝ} (hb : 0 < b) (i : Axis) (T v J : ℝ) :
    let P := jumpDatum s i
    let M := commonCompensatedSum U (commonGradient U n R P) w 0
    let Q := commonOccupation U (commonBracketDensity U n R P) w 0
    (independentQuenchedLaw w.1.1 0).real {z | (∃ t ∈ Icc 0 T, (2*v+J+1)*b < |M t z|) ∧
      Q T z ≤ v * b ^ 2 ∧ commonMaxJumpSquare U n R s T (w,z) ≤ b ^ 2} ≤
      2 * Real.exp (-J) := by
  intro P M Q
  obtain ⟨a, ha⟩ := phaseOffsetMap_surjective (U n) ho ho' (commonProjection U n w)
  let W := doubleCell (U n)
  let V := truncatedGradient U n R P b
  have hV (j y) : |b⁻¹ * V j y| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hb), inv_mul_le_iff₀ hb, mul_one]
    unfold V truncatedGradient smallIncrement
    split
    · assumption
    · rw [abs_zero]
      exact hb.le
  have hex := forward_current_exponential_le W V a 0 (T := T)
    (x := (v+J+1)*b) (v := v*b^2) (inv_pos.mpr hb) hV
  have hw : a.1 = w.1.1 := congrArg (fun u => u.1.1) ha
  rw [hw, show 1 - b⁻¹ * ((v+J+1)*b) + (b⁻¹)^2 * (v*b^2) = -J by field_simp; ring] at hex
  refine (measureReal_mono ?_).trans hex
  rintro z ⟨⟨t, ht, hM⟩, hQ, hj⟩
  refine ⟨⟨t, ht, ?_⟩, (truncated_occupation U n R P hb ha.symm T z).2.trans hQ⟩
  have he : |M t z - qfbForwardResidual W V a 0 t z| ≤ v * b := by
    have hq : Q t z ≤ v * b ^ 2 :=
      (monotone_commonOccupation U (commonBracketDensity_nonneg U n R P) w z ht.2).trans hQ
    unfold M commonCompensatedSum qfbForwardResidual
    rw [small_jumps U n R s w hb ha.symm i z ht.2 hj, sub_sub_sub_cancel_left, abs_sub_comm]
    refine (truncated_occupation U n R P hb ha.symm t z).1.trans ?_
    exact (div_le_iff₀ hb).mpr (hq.trans_eq (by ring))
  linarith only [hM, he, abs_sub_abs_le_abs_sub (M t z) (qfbForwardResidual W V a 0 t z)]


/-- We separate the large jumps and the two large terminal brackets
before estimating the maximum over the full time interval. -/
theorem common_compensated_maximum_le (ho : Odd (U n).m) (ho' : Odd (U n).n)
    {b v J : ℝ} (hb : 0 < b) (hv : 0 < v) (hJ : 0 < J) (T : ℝ) :
    let μ := independentQuenchedLaw w.1.1 0
    let Q (i : Axis) (z : QuenchedSpace) :=
      commonOccupation U (commonBracketDensity U n R (jumpDatum s i)) w 0 T z / b ^ 2
    μ.real {z | ∃ t ∈ Icc 0 T, 2*(2*v+J+1)*b ≤ ‖commonVectorCompensatedSum U n R s w t z‖} ≤
      μ.real {z | 1 ≤ commonMaxJumpSquare U n R s T (w,z) / b ^ 2} +
      μ.real {z | v < Q 0 z} + μ.real {z | v < Q 1 z} + 4 * Real.exp (-J) := by
  intro μ Q
  let M (i : Axis) := commonCompensatedSum U (commonGradient U n R (jumpDatum s i)) w 0
  let A := {z | 1 ≤ commonMaxJumpSquare U n R s T (w,z) / b ^ 2}
  let B (i : Axis) := {z | v < Q i z}
  let C (i : Axis) := {z | (∃ t ∈ Icc 0 T, (2*v+J+1)*b < |M i t z|) ∧
    commonOccupation U (commonBracketDensity U n R (jumpDatum s i)) w 0 T z ≤ v * b ^ 2 ∧
      commonMaxJumpSquare U n R s T (w,z) ≤ b ^ 2}
  have hB := (measureReal_union_le (μ := μ) (A ∪ B 0) (B 1)).trans
    (add_le_add (measureReal_union_le A (B 0)) le_rfl)
  have hC (i) : μ.real (C i) ≤ 2 * Real.exp (-J) :=
    common_compensated_exponential_le U n R s w ho ho' hb i T v J
  have hC' := (measureReal_union_le (μ := μ) (C 0) (C 1)).trans
    ((add_le_add (hC 0) (hC 1)).trans_eq (show _ = 4 * Real.exp (-J) by ring))
  refine (measureReal_mono (s₂ := (A ∪ B 0 ∪ B 1) ∪ (C 0 ∪ C 1)) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add hB hC'))
  rintro z ⟨t, ht, hM⟩
  by_cases h : z ∈ A ∪ B 0 ∪ B 1
  · exact Or.inl h
  have hj : commonMaxJumpSquare U n R s T (w,z) ≤ b ^ 2 := by
    have h' : commonMaxJumpSquare U n R s T (w,z) / b ^ 2 < 1 :=
      lt_of_not_ge fun hz => h (Or.inl (Or.inl hz))
    exact (div_lt_one (by positivity)).mp h' |>.le
  have he (i) (hi : z ∉ B i) (hx : (2*v+J+1)*b < |M i t z|) : z ∈ C i :=
    ⟨⟨t, ht, hx⟩, (div_le_iff₀ (sq_pos_of_pos hb)).mp
      (show Q i z ≤ v from le_of_not_gt hi), hj⟩
  right
  by_cases h₀ : (2*v+J+1)*b < |M 0 t z|
  · exact Or.inl (he 0 (fun hz => h (Or.inl (Or.inr hz))) h₀)
  right
  apply he 1 (fun hz => h (Or.inr hz))
  by_contra! h₁
  have hsq := pow_le_pow_left₀ (by positivity) hM 2
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs] at hsq
  have hle := hsq.trans (add_le_add
    (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt h₀) 2)
    (pow_le_pow_left₀ (abs_nonneg _) h₁ 2))
  nlinarith only [hle, sq_pos_of_pos (show 0 < (2*v+J+1)*b by positivity)]

end Maximum

/-- For almost every common environment the corrected compensated
walks are bounded in quenched probability on every compact interval. -/
theorem ae_planar_compensated_maximum {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    {β C C₀ a K γ A δ : ℝ} {x : ℕ}
    (hC : 1 ≤ C) (hparam : PlanarOccupationParameters plane.model β x C C₀ a K)
    (hocc : PlanarOccupationEstimate plane.model x C₀ a γ)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hA : 100 < γ * (A - x))
    (hδ : 0 < δ) (hδa : δ < a) (hδ' : δ < 1 / 8) (T₀ : ℝ) :
    let D := plane.model
    let U := occupationCells D A
    let b (n : ℕ) := planarSpatialScale D T₀ (2 ^ n)
    ∀ᵐ w ∂commonLaw D U,
      let μ := independentQuenchedLaw w.1.1 0
      let M n := commonVectorCompensatedSum U n (occupationCutoff D x C₀ A n) (occupationScale D A n) w
      ∀ m : ℕ, 0 < m → ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop,
        μ.real {z | ∃ t ∈ Icc (0:ℝ) ((m:ℝ)*2^n), L*b n ≤ ‖M n t z‖} ≤ η := by
  intro D U b
  have hA₀ : 0 < A := by
    have ht := pos_of_mul_pos_right
      (show 0 < γ * (A - (x : ℝ)) by linarith only [hA]) hγ.le
    linarith only [ht, Nat.cast_nonneg (α := ℝ) x]
  filter_upwards [ae_planar_jump_limit_all plane S hS P hmix hC hparam
    hγ hγ₁ hA hδ hδa hδ' T₀, ae_summable_planar_brackets plane S hS P hmix hC hparam hocc
    hγ hγ₁ hA hδ hδa hδ' T₀] with w hj hq
  intro μ M m hm η hη
  let R := occupationCutoff D x C₀ A
  let s := occupationScale D A
  let T (n : ℕ) := (m:ℝ) * 2 ^ n
  let v := (m:ℝ) + 1
  let J := max 1 (-Real.log (η / 16))
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hv : 0 < v := by unfold v; positivity
  have hJ : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
  have he : Real.exp (-J) ≤ η / 16 :=
    (Real.exp_le_exp.mpr (show -J ≤ Real.log (η / 16) by
      linarith only [show -Real.log (η / 16) ≤ J from le_max_right _ _])).trans_eq
        (Real.exp_log (by positivity))
  let Q (n : ℕ) (i : Axis) (z : QuenchedSpace) :=
    commonOccupation U (commonBracketDensity U n (R n) (jumpDatum (s n) i)) w 0 (T n) z / b n ^ 2
  have hQ (i : Axis) : Summable fun n => μ.real {z | v < Q n i z} := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_
      ((hq m 1 hm' one_pos).1 i.castSucc)
    intro n
    refine measureReal_mono ?_
    intro z hz
    refine ⟨m, ⟨hm'.le, le_rfl⟩, ?_⟩
    have hi : occupationDirection i.castSucc = EuclideanSpace.single i 1 := by
      fin_cases i <;> rfl
    have hi' : ‖occupationDirection i.castSucc‖ = 1 := by rw [hi]; norm_num
    rw [hi', one_pow, mul_one]
    apply lt_of_lt_of_le _ (le_abs_self _)
    rw [scaledPlanarBracket, hi, mul_comm ((2:ℝ)^n) (m:ℝ)]
    change 1 < Q n i z - (m:ℝ)
    exact (lt_sub_iff_add_lt.mpr (by rw [add_comm]; exact hz))
  refine ⟨2*(2*v+J+1), by positivity, ?_⟩
  have hη' : 0 < η / 4 := by positivity
  filter_upwards [eventually_one_le_planarSpatialScale plane S hS P hmix T₀ hA₀,
    (hj m hm).2.eventually (gt_mem_nhds hη'),
    (hQ 0).tendsto_atTop_zero.eventually (gt_mem_nhds hη'),
    (hQ 1).tendsto_atTop_zero.eventually (gt_mem_nhds hη')] with n hb hn hn₀ hn₁
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun _ => planarJumpMaximum_nonneg ..)) ((hj m hm).1 n) 1
  rw [one_mul] at hmark
  have ho := occupationSide_odd D A n
  refine (common_compensated_maximum_le U n (R n) (s n) w ho ho
    (show 0 < b n from zero_lt_one.trans_le hb) hv hJ (T n)).trans ?_
  exact (add_le_add (add_le_add (add_le_add (hmark.trans hn.le) hn₀.le) hn₁.le)
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))).trans_eq (by ring)

end
end SquareIce.FiniteCell.ShortInterval
