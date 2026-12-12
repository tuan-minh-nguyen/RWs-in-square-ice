import SquareIce.Analysis.PlanarJumpFourth
import SquareIce.Analysis.PlanarNormalization
import SquareIce.Probability.NormalizedMaximalSquaredJump

/-! # The fourth jump estimate and the quenched maximal jump limit

At the dyadic times of Proposition 6.13 we sum the fourth moments on
the common probability space. We then fix the initial augmented
environment and estimate the largest squared jump by Cauchy–Schwarz.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

open Filter MeasureTheory
open scoped ENNReal NNReal Topology ProbabilityTheory
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning CorrectedMaximalSquaredJump
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

section Maximum

variable (U : ℕ → Rect) (n : ℕ) (R s t : ℝ)

/-- The largest squared length, taken to be zero if there are no jumps. -/
def commonMaxJumpSquare (q : CommonEnvironment U × QuenchedSpace) : ℝ :=
  ↑((Finset.range ((realizedJumpClock q.2.1).count t)).sup fun k =>
    Real.toNNReal (commonJumpSquare U n R s k q))

theorem measurable_commonMaxJumpSquare (D : StationaryModel) :
    Measurable (commonMaxJumpSquare U n R s t) := by
  let f (q : CommonEnvironment U × QuenchedSpace) (l : ℕ) :=
    (Finset.range l).sup fun k => Real.toNNReal (commonJumpSquare U n R s k q)
  have hf : Measurable f := measurable_pi_lambda _ fun l =>
    measurable_finset_sup_nnreal _ _ fun k _ =>
      (measurable_commonJumpSquare U n R s D k).real_toNNReal
  exact measurable_subtype_coe.comp (measurable_nat_eval.comp
    (((measurable_jumpCount t).comp measurable_snd.fst).prodMk hf))

theorem commonMaxJumpSquare_sq_le (q : CommonEnvironment U × QuenchedSpace) :
    commonMaxJumpSquare U n R s t q ^ 2 ≤ commonFourthJumpSum U n R s t q := by
  by_cases h : (realizedJumpClock q.2.1).count t = 0
  · simp [commonMaxJumpSquare, commonFourthJumpSum, h]
  have hne := Finset.nonempty_range_iff.mpr h
  obtain ⟨k, hk, he⟩ := (Finset.range ((realizedJumpClock q.2.1).count t)).exists_mem_eq_sup
    hne (fun k => Real.toNNReal (commonJumpSquare U n R s k q))
  rw [commonMaxJumpSquare, he, Real.coe_toNNReal _ (commonJumpSquare_nonneg ..)]
  exact Finset.single_le_sum (f := fun j => commonJumpSquare U n R s j q ^ 2)
    (fun _ _ => sq_nonneg _) hk

end Maximum

section Dyadic

variable (D : StationaryModel) (x : ℕ) (C₀ A T₀ m : ℝ) (n : ℕ)

/-- Normalized fourth jump sum at the physical horizon $m2^n$. -/
def planarJumpFourth (q : CommonEnvironment (occupationCells D A) × QuenchedSpace) : ℝ :=
  commonFourthJumpSum (occupationCells D A) n (occupationCutoff D x C₀ A n)
    (occupationScale D A n) (m * 2 ^ n) q / planarSpatialScale D T₀ (2 ^ n) ^ 4

/-- Maximum of the squared jumps after division of the path by the spatial scale. -/
def planarJumpMaximum (q : CommonEnvironment (occupationCells D A) × QuenchedSpace) : ℝ :=
  commonMaxJumpSquare (occupationCells D A) n (occupationCutoff D x C₀ A n)
    (occupationScale D A n) (m * 2 ^ n) q / planarSpatialScale D T₀ (2 ^ n) ^ 2

theorem planarJumpFourth_nonneg (q : CommonEnvironment (occupationCells D A) × QuenchedSpace) :
    0 ≤ planarJumpFourth D x C₀ A T₀ m n q :=
  div_nonneg (commonFourthJumpSum_nonneg ..) (by positivity)

theorem planarJumpMaximum_nonneg (q : CommonEnvironment (occupationCells D A) × QuenchedSpace) :
    0 ≤ planarJumpMaximum D x C₀ A T₀ m n q :=
  div_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)

theorem planarJumpMaximum_sq_le (q : CommonEnvironment (occupationCells D A) × QuenchedSpace) :
    planarJumpMaximum D x C₀ A T₀ m n q ^ 2 ≤ planarJumpFourth D x C₀ A T₀ m n q := by
  rw [planarJumpMaximum, div_pow, ← pow_mul]
  exact div_le_div_of_nonneg_right (commonMaxJumpSquare_sq_le ..)
    (by positivity : 0 ≤ planarSpatialScale D T₀ (2 ^ n) ^ 4)

theorem integrable_planarJumpFourth (hm : 0 ≤ m) :
    Integrable (planarJumpFourth D x C₀ A T₀ m n) (commonQuenchedLaw D (occupationCells D A) 0) :=
  (integrable_commonFourthJumpSum _ _ _ _ D (by positivity : 0 ≤ m * 2 ^ n)).div_const _

end Dyadic

private lemma jump_scale_bound {T s b r C B m : ℝ} (hT : 0 < T) (hs : 1 ≤ s)
    (hC : 0 < C) (hB : 0 < B) (hm : 0 < m)
    (hr : r ^ 2 / T ≤ B * s ^ (-29 : ℝ)) (hb : T*s / b^2 ≤ 2) :
    16 * (m*T) * (C*r^2*s^8) / b^4 ≤ 64 * m * C * B * s ^ (-12 : ℝ) := by
  have hs₀ := zero_lt_one.trans_le hs
  have he : s ^ (-29 : ℝ) * s ^ (6 : ℕ) ≤ s ^ (-12 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs₀]
    exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  calc
    _ = 16*m*C * (T*s / b^2)^2 * (r^2/T) * s^6 := by
      by_cases hb' : b = 0
      · simp [hb']
      · field_simp
    _ ≤ 16*m*C * (2:ℝ)^2 * (B * s ^ (-29 : ℝ)) * s^6 := by
      gcongr
    _ = 64*m*C*B * (s ^ (-29 : ℝ) * s ^ (6 : ℕ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    {β C C₀ a K γ A δ m : ℝ} {x : ℕ}
    (hC : 1 ≤ C) (hparam : PlanarOccupationParameters plane.model β x C C₀ a K)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hA : 100 < γ * (A - x))
    (hδ : 0 < δ) (hδa : δ < a) (hδ' : δ < 1 / 8) (hm : 0 < m)

include S hS P hmix hC hparam hγ hγ₁ hA hδ hδa hδ' hm

/-- Estimate (qjump) for the actual corrected two-dimensional walk. -/
theorem summable_planar_fourth_jump (T₀ : ℝ) :
    let D := plane.model
    Summable (fun n => ∫ q, planarJumpFourth D x C₀ A T₀ m n q
      ∂commonQuenchedLaw D (occupationCells D A) 0) := by
  intro D
  obtain ⟨B, hB, hsc⟩ := hparam hγ hγ₁ hA hδ hδa hδ' hm
  have hA₀ : 0 < A := by
    have hp := pos_of_mul_pos_right
      (show 0 < γ * (A - (x : ℝ)) by linarith only [hA]) hγ.le
    linarith only [hp, Nat.cast_nonneg (α := ℝ) x]
  have hb := tendsto_planarSpatialScale_dyadic plane S hS P hmix T₀ hA₀
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_occupationScale_neg_twelve plane S hS P hmix hA₀).mul_left (64*m*C*B))
  filter_upwards [hsc, hb.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))] with n hn hnorm
  obtain ⟨hT, _, hs, _, _, hrT, _, _, _, _, _, R, hleast, _, _, _, _, _, _, hloc, _⟩ := hn
  have he : occupationCutoff D x C₀ A n = R := hleast.csInf_eq
  rw [Real.norm_of_nonneg (integral_nonneg (planarJumpFourth_nonneg D x C₀ A T₀ m n))]
  unfold planarJumpFourth
  rw [integral_div, he]
  apply le_trans (div_le_div_of_nonneg_right
    (integral_commonFourthJumpSum_le (occupationCells D A) n R _ D (occupationSide_pos D A n)
      rfl (by positivity : 0 ≤ m * 2 ^ n) hloc) (by positivity))
  exact jump_scale_bound (zero_lt_one.trans_le hT) hs (zero_lt_one.trans_le hC) hB hm hrT hnorm

/-- For almost every initial augmented environment the normalized maximum
has finite quenched expectation for every $n$, and its expectation goes to zero. -/
theorem ae_planar_jump_limit (T₀ : ℝ) :
    let D := plane.model
    ∀ᵐ b ∂commonLaw D (occupationCells D A),
      (∀ n, Integrable (fun z => planarJumpMaximum D x C₀ A T₀ m n (b,z))
        (independentQuenchedLaw b.1.1 0)) ∧
      Tendsto (fun n => ∫ z, planarJumpMaximum D x C₀ A T₀ m n (b,z)
        ∂independentQuenchedLaw b.1.1 0) atTop (𝓝 0) := by
  intro D
  let U := occupationCells D A
  let E := planarJumpFourth D x C₀ A T₀ m
  let M := planarJumpMaximum D x C₀ A T₀ m
  let ν := commonWalk U 0
  have hi (n : ℕ) : Integrable (E n) (commonLaw D U ⊗ₘ ν) :=
    integrable_planarJumpFourth D x C₀ A T₀ m n hm.le
  have hp (n : ℕ) := (Measure.integrable_compProd_iff (hi n).1).mp (hi n)
  have hnn (n) (q) : 0 ≤ E n q := planarJumpFourth_nonneg ..
  have hsum := summable_planar_fourth_jump plane S hS P hmix hC hparam hγ hγ₁ hA hδ hδa hδ' hm T₀
  let F (n : ℕ) (b : CommonEnvironment U) := ∫ z, E n (b,z) ∂ν b
  have hI (n) : Integrable (F n) (commonLaw D U) := by
    simpa only [F, Real.norm_of_nonneg (hnn _ _)] using (hp n).2
  have hF : Summable (fun n => ∫ b, F n b ∂commonLaw D U) :=
    hsum.congr fun n => Measure.integral_compProd (hi n)
  have ht := ae_tendsto_of_summable_integral_of_nonneg hI
    (fun n _ => integral_nonneg fun _ => hnn n _) hF
  filter_upwards [ht, ae_all_iff.mpr fun n => (hp n).1] with b hb hbi
  have hmM (n : ℕ) : Measurable (M n) :=
    (measurable_commonMaxJumpSquare _ _ _ _ _ D).div_const _
  have h (n : ℕ) := integrable_and_integral_le_sqrt_of_sq_le (ν b)
    ((hmM n).comp (measurable_const.prodMk measurable_id))
    (fun _ => planarJumpMaximum_nonneg ..) (hbi n) (fun _ => planarJumpMaximum_sq_le ..)
  rw [← commonWalk_apply U 0 b]
  refine ⟨fun n => (h n).1, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa only [Real.sqrt_zero] using hb.sqrt)
    (fun n => integral_nonneg fun _ => planarJumpMaximum_nonneg ..) (fun n => (h n).2)⟩

omit hm in
/-- We can choose the exceptional set independently of the positive
integer time horizon. -/
theorem ae_planar_jump_limit_all (T₀ : ℝ) :
    let D := plane.model
    ∀ᵐ b ∂commonLaw D (occupationCells D A), ∀ m : ℕ, 0 < m →
      (∀ n, Integrable (fun z => planarJumpMaximum D x C₀ A T₀ m n (b,z))
        (independentQuenchedLaw b.1.1 0)) ∧
      Tendsto (fun n => ∫ z, planarJumpMaximum D x C₀ A T₀ m n (b,z)
        ∂independentQuenchedLaw b.1.1 0) atTop (𝓝 0) := by
  intro D
  apply ae_all_iff.mpr
  intro m
  by_cases h : 0 < m
  · exact (ae_planar_jump_limit plane S hS P hmix hC hparam hγ hγ₁ hA hδ hδa hδ'
      (show 0 < (m : ℝ) by exact_mod_cast h) T₀).mono (fun _ hb _ => hb)
  · exact ae_of_all _ fun _ hc => (h hc).elim

end
end SquareIce.FiniteCell.ShortInterval
