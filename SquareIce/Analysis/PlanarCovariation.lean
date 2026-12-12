import SquareIce.Analysis.PlanarCompensatedPath
import SquareIce.Analysis.PlanarBracketQuenched
import SquareIce.Analysis.PlanarMartingalePath
import SquareIce.Probability.WhittCorrectedBrownianApplication

/-! # The normalized covariation integrals -/

set_option autoImplicit false
set_option maxHeartbeats 500000

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning QuenchedJ1
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable (D : StationaryModel) (x : ℕ) (C₀ A T₀ : ℝ)
    (w : CommonEnvironment (occupationCells D A))

/-- We recover the cross term by polarization. -/
def dyadicCovariation (n : ℕ) (i j : Axis) (t : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  let Z := scaledPlanarBracket D x C₀ A T₀ n t (w,z)
  if i = j then Z (Fin.castSucc i) else polarizedBracket Z

theorem continuous_dyadicCovariation (n : ℕ) (i j : Axis) (z : QuenchedSpace) :
    Continuous (fun t => dyadicCovariation D x C₀ A T₀ w n i j t z) := by
  have h (k : Fin 3) : Continuous (fun t : ℝ≥0 =>
      scaledPlanarBracket D x C₀ A T₀ n t (w,z) k) := by
    unfold scaledPlanarBracket
    apply Continuous.div_const
    exact (continuous_commonOccupation _ _ w 0 z).comp
      (show Continuous (fun t : ℝ≥0 => (2:ℝ)^n * t) by fun_prop)
  unfold dyadicCovariation
  by_cases he : i = j
  · simp only [if_pos he]
    exact h _
  · simp only [if_neg he]
    exact (((h 2).sub (h 0)).sub (h 1)).div_const _

theorem dyadicCovariation_zero (n : ℕ) (i j : Axis) (z : QuenchedSpace) :
    dyadicCovariation D x C₀ A T₀ w n i j 0 z = 0 := by
  simp [dyadicCovariation, polarizedBracket, scaledPlanarBracket, commonOccupation]

private lemma variation_difference {f g : ℝ≥0 → ℝ} (hf : Monotone f) (hg : Monotone g) :
    LocallyBoundedVariationOn (fun t => f t - g t) univ := by
  intro a b ha hb
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨(hf.monotoneOn univ).locallyBoundedVariationOn a b ha hb,
      (hg.monotoneOn univ).locallyBoundedVariationOn a b ha hb⟩) ?_
  refine iSup_le fun p => ?_
  refine le_trans ?_ (add_le_add
    (eVariationOn.sum_le (f := f) (n := p.1) p.2.2.1 p.2.2.2)
    (eVariationOn.sum_le (f := g) (n := p.1) p.2.2.1 p.2.2.2))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [edist_sub_left, edist_sub_right] using
    (edist_triangle (f (p.2.1 (i+1)) - g (p.2.1 (i+1)))
      (f (p.2.1 i) - g (p.2.1 (i+1))) (f (p.2.1 i) - g (p.2.1 i)))

theorem variation_dyadicCovariation (n : ℕ) (i j : Axis) (z : QuenchedSpace) :
    LocallyBoundedVariationOn (fun t => dyadicCovariation D x C₀ A T₀ w n i j t z) univ := by
  let F (k : Fin 3) (t : ℝ≥0) := scaledPlanarBracket D x C₀ A T₀ n t (w,z) k
  have hf (k) : Monotone (F k) := by
    intro u v huv
    exact div_le_div_of_nonneg_right
      (monotone_commonOccupation _ (commonBracketDensity_nonneg _ _ _ _) w z
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr huv) (by positivity)))
      (sq_nonneg _)
  by_cases he : i = j
  · simp only [dyadicCovariation, if_pos he]
    exact ((hf _).monotoneOn univ).locallyBoundedVariationOn
  · have h := variation_difference ((hf 2).div_const (by norm_num : (0:ℝ) ≤ 2))
      (((hf 0).add (hf 1)).div_const (by norm_num : (0:ℝ) ≤ 2))
    convert h using 1
    funext t
    simp only [dyadicCovariation, if_neg he, polarizedBracket, F]
    ring

theorem measurable_dyadicCovariation (n : ℕ) (i j : Axis) (t : ℝ≥0) :
    Measurable (dyadicCovariation D x C₀ A T₀ w n i j t) := by
  have h (k : Fin 3) : Measurable (fun z => scaledPlanarBracket D x C₀ A T₀ n t (w,z) k) :=
    (measurable_occupation_on_walk _ w _ _).div_const _
  unfold dyadicCovariation
  by_cases he : i = j
  · simp only [if_pos he]
    exact h _
  · simp only [if_neg he]
    exact (((h 2).sub (h 0)).sub (h 1)).div_const _

theorem dyadicCovariation_jump_condition :
    CorrectedBracketJumpCondition (dyadicCovariation D x C₀ A T₀ w)
      (independentQuenchedLaw w.1.1 0) := by
  have he (n : ℕ) (i j : Axis) (T : ℝ≥0) (z : QuenchedSpace) :
      realPathMaxJump (fun t => dyadicCovariation D x C₀ A T₀ w n i j t z) T = 0 := by
    let f := fun t => dyadicCovariation D x C₀ A T₀ w n i j t z
    have hc : Continuous f := continuous_dyadicCovariation D x C₀ A T₀ w n i j z
    have hl (t) : Function.leftLim f t = f t := hc.continuousAt.continuousWithinAt.leftLim_eq
    change realPathMaxJump f T = _
    simp only [realPathMaxJump, hl, sub_self, abs_zero]
    cases isEmpty_or_nonempty (Ioc (0:ℝ≥0) T) with
    | inl h => simp [Set.range_eq_empty, Real.sSup_empty]
    | inr h => simp
  constructor
  · intro n i j T
    simp_rw [he]
    exact integrable_const _
  · intro i j T _
    simp_rw [he, integral_zero]
    exact tendsto_const_nhds

private theorem distribution_of_constant_limit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} {c : ℝ}
    (hf : ∀ n, Measurable (f n)) (h : TendstoInMeasure μ f atTop (fun _ => c)) :
    TendstoInDistribution f atTop (fun _ : Unit => c) (fun _ => μ) (Measure.dirac ()) := by
  have hd := h.tendstoInDistribution fun n => (hf n).aemeasurable
  refine ⟨hd.forall_aemeasurable, aemeasurable_const, ?_⟩
  convert hd.tendsto using 2
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  simp [Measure.map_const]

open SquareIce.TorusLimit SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

/-- The matrix of occupation integrals converges in law to the deterministic
covariance at each time, with a common exceptional set for all times. -/
theorem ae_dyadicCovariation_convergence {Ω₀ : Type*} [MeasurableSpace Ω₀]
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
    ∀ᵐ a ∂commonLaw D (occupationCells D A),
      CorrectedBracketConvergence (dyadicCovariation D x C₀ A T₀ a)
        (independentQuenchedLaw a.1.1 0) := by
  intro D
  filter_upwards [ae_summable_planar_brackets plane S hS P hmix hC hparam hocc hγ hγ₁ hA
    hδ hδa hδ' T₀] with a ha
  intro i j t ht
  refine distribution_of_constant_limit (fun n =>
    measurable_dyadicCovariation D x C₀ A T₀ a n i j t) ?_
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have htp := NNReal.coe_pos.mpr ht
  obtain ⟨hd, hc⟩ := ha t (ε/2) htp (by positivity)
  by_cases h : i = j
  · have hi : ‖occupationDirection i.castSucc‖ ^ 2 = 1 := by
      fin_cases i
      · exact norm_sq_occupationDirection.1
      · exact norm_sq_occupationDirection.2.1
    refine squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_mono ?_) (hd i.castSucc).tendsto_atTop_zero
    intro z hz
    refine ⟨t, ⟨htp.le, le_rfl⟩, ?_⟩
    simp only [hi, mul_one]
    simp only [mem_ofPred_eq, dyadicCovariation, if_pos h, Real.norm_eq_abs] at hz
    exact (half_lt_self hε).trans_le hz
  · refine squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_mono ?_) hc.tendsto_atTop_zero
    intro z hz
    refine ⟨t, ⟨htp.le, le_rfl⟩, ?_⟩
    simp only [mem_ofPred_eq, dyadicCovariation, if_neg h, sub_zero, Real.norm_eq_abs] at hz
    exact (half_lt_self hε).trans_le hz

end
end SquareIce.FiniteCell.ShortInterval
