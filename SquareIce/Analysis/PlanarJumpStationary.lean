import SquareIce.Analysis.PlanarCommonStationary
import SquareIce.Probability.FullPlaneFourthJumpMoments

/-! # Stationarity before the jumps of the rate-two walk

We first fix the number of jumps, keeping the initial phase and every
grid offset on the common space. We then integrate over the independent
clock. We allow any nonnegative measurable observable.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable (D : StationaryModel) (U : ℕ → Rect) (start : Lattice)

/-- The augmented environment after the first $k$ steps of the walk. -/
def commonStepState (k : ℕ) (q : CommonEnvironment U × QuenchedSpace) : CommonEnvironment U :=
  commonTranslate U (walkState start q.2.2 k) q.1

theorem measurePreserving_commonStepState (k : ℕ) :
    MeasurePreserving (commonStepState U start k)
      (commonQuenchedLaw D U start) (commonLaw D U) := by
  have hX : Measurable (fun z : QuenchedSpace => walkState start z.2 k) :=
    (measurable_walkState start k).comp measurable_snd
  apply measurePreserving_commonState D U start hX
  apply stationary_arrows_of_integral D start hX
  intro F hf hb
  have hh : Measurable (fun q : Environment × Lattice => translate q.2 q.1) := by
    apply measurable_from_prod_countable_left
    exact measurable_translate
  have hi : Integrable (fun q : Environment × QuenchedSpace =>
      F (translate (walkState start q.2.2 k) q.1))
      (D.π ⊗ₘ QuenchedJ1.quenchedClockSkeletonKernel start) :=
    Integrable.of_bound (hf.comp (hh.comp
      (measurable_fst.prodMk (hX.comp measurable_snd)))).aestronglyMeasurable 1
      (ae_of_all _ fun _ => hb _)
  rw [Measure.integral_compProd hi, ← annealed_fullPlaneEnvironment_stationarity D start k hf hb]
  apply integral_congr_ae
  filter_upwards with ω
  rw [QuenchedJ1.quenchedClockSkeletonKernel_apply, independentQuenchedLaw]
  change (∫ z : QuenchedSpace, F (environmentSeen ω start z.2 k)
    ∂rateTwoGapLaw.prod (skeletonLaw ω start)) = _
  rw [integral_fun_snd (fun C => F (environmentSeen ω start C k)), probReal_univ, one_smul]

/-- We can integrate over a fresh clock while retaining the same
joint law of the environment and the sequence of choices. -/
private theorem integrate_clock {f : CommonEnvironment U × QuenchedSpace → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ q, f q ∂commonQuenchedLaw D U start =
      ∫⁻ g, ∫⁻ q, f (q.1, g, q.2.2) ∂commonQuenchedLaw D U start ∂rateTwoGapLaw := by
  have h : Measurable (fun x : RateTwoClockSpace × (CommonEnvironment U × QuenchedSpace) =>
      f (x.2.1, x.1, x.2.2.2)) :=
    hf.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd.snd))
  have hh : Measurable (fun q : CommonEnvironment U × QuenchedSpace =>
      ∫⁻ g, f (q.1, g, q.2.2) ∂rateTwoGapLaw) := h.lintegral_prod_left'
  erw [lintegral_lintegral_swap h.aemeasurable, commonQuenchedLaw,
    Measure.lintegral_compProd hf, Measure.lintegral_compProd hh]
  apply lintegral_congr
  intro a
  have ha : Measurable (fun z : QuenchedSpace => f (a, z)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [commonWalk_apply, independentQuenchedLaw, lintegral_prod_symm _ ha.aemeasurable]
  symm
  have hm : Measurable (fun C => ∫⁻ g, f (a, g, C) ∂rateTwoGapLaw) :=
    ha.lintegral_prod_left'
  exact measurePreserving_snd.lintegral_comp hm

theorem measurable_jumpCount (t : ℝ) :
    Measurable (fun g : RateTwoClockSpace => (realizedJumpClock g).count t) := by
  rw [show (fun g : RateTwoClockSpace => (realizedJumpClock g).count t) =
    (fun g => ClockBridge.realizedCount g (Real.toNNReal t)) from
      funext fun g => ClockBridge.realizedRealCount_eq_toNNReal g t]
  exact measurable_realizedCount (Real.toNNReal t)

private theorem lintegral_jumpCount {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ g, ((realizedJumpClock g).count t : ℝ≥0∞) ∂rateTwoGapLaw) =
      ENNReal.ofReal (2*t) := by
  have h : HasLaw (fun g => (realizedJumpClock g).count t)
      (poissonMeasure (clockRate t ht)) rateTwoGapLaw := by
    refine (hasLaw_realCount t ht).congr ?_
    filter_upwards [ClockBridge.ae_realCount_eq_realizedRealCount] with g hg
    exact (hg t).symm
  rw [← integral_nat_clock t ht, ofReal_integral_eq_lintegral_ofReal
    (integrable_nat_clock t ht) (ae_of_all _ fun k => Nat.cast_nonneg k), ← h.map_eq,
    lintegral_map (measurable_of_countable _) (measurable_jumpCount t)]
  simp

theorem measurable_sum_jumpCount {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [AddCommMonoid β] [MeasurableAdd₂ β] {N : α → ℕ} (hN : Measurable N)
    {f : ℕ → α → β} (hf : ∀ k, Measurable (f k)) :
    Measurable (fun q => ∑ k ∈ Finset.range (N q), f k q) := by
  have h : Measurable (fun x : α × ℕ => ∑ k ∈ Finset.range x.2, f k x.1) := by
    apply measurable_from_prod_countable_left
    intro n
    exact Finset.measurable_fun_sum (Finset.range n) (fun i _ => hf i)
  exact h.comp (measurable_id.prodMk hN)

/-- Exact annealed mean for a nonnegative field sampled immediately
before each jump in $(0,t]$. -/
theorem lintegral_commonStepState_sum {t : ℝ} (ht : 0 ≤ t)
    {Φ : CommonEnvironment U → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ q, ∑ k ∈ Finset.range ((realizedJumpClock q.2.1).count t),
      Φ (commonStepState U start k q) ∂commonQuenchedLaw D U start) =
      ENNReal.ofReal (2*t) * ∫⁻ a, Φ a ∂commonLaw D U := by
  have hk (k : ℕ) : Measurable (fun q => Φ (commonStepState U start k q)) :=
    hΦ.comp (measurePreserving_commonStepState D U start k).measurable
  have hN : Measurable (fun q : CommonEnvironment U × QuenchedSpace =>
      (realizedJumpClock q.2.1).count t) := (measurable_jumpCount t).comp measurable_snd.fst
  have hM : Measurable (fun g => ((realizedJumpClock g).count t : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (measurable_jumpCount t)
  rw [integrate_clock D U start (measurable_sum_jumpCount hN hk),
    ← lintegral_jumpCount ht, ← lintegral_mul_const _ hM]
  apply lintegral_congr
  intro g
  change (∫⁻ q, ∑ k ∈ Finset.range ((realizedJumpClock g).count t),
    Φ (commonStepState U start k q) ∂commonQuenchedLaw D U start) = _
  rw [lintegral_finsetSum _ (fun k _ => hk k)]
  simp only [fun k => (measurePreserving_commonStepState D U start k).lintegral_comp hΦ,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end
end SquareIce.FiniteCell.ShortInterval
