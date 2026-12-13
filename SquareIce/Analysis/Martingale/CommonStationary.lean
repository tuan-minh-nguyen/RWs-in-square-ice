import SquareIce.Analysis.Martingale.CommonEnvironment
import SquareIce.Probability.TiledCorrectorForwardResidualAnnealed

/-! # The environment observed at a fixed time on the common extension

We first integrate over the walk on the arrow space. Conditional on the
arrows and the path, the change of phase and each change of offset are
deterministic translations. They preserve the independent uniform laws.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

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

private def position (start : Lattice) (t : ℝ) (z : QuenchedSpace) : Lattice :=
  walkState start z.2 ((realizedJumpClock z.1).count t)

private theorem measurable_position (start : Lattice) (t : ℝ) :
    Measurable (position start t) := by
  have h : Measurable (fun z : QuenchedSpace => (realizedJumpClock z.1).count t) := by
    rw [show (fun z : QuenchedSpace => (realizedJumpClock z.1).count t) =
      (fun z => ClockBridge.realizedCount z.1 (Real.toNNReal t)) from
      funext fun z => ClockBridge.realizedRealCount_eq_toNNReal z.1 t]
    exact (measurable_realizedCount (Real.toNNReal t)).comp measurable_fst
  exact (measurable_subordinatedState start).comp (h.prodMk measurable_snd)

private theorem measurable_action {α : Type*} [MeasurableSpace α]
    {τ : Lattice → α → α} (h : ∀ z, Measurable (τ z)) :
    Measurable (fun q : α × Lattice => τ q.2 q.1) := by
  apply measurable_from_prod_countable_left
  exact h

private theorem integral_arrows_at_time (D : StationaryModel) (start : Lattice)
    {t : ℝ} (ht : 0 ≤ t) {F : Environment → ℂ} (hf : Measurable F)
    (hb : ∀ ω, ‖F ω‖ ≤ 1) :
    (∫ q, F (translate (position start t q.2) q.1)
      ∂(D.π ⊗ₘ QuenchedJ1.quenchedClockSkeletonKernel start)) = ∫ ω, F ω ∂D.π := by
  have h := (measurable_action measurable_translate).comp
    (measurable_fst.prodMk ((measurable_position start t).comp measurable_snd))
  have hi : Integrable (fun q : Environment × QuenchedSpace =>
      F (translate (position start t q.2) q.1))
      (D.π ⊗ₘ QuenchedJ1.quenchedClockSkeletonKernel start) :=
    Integrable.of_bound (hf.comp h).aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _)
  rw [Measure.integral_compProd hi, ← annealed_timeEnvironmentLaw_stationarity D start ht hf hb]
  apply integral_congr_ae
  filter_upwards with ω
  have hc := measurable_countSkeletonAt realCount t (measurable_realCount t)
  have he := measurable_subordinatedEnvironment ω start
  rw [QuenchedJ1.quenchedClockSkeletonKernel_apply, timeEnvironmentLaw,
    integral_map he.aemeasurable hf.aestronglyMeasurable,
    ← map_independentQuenchedLaw_realCountSkeletonAt ω start t ht,
    integral_map (f := fun q => F (environmentSeen ω start q.2 q.1)) hc.aemeasurable
      (hf.comp he).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw ω start] with z hz
  simp only [position, countSkeletonAt, environmentSeen, realCount,
    ClockBridge.canonicalCount_eq_realizedCount_of_good _ hz]
  rw [← ClockBridge.realizedRealCount_eq_toNNReal]
  rfl

/-- Identification of the stationary arrow law by bounded test functions. -/
theorem stationary_arrows_of_integral (D : StationaryModel) (start : Lattice)
    {X : QuenchedSpace → Lattice} (hX : Measurable X)
    (h : ∀ {F : Environment → ℂ}, Measurable F → (∀ ω, ‖F ω‖ ≤ 1) →
      (∫ q, F (translate (X q.2) q.1)
        ∂(D.π ⊗ₘ QuenchedJ1.quenchedClockSkeletonKernel start)) = ∫ ω, F ω ∂D.π) :
    MeasurePreserving (fun q : Environment × QuenchedSpace => translate (X q.2) q.1)
      (D.π ⊗ₘ QuenchedJ1.quenchedClockSkeletonKernel start) D.π := by
  let Y (q : Environment × QuenchedSpace) := translate (X q.2) q.1
  let μ := D.π ⊗ₘ QuenchedJ1.quenchedClockSkeletonKernel start
  have hy : Measurable Y := (measurable_action measurable_translate).comp
    (measurable_fst.prodMk (hX.comp measurable_snd))
  refine ⟨hy, ?_⟩
  change μ.map Y = _
  have : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map hy.aemeasurable
  ext S hS
  let f : Environment → ℝ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  have hb (ω : Environment) : ‖(f ω : ℂ)‖ ≤ 1 := by
    by_cases hw : ω ∈ S <;> simp [f, hw]
  have h := h (Complex.measurable_ofReal.comp hf) hb
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (μ.map Y).real S = D.π.real S
  rw [← integral_indicator_one hS, ← integral_indicator_one hS]
  change (∫ x, f x ∂μ.map Y) = ∫ x, f x ∂D.π
  rw [integral_map hy.aemeasurable hf.aestronglyMeasurable]
  simpa only [Function.comp_apply, integral_complex_ofReal, Complex.ofReal_re] using congrArg Complex.re h

private theorem stationary_product {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ : Kernel α QuenchedSpace} {κ' : Kernel (α × β) QuenchedSpace}
    [IsMarkovKernel κ] [IsMarkovKernel κ'] (hk : ∀ a b, κ' (a, b) = κ a)
    {Y : α × QuenchedSpace → α} (hy : MeasurePreserving Y (μ ⊗ₘ κ) μ)
    {τ : Lattice → β → β} (hτ : ∀ x, MeasurePreserving (τ x) ν ν)
    {X : QuenchedSpace → Lattice} (hX : Measurable X) :
    MeasurePreserving (fun q : (α × β) × QuenchedSpace =>
      (Y (q.1.1, q.2), τ (X q.2) q.1.2)) ((μ.prod ν) ⊗ₘ κ') (μ.prod ν) := by
  let W (q : (α × β) × QuenchedSpace) := (Y (q.1.1, q.2), τ (X q.2) q.1.2)
  have hw : Measurable W :=
    (hy.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      ((measurable_action (fun x => (hτ x).measurable)).comp
        (measurable_fst.snd.prodMk (hX.comp measurable_snd)))
  refine ⟨hw, Measure.ext_of_lintegral _ ?_⟩
  intro F hF
  have hi : Measurable (fun q => F (W q)) := hF.comp hw
  have hg : Measurable (fun a => ∫⁻ b, F (a, b) ∂ν) := hF.lintegral_prod_right'
  erw [lintegral_map hF hw, Measure.lintegral_compProd hi,
    lintegral_prod _ (hi.lintegral_kernel_prod_right' (κ := κ')).aemeasurable,
    lintegral_prod F hF.aemeasurable, ← hy.lintegral_comp hg, Measure.lintegral_compProd (hg.comp hy.measurable)]
  apply lintegral_congr
  intro a
  simp_rw [hk]
  have hinner : Measurable (fun p : β × QuenchedSpace => F (W ((a, p.1), p.2))) :=
    hi.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  erw [lintegral_lintegral_swap hinner.aemeasurable]
  apply lintegral_congr
  intro z
  have hm : Measurable (fun b : β => F (Y (a, z), b)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact (hτ (X z)).lintegral_comp hm

/-- The independent uniform phase and offsets retain their joint law
under translation by any measurable walk position at which the arrow
law is stationary. -/
theorem measurePreserving_commonState (D : StationaryModel) (U : ℕ → Rect)
    (start : Lattice) {X : QuenchedSpace → Lattice} (hX : Measurable X)
    (h : MeasurePreserving (fun q : Environment × QuenchedSpace => translate (X q.2) q.1)
      (D.π ⊗ₘ QuenchedJ1.quenchedClockSkeletonKernel start) D.π) :
    MeasurePreserving (fun q : CommonEnvironment U × QuenchedSpace => commonTranslate U (X q.2) q.1)
      (commonQuenchedLaw D U start) (commonLaw D U) := by
  let κ : Kernel Ω QuenchedSpace :=
    (QuenchedJ1.quenchedClockSkeletonKernel start).comap Prod.fst measurable_fst
  have hκ : IsMarkovKernel κ := by unfold κ; infer_instance
  have hphase : MeasurePreserving
      (fun q : Ω × QuenchedSpace => augTranslate (X q.2) q.1)
      (law D ⊗ₘ κ) (law D) :=
    stationary_product (κ' := κ) (fun _ _ => rfl) h
      (τ := fun x σ => phaseIncrement x + σ)
      (fun x => measurePreserving_phaseAdd (phaseIncrement x)) hX
  exact stationary_product (κ' := commonWalk U start) (fun _ _ => rfl) hphase
    (τ := fun x θ n => θ n - offsetCast (U n) x) (measurePreserving_commonOffsets U) hX

/-- The full augmented environment observed by the walk at time $t$. -/
def commonTimeState (U : ℕ → Rect) (start : Lattice) (t : ℝ)
    (q : CommonEnvironment U × QuenchedSpace) : CommonEnvironment U :=
  commonTranslate U (walkState start q.2.2 ((realizedJumpClock q.2.1).count t)) q.1

/-- At each fixed nonnegative time we recover the product of the stationary
arrow law, the uniform phase law and the independent uniform offset laws. -/
theorem measurePreserving_commonTimeState (D : StationaryModel) (U : ℕ → Rect)
    (start : Lattice) {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (commonTimeState U start t)
      (commonQuenchedLaw D U start) (commonLaw D U) := by
  exact measurePreserving_commonState D U start (measurable_position start t)
    (stationary_arrows_of_integral D start (measurable_position start t)
      (integral_arrows_at_time D start ht))

end
end SquareIce.FiniteCell.ShortInterval
