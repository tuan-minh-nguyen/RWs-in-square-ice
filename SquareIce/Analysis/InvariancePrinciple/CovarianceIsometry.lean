import SquareIce.Analysis.Martingale.JumpSum
import SquareIce.Analysis.InvariancePrinciple.CovarianceMoments

/-! # Annealed second moment of the corrected martingale -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter MeasureTheory Set
open scoped ENNReal Topology NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

variable (U : ℕ → Rect) (n : ℕ) (R : ℝ) (P : Datum2)

private def putOffset (a : Ω × GridOffset (U n)) : CommonEnvironment U :=
  (a.1, Function.update (fun i => (0 : GridOffset (U i))) n a.2)

private lemma measurable_putOffset : Measurable (putOffset U n) :=
  measurable_fst.prodMk ((measurable_of_finite (fun θ : GridOffset (U n) =>
    Function.update (fun i => (0 : GridOffset (U i))) n θ)).comp measurable_snd)

private lemma putOffset_right (a : Ω × GridOffset (U n)) :
    commonProjection U n (putOffset U n a) = a := by
  simp [commonProjection, putOffset]

/-- The cell gradient evaluated on the grid of twice the side lengths. -/
def doubledGradient (i : Axis) (a : Environment × GridOffset (doubleCell (U n))) : ℝ :=
  augmentedLocalEdgeValue (planarAugmentedFaceField R) (U n)
    (fun g => localGradient (U n) 1 one_pos g P) i (phaseOffsetMap (U n) a) 0

lemma measurable_bounded_doubledGradient :
    (∀ i, Measurable (doubledGradient U n R P i)) ∧
      ∃ B, ∀ i b, ‖doubledGradient U n R P i b‖ ≤ B := by
  let V := doubledGradient U n R P
  have hG (i : Axis) := planar_edge_measurable_bounded R (U n)
    (fun g => localGradient (U n) 1 one_pos g P) i 0
  have hm : ∀ i, Measurable (V i) := fun i => (hG i).1.comp (measurable_phaseOffsetMap (U n))
  obtain ⟨B₀, h₀⟩ := (hG 0).2
  obtain ⟨B₁, h₁⟩ := (hG 1).2
  have hb (i : Axis) (b) : ‖V i b‖ ≤ max B₀ B₁ := by
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact (h₀ _).trans (le_max_left _ _)
    · exact (h₁ _).trans (le_max_right _ _)
  exact ⟨hm, _, hb⟩

private lemma gradient_eq {a b} (h : commonProjection U n a = phaseOffsetMap (U n) b) (i : Axis) :
    commonGradient U n R P i a = doubledGradient U n R P i b := by
  rw [commonGradient, doubledGradient, h]

private lemma same_translation {a b} (h : commonProjection U n a = phaseOffsetMap (U n) b)
    (x : Lattice) :
    commonProjection U n (commonTranslate U x a) =
      phaseOffsetMap (U n) (jointTranslate (doubleCell (U n)) x b) := by
  rw [commonProjection_translate, phaseOffsetMap_translate, h]

lemma commonBracketDensity_eq_doubledGradient {a b} (h : commonProjection U n a = phaseOffsetMap (U n) b) :
    commonBracketDensity U n R P a =
      qfbForwardBracketDensity (doubleCell (U n)) (doubledGradient U n R P) b := by
  have ha : a.1.1 = b.1 := congrArg (fun u => u.1.1) h
  simp only [commonBracketDensity, qfbForwardBracketDensity, qfbCurrentTranslate, ha,
    gradient_eq U n R P h, gradient_eq U n R P (same_translation U n h _)]

lemma commonCompensatedSum_eq_doubledGradient {a b} (h : commonProjection U n a = phaseOffsetMap (U n) b)
    (t : ℝ) (z : QuenchedSpace) :
    commonCompensatedSum U (commonGradient U n R P) a 0 t z =
      qfbForwardResidual (doubleCell (U n)) (doubledGradient U n R P) b 0 t z := by
  have hd (x : Lattice) :
      commonJumpDrift U (commonGradient U n R P) (commonTranslate U x a) =
        qfbForwardCompensator (doubleCell (U n)) (doubledGradient U n R P)
          (jointTranslate (doubleCell (U n)) x b) := by
    have hx := same_translation U n h x
    have ha : (commonTranslate U x a).1.1 = (jointTranslate (doubleCell (U n)) x b).1 :=
      congrArg (fun u => u.1.1) hx
    rw [commonJumpDrift, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, currentRate, commonSignedJump, Bool.false_eq_true, ↓reduceIte,
      qfbCurrentTranslate, ha, gradient_eq U n R P hx,
      gradient_eq U n R P (same_translation U n hx (-step i))]
    ring
  unfold commonCompensatedSum qfbForwardResidual
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    have hx := same_translation U n h (walkState 0 z.2 k)
    generalize z.2 k = c
    rcases c with ⟨i,b'⟩
    cases b' <;> simp only [commonSignedJump, Bool.false_eq_true, ↓reduceIte, qfbSignedJump,
      qfbCurrentTranslate, tiledSkeletonState, gradient_eq U n R P hx,
      gradient_eq U n R P (same_translation U n hx (-step i))]
  · simp only [commonOccupation, qfbCurrentOccupation, tiledClockSkeletonState, tiledSkeletonState, hd]

private lemma sum_depends_on_projection {a a' : CommonEnvironment U}
    (h : commonProjection U n a = commonProjection U n a') (t : ℝ) (z : QuenchedSpace) :
    commonCompensatedSum U (commonGradient U n R P) a 0 t z =
      commonCompensatedSum U (commonGradient U n R P) a' 0 t z := by
  have ha : a.1 = a'.1 := congrArg (fun b : Ω × GridOffset (U n) => b.1) h
  have hg (i : Axis) (x : Lattice) :
      commonGradient U n R P i (commonTranslate U x a) =
      commonGradient U n R P i (commonTranslate U x a') := by
    rw [commonGradient, commonGradient, commonProjection_translate, commonProjection_translate, h]
  simp only [commonCompensatedSum, commonJumpSum, commonSignedJump, commonOccupation,
    commonJumpDrift, ← commonTranslate_add, hg]
  simp only [commonTranslate, ha]

private lemma transfer_integral {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {ξ : Measure γ}
    {f : α → γ} {g : β → γ} (hf : MeasurePreserving f μ ξ) (hg : MeasurePreserving g ν ξ)
    {F : γ → ℝ} (hF : Measurable F) :
    (Integrable (F ∘ f) μ ↔ Integrable (F ∘ g) ν) ∧
      (∫ a, F (f a) ∂μ) = ∫ b, F (g b) ∂ν := by
  refine ⟨(hf.integrable_comp hF.aestronglyMeasurable).trans
    (hg.integrable_comp hF.aestronglyMeasurable).symm, ?_⟩
  rw [← integral_map hf.measurable.aemeasurable hF.aestronglyMeasurable,
    ← integral_map hg.measurable.aemeasurable hF.aestronglyMeasurable, hf.map_eq, hg.map_eq]

/-- The expectation of the squared compensated jump sum is time times the
stationary mean of the bracket. We apply the annealed forward identity on
the doubled cell and then project to the common sequence of offsets. -/
theorem integral_commonCompensatedSum_sq (D : StationaryModel)
    (ho : Odd (U n).m) (ho' : Odd (U n).n) {t : ℝ} (ht : 0 ≤ t)
    (hM : Measurable (fun q : CommonEnvironment U × QuenchedSpace =>
      commonCompensatedSum U (commonGradient U n R P) q.1 0 t q.2)) :
    let M := fun q : CommonEnvironment U × QuenchedSpace =>
      commonCompensatedSum U (commonGradient U n R P) q.1 0 t q.2
    Integrable (fun q => M q ^ 2) (commonQuenchedLaw D U 0) ∧
      (∫ q, M q ^ 2 ∂commonQuenchedLaw D U 0) =
        t * ∫ a, commonBracketDensity U n R P a ∂commonLaw D U := by
  intro M
  let W := doubleCell (U n)
  let V := doubledGradient U n R P
  have hπ := measurePreserving_phaseOffsetMap D (U n) ho ho'
  obtain ⟨hm, B, hb⟩ := measurable_bounded_doubledGradient U n R P
  let F (q : (Ω × GridOffset (U n)) × QuenchedSpace) :=
    M (putOffset U n q.1, q.2) ^ 2
  have hf : Measurable F := (hM.pow_const 2).comp
    (((measurable_putOffset U n).comp measurable_fst).prodMk measurable_snd)
  have h1 := transfer_integral (measurePreserving_commonProjectionPath D U n 0)
    (measurePreserving_phaseOffsetPath D (U n) ho ho' 0) hf
  have hc : F ∘ Prod.map (commonProjection U n) id = fun q => M q ^ 2 := by
    funext q
    exact congrArg (fun x : ℝ => x ^ 2)
      (sum_depends_on_projection U n R P (putOffset_right U n (commonProjection U n q.1)) t q.2)
  have hd : F ∘ Prod.map (phaseOffsetMap (U n)) id =
      fun q => qfbForwardResidual W V q.1 0 t q.2 ^ 2 := by
    funext q
    exact congrArg (fun x : ℝ => x ^ 2)
      (commonCompensatedSum_eq_doubledGradient U n R P (putOffset_right U n (phaseOffsetMap (U n) q.1)) t q.2)
  change (Integrable (F ∘ _) _ ↔ Integrable (F ∘ _) _) ∧
    (∫ a, (F ∘ Prod.map (commonProjection U n) id) a ∂commonQuenchedLaw D U 0) =
    ∫ b, (F ∘ Prod.map (phaseOffsetMap (U n)) id) b ∂tiledAugmentedQuenchedLaw D W 0 at h1
  rw [hc, hd] at h1
  refine ⟨h1.1.mpr (integrable_qfbForwardResidual_sq_compProd D V hm hb 0 ht), h1.2.trans ?_⟩
  have hE := norm_qfbForwardBracketDensity_le V hb
  have hcm : Measurable (fun a => (qfbForwardBracketDensity W V a : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_qfbForwardBracketDensity V hm)
  have hB (a) : ‖(qfbForwardBracketDensity W V a : ℂ)‖ ≤ 4 * B ^ 2 := by
    rw [Complex.norm_real]
    exact hE a
  rw [integral_qfbForwardResidual_sq_annealed D W V hm hb hE 0 ht,
    tiledAnnealedOccupation_eq D W _ hcm hB 0 t]
  let G := commonBracketDensity U n R P ∘ putOffset U n
  have hg : Measurable G := (measurable_bracket_density U n R P D).comp (measurable_putOffset U n)
  have h2 := (transfer_integral (measurePreserving_commonProjection D U n) hπ hg).2
  have he (a) : G (commonProjection U n a) = commonBracketDensity U n R P a := by
    simp only [G, Function.comp_apply, commonBracketDensity, commonGradient,
      commonProjection_translate, putOffset_right]
    rfl
  have he' (b) : G (phaseOffsetMap (U n) b) = qfbForwardBracketDensity W V b :=
    commonBracketDensity_eq_doubledGradient U n R P (putOffset_right U n _)
  simp_rw [he, he'] at h2
  rw [h2]
  simp [W, RCLike.real_smul_eq_coe_mul, integral_complex_ofReal, Complex.mul_re]

end
end SquareIce.FiniteCell.ShortInterval
