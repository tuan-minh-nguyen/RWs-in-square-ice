import SquareIce.Analysis.PlanarCommonOccupation
import SquareIce.Analysis.PlanarCommonDrift
import SquareIce.Analysis.PlanarOccupationCurrent
import SquareIce.Analysis.PlanarOccupationMeasurable

/-! # Divergence estimates on the common sequence of grids -/

set_option autoImplicit false
set_option maxHeartbeats 950000

open MeasureTheory Set Filter
open scoped ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

theorem measurable_commonDivergence (D : StationaryModel) (U : ℕ → Rect)
    {F : Axis → CommonEnvironment U → ℝ} (hF : ∀ i, Measurable (F i)) :
    Measurable (commonDivergence U F) :=
  Finset.measurable_sum _ fun i _ =>
    ((hF i).comp (measurePreserving_commonTranslate D U _).measurable).sub (hF i)

variable (D : StationaryModel) (U : ℕ → Rect) (n : ℕ)
    (ho : Odd (U n).m) (ho' : Odd (U n).n) (V : Axis → Ω × GridOffset (U n) → ℝ)
    (hm : ∀ i, Measurable (V i)) (hb : ∀ i, ∃ K, ∀ a, |V i a| ≤ K)

include ho ho' hm hb

theorem common_divergence_second_moment {u : ℝ} (hu : 0 ≤ u) :
    let F := fun i => V i ∘ commonProjection U n
    (∫⁻ q, ENNReal.ofReal (commonOccupation U (commonDivergence U F) q.1 0 u q.2 ^ 2)
      ∂commonQuenchedLaw D U 0) ≤
      ENNReal.ofReal (8 * u * ∫ a, ∑ i, F i a ^ 2 ∂commonLaw D U) := by
  intro F
  let W := doubleCell (U n)
  let X := fun i => V i ∘ phaseOffsetMap (U n)
  let G (a : Ω × GridOffset (U n)) :=
    ∑ i : Axis, (V i (augmentedJointTranslate (U n) (-step i) a) - V i a)
  let I (q : (Ω × GridOffset (U n)) × QuenchedSpace) :=
    ∫ v, G (augmentedJointTranslate (U n)
      (walkState 0 q.2.2 ((realizedJumpClock q.2.1).count v)) q.1) ∂volume.restrict (Ioc 0 u)
  have hI : Measurable I := by
    let L := fun _ : ℕ => U n
    let ι (a : Ω × GridOffset (U n)) : CommonEnvironment L := (a.1, fun _ => a.2)
    have hι : Measurable ι :=
      measurable_fst.prodMk (measurable_pi_lambda _ (fun _ => measurable_snd))
    have hG : Measurable G := Finset.measurable_sum _ fun i _ =>
      ((hm i).comp (measurePreserving_augmentedCellJointTranslate D (U n) _).measurable).sub (hm i)
    exact (measurable_commonOccupation L (hG.comp (measurable_commonProjection L n)) 0 u).comp
      (hι.prodMap measurable_id)
  have hπ := measurePreserving_commonProjectionPath D U n 0
  have hρ := measurePreserving_phaseOffsetPath D (U n) ho ho' 0
  have hT : (∫⁻ q, ENNReal.ofReal (commonOccupation U (commonDivergence U F) q.1 0 u q.2 ^ 2)
      ∂commonQuenchedLaw D U 0) =
      ∫⁻ q, ENNReal.ofReal (Occupation.pathIntegral (qfbCurrentDivergence W X) u q ^ 2)
        ∂tiledAugmentedQuenchedLaw D W 0 := by
    have h := (hπ.lintegral_comp (hI.pow_const 2).ennreal_ofReal).trans
      (hρ.lintegral_comp (hI.pow_const 2).ennreal_ofReal).symm
    have he : qfbCurrentDivergence W X = G ∘ phaseOffsetMap (U n) := by
      funext a
      simp only [W, X, G, qfbCurrentDivergence, qfbCurrentTranslate, Function.comp_apply,
        phaseOffsetMap_translate]
    rw [he]
    simp only [W, Occupation.pathIntegral, common_projection_occupation U n G]
    exact h
  have h₁ := measurePreserving_commonProjection D U n
  have h₂ := measurePreserving_phaseOffsetMap D (U n) ho ho'
  have hE : (∫ a, ∑ i, F i a ^ 2 ∂commonLaw D U) =
      ∫ a, qfbCurrentSquaredNorm X a ∂jointLaw D W := by
    have h : Measurable (fun a => ∑ i, V i a ^ 2) :=
      Finset.measurable_sum _ fun i _ => (hm i).pow_const 2
    exact (integral_map h₁.measurable.aemeasurable h.aestronglyMeasurable).symm.trans
      ((congrArg (fun ν => ∫ a, ∑ i, V i a ^ 2 ∂ν) (h₁.map_eq.trans h₂.map_eq.symm)).trans
        (integral_map h₂.measurable.aemeasurable h.aestronglyMeasurable))
  choose K hK using hb
  obtain ⟨B, hB⟩ := (finite_range K).bddAbove
  have hX (i a) : |X i a| ≤ B := (hK i _).trans (hB (mem_range_self i))
  obtain ⟨hi, hle⟩ := Occupation.divergence_second_moment D
    (fun i => (hm i).comp h₂.measurable) hX hu
  rw [hT, hE, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

theorem common_divergence_probability {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    let F := fun i => V i ∘ commonProjection U n
    (commonQuenchedLaw D U 0).real {q | t < |commonOccupation U (commonDivergence U F) q.1 0 u q.2|} ≤
      8 * u * ((∫ a, F 0 a ^ 2 ∂commonLaw D U) + (∫ a, F 1 a ^ 2 ∂commonLaw D U)) / t ^ 2 := by
  intro F
  let I (q : CommonEnvironment U × QuenchedSpace) :=
    commonOccupation U (commonDivergence U F) q.1 0 u q.2
  have hF (i) : Measurable (F i) := (hm i).comp (measurable_commonProjection U n)
  have hI : Measurable I := measurable_commonOccupation U (measurable_commonDivergence D U hF) 0 u
  have hi (i) : Integrable (fun a => F i a ^ 2) (commonLaw D U) := by
    obtain ⟨K, hK⟩ := hb i
    exact (MemLp.of_bound (hF i).aestronglyMeasurable K
      (ae_of_all _ fun _ => hK _)).integrable_sq
  have h := common_divergence_second_moment D U n ho ho' V hm hb hu
  change (∫⁻ q, ENNReal.ofReal (I q ^ 2) ∂commonQuenchedLaw D U 0) ≤
    ENNReal.ofReal (8 * u * ∫ a, ∑ i, F i a ^ 2 ∂commonLaw D U) at h
  have hB : 0 ≤ 8 * u * ∫ a, ∑ i, F i a ^ 2 ∂commonLaw D U :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h₁ := (mul_meas_ge_le_lintegral (μ := commonQuenchedLaw D U 0)
    (hI.pow_const 2).ennreal_ofReal (ENNReal.ofReal (t^2))).trans h
  have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hB,
    integral_finsetSum _ (fun i _ => hi i), Fin.sum_univ_two] at h₂
  rw [le_div_iff₀ (by positivity : 0 < t^2), mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)).trans h₂
  intro q hq
  exact ENNReal.ofReal_le_ofReal (by
    simpa using pow_le_pow_left₀ ht.le (le_of_lt (show t < |I q| from hq)) 2)

end
end SquareIce.FiniteCell.ShortInterval
