import SquareIce.Analysis.PlanarCurrentCommon
import SquareIce.Analysis.PlanarCurrentTruncation

/-! # Maximal estimate for the corrected drift at a fixed scale -/

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

/-- We apply the exponential inequality after truncating the sum of the
residual and the current of Lemma 6.14 on the same offset. -/
theorem common_clipped_divergence_probability (D : StationaryModel) (U : ℕ → Rect) (n : ℕ)
    (ho : Odd (U n).m) (ho' : Odd (U n).n) (R : ℝ) (P : Datum2)
    {T b x v : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) (hx : 0 < x) (hv : 0 < v) :
    let W := clippedCommonCurrent U b (commonResidual U n R P + commonDriftCurrent U n R P)
    (commonQuenchedLaw D U 0).real {q | (∃ t ∈ Icc 0 T,
      x < |commonOccupation U (commonDivergence U W) q.1 0 t q.2|) ∧
      commonOccupation U (commonCurrentEnergy U W) q.1 0 T q.2 ≤ v} ≤
      16384 * Real.exp (-(x ^ 2 / (16384 * (v + b * x)))) := by
  intro W
  let G := fun g => localDifference (U n) 1 one_pos g P
  let F (i : Axis) (a : Ω × GridOffset (U n)) := Occupation.clip b
    (augmentedLocalEdgeValue (planarAugmentedFaceField R) (U n) G i a 0 +
      planarDriftCurrent R (U n) P i a)
  have hm (i) : Measurable (F i) := Occupation.measurable_clip b
    ((planar_edge_measurable_bounded R (U n) G i 0).1.add
      (measurable_planarDriftCurrent D R (U n) P i))
  have hW : (fun i => F i ∘ commonProjection U n) = W := by
    funext i a
    exact congrArg (fun z => Occupation.clip b (z + commonDriftCurrent U n R P i a))
      (commonResidual_eq_edge U n R P i a 0).symm
  rw [← hW]
  exact common_qfreed D U n ho ho' F hm hT hb (fun _ _ => Occupation.abs_clip_le hb _) hx hv

/-- We split the time integral on the original path before taking the
maximum. All three terms involve the same clock and the same offsets. -/
private lemma split_drift_occupation (U : ℕ → Rect) (n : ℕ) (R s b : ℝ) (i : Axis)
    (q : CommonEnvironment U × QuenchedSpace) (t : ℝ) :
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
    let P := pair p (s • p)
    let V := commonResidual U n R P + commonDriftCurrent U n R P
    let W := clippedCommonCurrent U b V
    let H (a) := commonDrift U i a + commonGenerator U (commonPotential U n R P) a
    let I (f : CommonEnvironment U → ℝ) := commonOccupation U f q.1 0 t q.2
    (-2) * I H = I (commonOmittedForcing U R p.ofLp) +
      I (commonDivergence U (V - W)) + I (commonDivergence U W) := by
  intro p P V W H I
  let Y (u : ℝ) := commonTimeState U 0 u q
  let ν := volume.restrict (Ioc 0 t)
  let v := commonOmittedForcing U R p.ofLp
  let d := commonDivergence U (V - W)
  let e := commonDivergence U W
  have hi (f : CommonEnvironment U → ℝ) : Integrable (fun u => f (Y u)) ν :=
    (realizedJumpClock q.2.1).integrableOn_Ioc_subordinate
      (fun k => f (commonTranslate U (walkState 0 q.2.2 k) q.1))
  have he (a) : commonDivergence U V a = d a + e a := by
    unfold d e commonDivergence
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.sub_apply]
    ring
  have hij : Integrable (fun u => v (Y u) + d (Y u)) ν := (hi v).add (hi d)
  change -2 * (∫ u, H (Y u) ∂ν) =
    (∫ u, v (Y u) ∂ν) + (∫ u, d (Y u) ∂ν) + (∫ u, e (Y u) ∂ν)
  rw [← integral_const_mul, ← integral_add (hi v) (hi d), ← integral_add hij (hi e)]
  apply integral_congr_ae
  filter_upwards with u
  change -2 * H (Y u) = v (Y u) + d (Y u) + e (Y u)
  rw [add_assoc, ← he]
  exact common_drift_decomposition U n R s i _

/-- The five probabilities correspond to the omitted scalar forcing,
the removed current, the difference density, the second moment of the
correction and the exponential estimate for the truncated current. -/
theorem common_drift_max_probability (D : StationaryModel) (U : ℕ → Rect) (n : ℕ)
    (ho : Odd (U n).m) (ho' : Odd (U n).n) (R : ℝ) (i : Axis)
    {s T b x y L : ℝ} (hs : 0 < s) (hT : 0 ≤ T) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hL : 0 ≤ L) :
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
    let P := pair p (s • p)
    let Z := commonResidual U n R P
    let c := commonDriftCurrent U n R P
    let Z₄ := (∫ a, Z 0 a ^ 4 ∂commonLaw D U) + (∫ a, Z 1 a ^ 4 ∂commonLaw D U)
    let C₂ := ∫ a, ∑ j, c j a ^ 2 ∂commonLaw D U
    let H (a) := commonDrift U i a + commonGenerator U (commonPotential U n R P) a
    let v := commonOmittedForcing U R p.ofLp
    let g := commonDensity U n R P s true
    let μ := commonQuenchedLaw D U 0
    μ.real {q | ∃ t ∈ Icc 0 T, 3*x < |commonOccupation U H q.1 0 t q.2|} ≤
      μ.real {q | ∃ t ∈ Icc 0 T, x < |commonOccupation U v q.1 0 t q.2|} +
      (2*T) * (8 * Z₄ / b ^ 3 + 2 * C₂ / b) / x +
      μ.real {q | L < commonOccupation U g q.1 0 T q.2} + 4 * T * C₂ / y +
      16384 * Real.exp (-(x ^ 2 / (16384 * (4 * s * L + y + b * x)))) := by
  intro p P Z c Z₄ C₂ H v g μ
  let V := Z + c
  let W := clippedCommonCurrent U b V
  let d := commonDivergence U (V - W)
  let e := commonDivergence U W
  let A (f : CommonEnvironment U → ℝ) := {q : CommonEnvironment U × QuenchedSpace |
    ∃ t ∈ Icc 0 T, x < |commonOccupation U f q.1 0 t q.2|}
  let B := {q : CommonEnvironment U × QuenchedSpace |
    4 * s * L + y < commonOccupation U (commonCurrentEnergy U W) q.1 0 T q.2}
  have hd := common_truncation_probability D U n R P hT hb hx
  have hB := common_clipped_energy_probability D U n R P hs hT hb.le hy L
  have he := common_clipped_divergence_probability D U n ho ho' R P hT hb.le hx
    (by positivity : 0 < 4 * s * L + y)
  rw [add_assoc (μ.real (A v) + _) (μ.real _) (4 * T * C₂ / y)]
  have hsum := (measureReal_union_le (μ := μ) (A v) (A d)).trans (add_le_add le_rfl hd)
  have hsum' := (measureReal_union_le (μ := μ) (A v ∪ A d) B).trans (add_le_add hsum hB)
  refine (measureReal_mono (s₂ := A v ∪ A d ∪ B ∪ (A e ∩ Bᶜ)) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add hsum' ?_))
  · rintro q ⟨t, ht, h⟩
    by_cases hq : q ∈ B
    · exact Or.inl (Or.inr hq)
    by_cases hv : q ∈ A v
    · exact Or.inl (Or.inl (Or.inl hv))
    by_cases hq' : q ∈ A d
    · exact Or.inl (Or.inl (Or.inr hq'))
    refine Or.inr ⟨⟨t, ht, ?_⟩, hq⟩
    let I (f : CommonEnvironment U → ℝ) := commonOccupation U f q.1 0 t q.2
    have hv' : |I v| ≤ x := le_of_not_gt (fun hh => hv ⟨t, ht, hh⟩)
    have hd' : |I d| ≤ x := le_of_not_gt (fun hh => hq' ⟨t, ht, hh⟩)
    have hI : -2 * I H = I v + I d + I e := split_drift_occupation U n R s b i q t
    change 3 * x < |I H| at h
    change x < |I e|
    have h₁ := abs_add_le (I v + I d) (I e)
    rw [← hI, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₁
    linarith only [hx, h, h₁, abs_add_le (I v) (I d), hv', hd']
  · refine (measureReal_mono ?_).trans he
    exact fun q hq => ⟨hq.1, le_of_not_gt hq.2⟩

end
end SquareIce.FiniteCell.ShortInterval
