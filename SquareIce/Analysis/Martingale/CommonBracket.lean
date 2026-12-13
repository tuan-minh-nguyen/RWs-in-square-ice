import SquareIce.Analysis.Martingale.CommonDrift
import SquareIce.Analysis.Occupation.LocalBracket
import SquareIce.InfiniteVolume.NativeO3QmomResidualZ

/-! # The residual and bracket identities on the common extension -/

set_option autoImplicit false
set_option maxHeartbeats 250000

open MeasureTheory
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.FullPlaneWalk

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable (U : ℕ → Rect) (n : ℕ) (R : ℝ) (P : Datum2)

/-- The corrected forward increment of the coordinate in the first
component of the datum. -/
def commonGradient (i : Axis) (a : CommonEnvironment U) : ℝ :=
  augmentedLocalEdgeValue (planarAugmentedFaceField R) (U n)
    (fun g => localGradient (U n) 1 one_pos g P) i (commonProjection U n a) 0

theorem commonGradient_eq_potential (i : Axis) (a : CommonEnvironment U) :
    commonGradient U n R P i a = (WithLp.fst P).ofLp i +
      (commonPotential U n R P (commonTranslate U (step i) a) - commonPotential U n R P a) := by
  rw [commonPotential_translate]
  have h := tiledGradientData_eq_augmentedPotential
    (planarAugmentedFaceField R) (U n) P i (commonProjection U n a) 0
  rw [zero_add] at h
  exact h

theorem commonGradient_translate (i : Axis) (a : CommonEnvironment U) (x : Lattice) :
    commonGradient U n R P i (commonTranslate U x a) =
      tiledGradientData (U n) 1 one_pos P ((planarAugmentedFaceField R).toFun a.1) i (a.2 n) x := by
  unfold commonGradient
  rw [commonProjection_translate]
  have h := augmentedLocalEdgeValue_translate (planarAugmentedFaceField R)
    (U n) (fun g => localGradient (U n) 1 one_pos g P) i x x (commonProjection U n a)
  rw [sub_self] at h
  exact h

/-- The stationary current whose divergence occurs in the bracket. -/
def commonBracketCurrent (i : Axis) (a : CommonEnvironment U) : ℝ :=
  (arrow i a.1.1 0 : ℝ) * commonGradient U n R P i a ^ 2

theorem measurable_commonGradient (i : Axis) : Measurable (commonGradient U n R P i) :=
  (planar_edge_measurable_bounded R (U n) (fun g => localGradient (U n) 1 one_pos g P)
    i 0).1.comp (measurable_commonProjection U n)

theorem measurable_commonBracketCurrent (i : Axis) : Measurable (commonBracketCurrent U n R P i) :=
  (Int.cast_continuous.measurable.comp ((measurable_arrow i 0).comp
    measurable_fst.fst)).mul ((measurable_commonGradient U n R P i).pow_const 2)

theorem commonBracketCurrent_sq (i : Axis) (a : CommonEnvironment U) :
    commonBracketCurrent U n R P i a ^ 2 = commonGradient U n R P i a ^ 4 := by
  unfold commonBracketCurrent
  rcases arrow_pm i a.1.1 0 with h | h <;> rw [h] <;> push_cast <;> ring

theorem commonBracketCurrent_memLp (D : StationaryModel) (i : Axis) :
    MemLp (commonBracketCurrent U n R P i) 2 (commonLaw D U) := by
  obtain ⟨K, hK⟩ := (planar_edge_measurable_bounded R (U n)
    (fun g => localGradient (U n) 1 one_pos g P) i 0).2
  apply MemLp.of_bound (measurable_commonBracketCurrent U n R P i).aestronglyMeasurable (K ^ 2)
  filter_upwards with a
  have h : |commonGradient U n R P i a| ≤ K := hK _
  rw [Real.norm_eq_abs, commonBracketCurrent, abs_mul, abs_pow]
  rw [show |(arrow i a.1.1 0 : ℝ)| = 1 by
    rcases arrow_pm i a.1.1 0 with h | h <;> simp [h], one_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The two backward edges enter at the translated environment. -/
theorem common_qz {s : ℝ} (hs : 0 < s) (a : CommonEnvironment U) :
    let Z := commonResidual U n R P
    (∑ i : Axis, (Z i a ^ 2 + Z i (commonTranslate U (-step i) a) ^ 2)) ≤
      2 * s * commonDensity U n R P s true a := by
  intro Z
  unfold Z
  simp_rw [commonResidual_translate, ← zero_sub (step _)]
  exact augmented_residual_incident_sq_le (planarAugmentedFaceField R) (U n) P hs
    (commonProjection U n a) 0

/-- Rate-weighted square of the corrected jump of the original walk. -/
def commonBracketDensity (a : CommonEnvironment U) : ℝ :=
  let F := commonGradient U n R P
  ∑ i : Axis, (currentForwardRate a.1.1 0 i * F i a ^ 2 +
    currentBackwardRate a.1.1 0 i * F i (commonTranslate U (-step i) a) ^ 2)

/-- At a grid boundary we retain every weighted copy of the residual
gradient in the incident-edge sum. -/
def commonBracketError (a : CommonEnvironment U) : ℝ :=
  planarBracketError R (U n) P (commonProjection U n a) 0

/-- The bracket and its error on the common extension agree at each
translated environment with their lattice representatives. -/
theorem commonBracket_translate (a : CommonEnvironment U) (x : Lattice) :
    commonBracketDensity U n R P (commonTranslate U x a) =
      planarBracketDensity R (U n) P (commonProjection U n a) x ∧
    commonBracketError U n R P (commonTranslate U x a) =
      planarBracketError R (U n) P (commonProjection U n a) x := by
  have h := planar_bracket_translate R (U n) P x x (commonProjection U n a)
  rw [sub_self, ← commonProjection_translate] at h
  have he (b : CommonEnvironment U) : commonBracketDensity U n R P b =
      planarBracketDensity R (U n) P (commonProjection U n b) 0 := by
    simp only [commonBracketDensity, commonGradient_translate, planarBracketDensity, zero_sub]
    rfl
  exact ⟨(he _).trans h.1, h.2⟩

/-- We write the bracket with the same density and divergence as in
Proposition 6.13 and Lemma 6.14. -/
theorem common_qbrack {s : ℝ} (hs : 0 < s) (a : CommonEnvironment U) :
    let d := commonDensity U n R P s false a
    let g := commonDensity U n R P s true a
    commonBracketDensity U n R P a =
      d / 2 - commonDivergence U (commonBracketCurrent U n R P) a / 2 +
        commonBracketError U n R P a ∧
    |commonBracketError U n R P a| ≤ Real.sqrt (s * g * d / 2) := by
  intro d g
  obtain ⟨h, he⟩ := planar_qbrack R (U n) P hs (commonProjection U n a) 0
  refine ⟨?_, he⟩
  have ha (y : Lattice) (i : Axis) :
      arrow i (commonTranslate U y a).1.1 0 = arrow i a.1.1 y := by
    change arrow i (translate y a.1.1) 0 = _
    rw [arrow_translate, zero_add]
  simp only [commonBracketDensity, commonDivergence, commonBracketCurrent, commonGradient_translate,
    Fin.sum_univ_two, ha]
  simp only [planarBracketDensity, MinimizerDivergence.currentDivergenceData,
    Fin.sum_univ_two, zero_sub] at h
  exact h

open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.InfiniteVolume.NativeO3QmomFourth
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial

open SquareIce.InfiniteVolume.NativeO3QmomResidualZ

private theorem integral_common_edge_fourth (D : StationaryModel)
    (Φ : (Face (U n) → ℝ) → EdgeField (U n)) (i : Axis) :
    let g := fun a => augmentedLocalEdgeValue (planarAugmentedFaceField R) (U n) Φ i a 0
    (∫ a, g (commonProjection U n a) ^ 4 ∂commonLaw D U) =
      ∫ a, g a ^ 4 ∂(law D).prod (offsetLaw (U n)) := by
  intro g
  have hp := measurePreserving_commonProjection D U n
  have hm : Measurable g := (planar_edge_measurable_bounded R (U n) Φ i 0).1
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (hm.pow_const 4).aestronglyMeasurable]

/-- For the bracket current we retain the fourth-moment constant in
Proposition 6.12, with both directions included. -/
theorem integral_commonBracketCurrent_sq_sum_le (D : StationaryModel)
    {r : ℕ} (hr : 0 < r) (hU : U n = smallSquare r hr) {s C ε : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (h : PlanarLocalEstimates D hr R s C ε p) :
    let V := commonBracketCurrent U n R (pair p (s • p))
    (∫ a, V 0 a ^ 2 ∂commonLaw D U) + (∫ a, V 1 a ^ 2 ∂commonLaw D U) ≤
      C * (r : ℝ) ^ 2 * s ^ 8 := by
  intro V
  let Y := pair p (s • p)
  let G := planarAugmentedFaceField R
  let Φ := fun g => localGradient (U n) 1 one_pos g Y
  let Ψ := fun g => localResidual (U n) 1 one_pos g Y
  let B := fun g => fourthEnergy (U n) (Φ g) + fourthEnergy (U n) (Ψ g)
  let A := augmentedJointCellDataMapOfFiniteRange G (planarAugmentedFaceField_finite_range R) (U n) 0
  have he (i : Axis) :
      (∫ a, V i a ^ 2 ∂commonLaw D U) =
      ∫ a, augmentedLocalEdgeValue G (U n) Φ i a 0 ^ 4 ∂(law D).prod (offsetLaw (U n)) := by
    unfold V
    simp_rw [commonBracketCurrent_sq]
    exact integral_common_edge_fourth U n R D Φ i
  rw [he, he]
  refine (integral_augmentedLocalEdgeValue_fourth_sum_le D G
    (planarAugmentedFaceField_finite_range R) (U n) Φ 0).trans ?_
  calc
    _ ≤ ∫ a, B (augmentedCellFaceData G (U n) a 0) ∂(law D).prod (offsetLaw (U n)) := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => fourthEnergy_nonneg _ _))
        (A.integrable_comp B)
      exact ae_of_all _ (fun _ => le_add_of_nonneg_right (fourthEnergy_nonneg _ _))
    _ ≤ _ := by
      rw [planar_offset_mean_eq D R (U n) B]
      unfold B Φ Ψ
      rw [hU]
      exact h.2.1

/-- The two components of the weighted extension of $F-R_U$ satisfy
the fourth-moment estimate of Proposition 6.12 with a factor eight. -/
theorem integral_commonResidual_fourth_sum_le
    (D : StationaryModel) {r : ℕ} (hr : 0 < r) (hU : U n = smallSquare r hr)
    {s C ε : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (h : PlanarLocalEstimates D hr R s C ε p) :
    let Z := commonResidual U n R (pair p (s • p))
    (∫ a, Z 0 a ^ 4 ∂commonLaw D U) + (∫ a, Z 1 a ^ 4 ∂commonLaw D U) ≤
      8 * (C * (r : ℝ) ^ 2 * s ^ 8) := by
  intro Z
  let P := pair p (s • p)
  let G := planarAugmentedFaceField R
  let Φ := fun g => localDifference (U n) 1 one_pos g P
  let B := fun g => fourthEnergy (U n) (nativePrimalField (U n) g P) +
    fourthEnergy (U n) (nativeResidualField (U n) g P)
  have he (i : Axis) :
      (∫ a, Z i a ^ 4 ∂commonLaw D U) =
      ∫ a, augmentedLocalEdgeValue G (U n) Φ i a 0 ^ 4 ∂(law D).prod (offsetLaw (U n)) := by
    unfold Z commonResidual
    simp_rw [commonResidual_eq_edge]
    exact integral_common_edge_fourth U n R D Φ i
  rw [he, he]
  have hcell := integral_augmentedResidualZ_one_fourth_sum_le_cell D G
    (planarAugmentedFaceField_finite_range R) (U n) P 0
  simp_rw [← augmentedLocalEdgeValue_localDifference_eq_residualZ] at hcell
  refine hcell.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [planar_offset_mean_eq D R (U n) B]
  unfold B
  rw [hU]
  exact h.2.1

end
end SquareIce.FiniteCell.ShortInterval
