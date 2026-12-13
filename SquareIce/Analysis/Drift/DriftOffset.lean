import SquareIce.Analysis.Drift.DriftCurrent
import SquareIce.Analysis.MassiveResponse.MassiveCellMoments

/-! # Face averages of the current in Lemma 6.14 -/

set_option autoImplicit false
set_option maxHeartbeats 155000

open MeasureTheory Set Filter
open scoped ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance


private def localFace (U : Rect) (θ : GridOffset U) : Face U :=
  (localFaceCoordinate θ.1 0, localFaceCoordinate θ.2 0)

private def faceAtOffset (U : Rect) (X : FiniteRangeMap Ω (Face U → ℝ)) :
    FiniteRangeMap (Ω × GridOffset U) ℝ where
  toFun a := X.toFun (augTranslate (cellAnchor U a.2 0) a.1) (localFace U a.2)
  measurable_toFun := by
    apply measurable_from_prod_countable_left
    intro θ
    exact (measurable_pi_apply (localFace U θ)).comp
      (X.measurable_toFun.comp (augTranslateEquiv (cellAnchor U θ 0)).measurable)
  finite_range := by
    apply ((X.finite_range.prod (finite_univ (α := Face U))).image
      (fun p => p.1 p.2)).subset
    rintro _ ⟨a, rfl⟩
    exact ⟨(_, localFace U a.2), ⟨⟨_, rfl⟩, mem_univ _⟩, rfl⟩

private theorem sum_localFace (U : Rect) (g : Face U → ℝ) :
    (∑ θ : GridOffset U, g (localFace U θ)) = ∑ f : Face U, g f := by
  rw [← Equiv.sum_comp (Equiv.neg (GridOffset U)) (fun θ => g (localFace U θ)),
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_fin_cast]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_fin_cast]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ext <;> simp [localFace, localFaceCoordinate, localCoordinate, Nat.mod_eq_of_lt]

private theorem integral_faceAtOffset (D : StationaryModel) (U : Rect)
    (X : FiniteRangeMap Ω (Face U → ℝ)) :
    (∫ a, (faceAtOffset U X).toFun a ^ 2 ∂(law D).prod (offsetLaw U)) =
    ∫ b, (area U)⁻¹ * ∑ f, X.toFun b f ^ 2 ∂law D := by
  rw [integral_prod_symm _ ((faceAtOffset U X).integrable_comp (fun t => t^2)),
    integral_offset_eq_area_inv_sum, ← Fintype.sum_prod_type
      (fun θ : GridOffset U => ∫ b, (faceAtOffset U X).toFun (b, θ) ^ 2 ∂law D)]
  have he (θ : GridOffset U) :
      (∫ b, (faceAtOffset U X).toFun (b, θ) ^ 2 ∂law D) =
        ∫ b, X.toFun b (localFace U θ) ^ 2 ∂law D := by
    exact MeasurePreserving.integral_comp' (f := augTranslateEquiv (cellAnchor U θ 0))
      (measurePreserving_augTranslate D _) (fun b => X.toFun b (localFace U θ) ^ 2)
  simp_rw [he]
  rw [sum_localFace U (fun f => ∫ b, X.toFun b f ^ 2 ∂law D),
    integral_const_mul, integral_finsetSum]
  exact fun f _ => X.integrable_comp (fun t => t f ^ 2)

open SquareIce.ComponentBandBridge.RealRadiusCutoff (cellData)

def driftCellData (R : ℝ) (U : Rect) : FiniteRangeMap Ω (Face U → ℝ) :=
  cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0

private theorem driftCellData_translate (R : ℝ) (U : Rect) (a : Ω × GridOffset U) :
    (driftCellData R U).toFun (augTranslate (cellAnchor U a.2 0) a.1) =
    cellFaceData U a.2 0 ((planarAugmentedFaceField R).toFun a.1) := by
  funext f
  change (planarAugmentedFaceField R).toFun (augTranslate (cellAnchor U a.2 0) a.1)
    (0 + driftFacePoint f) = (planarAugmentedFaceField R).toFun a.1
      (cellAnchor U a.2 0 + driftFacePoint f)
  rw [AugmentedBoundedCovariantFaceField.covariant, zero_add, add_comm]


/-- The edge average in the direction of the gradient entering the current. -/
private def faceMean (U : Rect) (i : Axis) (F : EdgeField U) : Face U → ℝ :=
  if i = 0 then faceB U F else faceA U F

private def fullMean (i : Axis) (F : Axis → Lattice → ℝ) : Lattice → ℝ :=
  if i = 0 then fullFaceB F else fullFaceA F

private theorem faceMean_corrector (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (P : Datum2) (i : Axis) (a : Ω × GridOffset U) :
    let u := localPotential U 1 one_pos (cellFaceData U a.2 0 (G.toFun a.1)) P
    faceMean U i (dirichletGradient U u) (localFace U a.2) =
    fullMean i (forwardGradient (augmentedTiledPotentialValue G U 1 one_pos P a)) 0 := by
  intro u
  have ha := fullFaceA_tiledGradientData U 1 one_pos P (G.toFun a.1) a.2 0
  have hb := fullFaceB_tiledGradientData U 1 one_pos P (G.toFun a.1) a.2 0
  have he (j : Axis) (x : Lattice) :
      tiledGradientData U 1 one_pos P (G.toFun a.1) j a.2 x =
      (WithLp.fst P).ofLp j + forwardGradient (augmentedTiledPotentialValue G U 1 one_pos P a) j x :=
    tiledGradientData_eq_augmentedPotential G U P j a x
  have hg : cellGradientData U 1 one_pos P (G.toFun a.1) a.2 0 =
      datumConstant U (WithLp.fst P) + dirichletGradient U u := gradient_localPotential _ _ _ _ _
  simp only [hg, faceA_add, faceB_add, he, fullFaceA, fullFaceB] at ha hb
  have h₀ (f : Face U) : faceA U (datumConstant U (WithLp.fst P)) f = (WithLp.fst P).ofLp 0 := by
    change ((WithLp.fst P).ofLp 0 + (WithLp.fst P).ofLp 0) / 2 = _
    ring
  have h₁ (f : Face U) : faceB U (datumConstant U (WithLp.fst P)) f = (WithLp.fst P).ofLp 1 := by
    change ((WithLp.fst P).ofLp 1 + (WithLp.fst P).ofLp 1) / 2 = _
    ring
  rw [h₀] at ha
  rw [h₁] at hb
  simp only [Prod.fst_zero, Prod.snd_zero] at ha hb
  unfold faceMean fullMean localFace
  split
  · unfold fullFaceB
    linarith only [hb]
  · unfold fullFaceA
    linarith only [ha]

private def faceProduct (R : ℝ) (U : Rect) (P : Datum2) (i : Axis) :
    FiniteRangeMap Ω (Face U → ℝ) :=
  ((omittedCellMap R U).pair (driftCellData R U)).map (fun t f =>
    t.1 f * faceMean U i (dirichletGradient U (localPotential U 1 one_pos t.2 P)) f)

private theorem faceProduct_atOffset (R : ℝ) (U : Rect) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (z : Lattice) :
    (faceAtOffset U (faceProduct R U P i)).toFun (augmentedJointTranslate U z a) =
    centeredOmittedHeight R U a z *
      fullMean i (forwardGradient (augmentedTiledPotentialValue (planarAugmentedFaceField R)
        U 1 one_pos P a)) z := by
  let G := planarAugmentedFaceField R
  let A := augmentedJointTranslate U z a
  let v := cellAnchor U A.2 0
  let b := augTranslate v A.1
  have hv : v + driftFacePoint (localFace U A.2) = 0 := cellAnchor_add_localFaceCoordinate U A.2 0
  have hc : (omittedCellMap R U).toFun b (localFace U A.2) =
      centeredOmittedHeight R U a z := by
    change omittedHeight R (augTranslate v A.1) _ - omittedHeight R (augTranslate v A.1) 0 = _
    rw [omittedHeight_translate, omittedHeight_translate, add_comm _ v, hv, zero_add,
      sub_sub_sub_cancel_right]
    change centeredOmittedHeight R U (augmentedJointTranslate U z a) 0 = _
    simpa only [sub_self] using centeredOmittedHeight_translate R U a z z
  change (omittedCellMap R U).toFun b (localFace U A.2) *
    faceMean U i (dirichletGradient U (localPotential U 1 one_pos
      ((driftCellData R U).toFun (augTranslate (cellAnchor U A.2 0) A.1)) P)) (localFace U A.2) = _
  rw [hc, driftCellData_translate, faceMean_corrector]
  have ht (y : Lattice) :
      augmentedTiledPotentialValue G U 1 one_pos P A y =
        augmentedTiledPotentialValue G U 1 one_pos P a (y + z) := by
    simpa only [add_sub_cancel_right] using
      augmentedTiledPotentialValue_translate G U 1 one_pos P z (y + z) a
  change _ * fullMean i (forwardGradient (augmentedTiledPotentialValue G U 1 one_pos P A)) 0 =
    _ * fullMean i (forwardGradient (augmentedTiledPotentialValue G U 1 one_pos P a)) z
  unfold fullMean
  split <;> simp [fullFaceA, fullFaceB, forwardGradient, ht, add_comm, add_left_comm, add_assoc]



private def driftOffset (i : Axis) : Lattice := if i = 0 then -step 1 else -step 0

private theorem drift_atOffset (R : ℝ) (U : Rect) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) :
    let F := (faceAtOffset U (faceProduct R U P i)).toFun
    planarDriftCurrent R U P i a =
      (if i = 0 then (-1 : ℝ) else 1) * (F a + F (augmentedJointTranslate U (driftOffset i) a)) := by
  have h₀ : augmentedJointTranslate U 0 a = a := by
    simp [augmentedJointTranslate, offsetCast, ← Prod.zero_eq_mk]
  intro F
  have h := faceProduct_atOffset R U P i a 0
  rw [h₀] at h
  unfold F
  rw [h, faceProduct_atOffset]
  fin_cases i <;> norm_num [planarDriftCurrent, fullStreamData, fullMean, driftOffset]
  ring

theorem planarDriftCurrent_memLp (D : StationaryModel) (R : ℝ) (U : Rect)
    (P : Datum2) (i : Axis) (q : ℝ≥0∞) :
    MemLp (planarDriftCurrent R U P i) q ((law D).prod (offsetLaw U)) := by
  let F := faceAtOffset U (faceProduct R U P i)
  let Z := F.comp (augmentedJointTranslate U (driftOffset i))
    (measurePreserving_augmentedCellJointTranslate D U _).measurable
  rw [funext (drift_atOffset R U P i)]
  exact (F.pair Z).memLp_comp q (fun t => (if i = 0 then (-1 : ℝ) else 1) * (t.1 + t.2))

theorem measurable_planarDriftCurrent (D : StationaryModel) (R : ℝ) (U : Rect)
    (P : Datum2) (i : Axis) : Measurable (planarDriftCurrent R U P i) := by
  let F := faceAtOffset U (faceProduct R U P i)
  let Z := F.comp (augmentedJointTranslate U (driftOffset i))
    (measurePreserving_augmentedCellJointTranslate D U _).measurable
  rw [funext (drift_atOffset R U P i)]
  exact (F.pair Z).measurable_comp (fun t => (if i = 0 then (-1 : ℝ) else 1) * (t.1 + t.2))

private theorem drift_energy (D : StationaryModel) (R : ℝ) (U : Rect)
    (P : Datum2) (i : Axis) :
    (∫ a, planarDriftCurrent R U P i a ^ 2 ∂(law D).prod (offsetLaw U)) ≤
      4 * ∫ b, (area U)⁻¹ * ∑ f, (faceProduct R U P i).toFun b f ^ 2 ∂law D := by
  let F := faceAtOffset U (faceProduct R U P i)
  let μ := (law D).prod (offsetLaw U)
  let T := augmentedJointTranslate U (driftOffset i)
  have hm := measurePreserving_augmentedCellJointTranslate D U (driftOffset i)
  have hI : Integrable (fun a => F.toFun a ^ 2) μ := F.integrable_comp (fun x => x^2)
  have hJ : Integrable (fun a => F.toFun (T a) ^ 2) μ :=
    hm.integrable_comp_of_integrable hI
  have hT : (∫ a, F.toFun (T a) ^ 2 ∂μ) = ∫ a, F.toFun a ^ 2 ∂μ := by
    rw [← integral_map hm.measurable.aemeasurable
      ((F.measurable_comp (fun x => x^2)).aestronglyMeasurable), hm.map_eq]
  rw [← integral_faceAtOffset]
  calc
    _ ≤ ∫ a, 2 * (F.toFun a ^ 2 + F.toFun (T a) ^ 2) ∂μ := by
      apply integral_mono ((planarDriftCurrent_memLp D R U P i 2).integrable_sq)
        ((hI.add hJ).const_mul _)
      intro a
      let x := F.toFun a
      let y := F.toFun (T a)
      change planarDriftCurrent R U P i a ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)
      rw [drift_atOffset]
      change ((if i = 0 then (-1 : ℝ) else 1) * (x + y)) ^ 2 ≤ _
      split <;> nlinarith only [sq_nonneg (x - y)]
    _ = _ := by
      rw [integral_const_mul, integral_add hI hJ, hT]
      change 2 * (_ + _) = 4 * ∫ a, F.toFun a ^ 2 ∂μ
      ring


private theorem faceProduct_le (R : ℝ) (U : Rect) (P : Datum2) (i : Axis) (b : Ω) :
    (area U)⁻¹ * ∑ f, (faceProduct R U P i).toFun b f ^ 2 ≤
      ‖(omittedCellMap R U).toFun b‖ ^ 2 *
      ‖localGradient U 1 one_pos ((driftCellData R U).toFun b) P‖ ^ 2 := by
  let g := (driftCellData R U).toFun b
  let H := (omittedCellMap R U).toFun b
  let F := dirichletGradient U (localPotential U 1 one_pos g P)
  have hF : ‖F‖ ^ 2 ≤ ‖localGradient U 1 one_pos g P‖ ^ 2 := by
    have h : inner ℝ (datumConstant U (WithLp.fst P)) F = 0 := by
      rw [datum_constant_inner, datum_mean_potZero U _ ⟨_, rfl⟩, inner_zero_right]
    have he : localGradient U 1 one_pos g P = datumConstant U (WithLp.fst P) + F :=
      gradient_localPotential U 1 one_pos g P
    rw [he, norm_add_sq_real, h]
    linarith only [sq_nonneg ‖datumConstant U (WithLp.fst P)‖]
  have hf : (∑ f, faceMean U i F f ^ 2) ≤ unnormalizedEnergy U F := by
    rw [unnormalizedEnergy_eq]
    unfold faceMean
    split
    · exact (sum_faceB_sq_le U F).trans (le_add_of_nonneg_left (horizontalEnergy_nonneg U F))
    · exact (sum_faceA_sq_le U F).trans (le_add_of_nonneg_right (verticalEnergy_nonneg U F))
  calc
    _ ≤ (area U)⁻¹ * (‖H‖ ^ 2 * ∑ f, faceMean U i F f ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (area_pos U).le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun f _ => ?_
      change (H f * faceMean U i F f) ^ 2 ≤ _
      rw [mul_pow, ← sq_abs (H f), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm H f) 2) (sq_nonneg _)
    _ ≤ ‖H‖ ^ 2 * ‖F‖ ^ 2 := by
      rw [norm_sq_eq_unnormalizedEnergy U F, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr (area_pos U).le)) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hF (sq_nonneg _)

theorem integral_planarDriftCurrent_sq_le (D : StationaryModel) (R : ℝ) (U : Rect)
    (P : Datum2) (i : Axis) :
    (∫ a, planarDriftCurrent R U P i a ^ 2 ∂(law D).prod (offsetLaw U)) ≤
    4 * ∫ b, ‖(omittedCellMap R U).toFun b‖ ^ 2 *
      ‖localGradient U 1 one_pos ((driftCellData R U).toFun b) P‖ ^ 2 ∂law D := by
  apply (drift_energy D R U P i).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact integral_mono ((faceProduct R U P i).integrable_comp
    (fun t => (area U)⁻¹ * ∑ f, t f ^ 2))
    (((omittedCellMap R U).pair (driftCellData R U)).integrable_comp
      (fun t => ‖t.1‖ ^ 2 * ‖localGradient U 1 one_pos t.2 P‖ ^ 2))
    (faceProduct_le R U P i)

/-- At each fixed cutoff the current is bounded. The bound may depend on the cell. -/
theorem bounded_planarDriftCurrent (D : StationaryModel) (R : ℝ) (U : Rect)
    (P : Datum2) (i : Axis) : ∃ K : ℝ, ∀ a, |planarDriftCurrent R U P i a| ≤ K := by
  let F := faceAtOffset U (faceProduct R U P i)
  let Z := F.comp (augmentedJointTranslate U (driftOffset i))
    (measurePreserving_augmentedCellJointTranslate D U _).measurable
  rw [funext (drift_atOffset R U P i)]
  exact (F.pair Z).bound_comp (fun t => (if i = 0 then (-1 : ℝ) else 1) * (t.1 + t.2))

end
end SquareIce.FiniteCell.ShortInterval
