/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairResidualDefectEnergy

/-!
# Hodge dual energy of the fair residual product defect

The literal marginalized tiled current is compared with the current formed
from the phase/offset-marginal face and potential.  Their difference is a
covariant two-forward current on the original base space.  Its backward
divergence is the residual product defect, including the correct aligned datum
forcing.  The resulting dual estimate has the explicit current second moments
and the analytic `nu⁻¹` factor.
-/
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace InnerProduct ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CumulativeFairResidualDefectHodge

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open InfiniteVolume.StationaryModel InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.ComponentBandBridge.CumulativeFairBaseResponse
open SquareIce.ComponentBandBridge.CumulativeFairBaseCorrector
open SquareIce.ComponentBandBridge.CumulativeFairOmittedDual
open SquareIce.ComponentBandBridge.CumulativeFairResidualProductDefect
open SquareIce.ComponentBandBridge.CumulativeFairResidualDefectEnergy
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance hodgeNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance hodgeNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance hodgeOffsetProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Exact spatial covariance of the fair phase-mean face. -/
theorem fairMeanFace_translate (G : AugmentedBoundedCovariantFaceField)
    (z x : Lattice) (ω : Environment) :
    fairMeanFace G (translate z ω) x = fairMeanFace G ω (x + z) := by
  unfold fairMeanFace
  calc
    (∫ σ, G.toFun (translate z ω, σ) x ∂phaseLaw) =
        ∫ σ, G.toFun (translate z ω, phaseIncrement z + σ) x ∂phaseLaw := by
      let e : Phase ≃ᵐ Phase :=
        { toEquiv := phaseAddEquiv (phaseIncrement z)
          measurable_toFun := Measurable.of_discrete
          measurable_invFun := Measurable.of_discrete }
      symm
      exact MeasurePreserving.integral_comp' (f := e)
        (measurePreserving_phaseAdd (phaseIncrement z))
        (fun σ => G.toFun (translate z ω, σ) x)
    _ = ∫ σ, G.toFun (augTranslate z (ω, σ)) x ∂phaseLaw := rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with σ
      exact G.covariant z (ω, σ) x

/-- Exact spatial covariance of the phase/offset-mean tiled potential.  Both
uniform fibres are reindexed; no phase or offset is fixed. -/
theorem fairMeanPotential_translate
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z x : Lattice) (ω : Environment) :
    fairMeanPotential G U ν hν P (translate z ω) x =
      fairMeanPotential G U ν hν P ω (x + z) := by
  unfold fairMeanPotential
  calc
    (∫ σ, ∫ θ, augmentedTiledPotentialValue G U ν hν P
        ((translate z ω, σ), θ) x ∂offsetLaw U ∂phaseLaw) =
        ∫ σ, ∫ θ, augmentedTiledPotentialValue G U ν hν P
          ((translate z ω, phaseIncrement z + σ), θ) x ∂offsetLaw U ∂phaseLaw := by
      let e : Phase ≃ᵐ Phase :=
        { toEquiv := phaseAddEquiv (phaseIncrement z)
          measurable_toFun := Measurable.of_discrete
          measurable_invFun := Measurable.of_discrete }
      symm
      exact MeasurePreserving.integral_comp' (f := e)
        (measurePreserving_phaseAdd (phaseIncrement z))
        (fun σ => ∫ θ, augmentedTiledPotentialValue G U ν hν P
          ((translate z ω, σ), θ) x ∂offsetLaw U)
    _ = ∫ σ, ∫ θ, augmentedTiledPotentialValue G U ν hν P
          ((translate z ω, phaseIncrement z + σ), θ - offsetCast U z) x
          ∂offsetLaw U ∂phaseLaw := by
      apply integral_congr_ae
      filter_upwards with σ
      symm
      exact (measurePreserving_offset_sub U (offsetCast U z)).integral_comp'
        (f := MeasurableEquiv.subRight (offsetCast U z))
        (fun θ => augmentedTiledPotentialValue G U ν hν P
          ((translate z ω, phaseIncrement z + σ), θ) x)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with σ
      apply integral_congr_ae
      filter_upwards with θ
      have h := augmentedTiledPotentialValue_translate G U ν hν P z (x + z) ((ω, σ), θ)
      rw [add_sub_cancel_right] at h
      exact h

/-- Full minimizing field of the two separately marginalized data. -/
def fairMeanMinimizingValue (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (i : Axis) (ω : Environment) (x : Lattice) : ℝ :=
  (WithLp.fst P).ofLp i +
    (fairMeanPotential G U ν hν P ω (x + step i) -
      fairMeanPotential G U ν hν P ω x)

/-- Its literal full-stream current. -/
def fairProductStreamCurrentValue (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (i : Axis) (ω : Environment) (x : Lattice) : ℝ :=
  fullStreamData (fairMeanFace G ω)
    (fun j y => fairMeanMinimizingValue G U ν hν P j ω y) i x

lemma measurable_fairMeanFace (G : AugmentedBoundedCovariantFaceField) (x : Lattice) :
    Measurable (fun ω => fairMeanFace G ω x) := by
  exact (G.measurable_toFun x).stronglyMeasurable.integral_prod_right'
    (ν := phaseLaw) |>.measurable

lemma norm_fairMeanFace_le (G : AugmentedBoundedCovariantFaceField)
    (ω : Environment) (x : Lattice) : ‖fairMeanFace G ω x‖ ≤ G.bound := by
  have h := norm_integral_le_of_norm_le_const
    (μ := phaseLaw) (C := G.bound) (f := fun σ => G.toFun (ω, σ) x)
    (ae_of_all _ fun σ => G.norm_le (ω, σ) x)
  simpa [fairMeanFace, measureReal_def, measure_univ] using h

lemma measurable_fairMeanPotential (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    Measurable (fun ω => fairMeanPotential G U ν hν P ω x) := by
  exact (measurable_augmentedTiledPotentialValue G U ν hν P x).stronglyMeasurable
    |>.integral_prod_right' (ν := offsetLaw U)
    |>.integral_prod_right' (ν := phaseLaw) |>.measurable

lemma norm_fairMeanPotential_le (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (ω : Environment) (x : Lattice) :
    ‖fairMeanPotential G U ν hν P ω x‖ ≤ augmentedLocalPotentialBound G U ν P := by
  have hinner (σ : Phase) :
      ‖∫ θ, augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) x
        ∂offsetLaw U‖ ≤ augmentedLocalPotentialBound G U ν P := by
    have h := norm_integral_le_of_norm_le_const
      (μ := offsetLaw U) (C := augmentedLocalPotentialBound G U ν P)
      (f := fun θ => augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) x)
      (ae_of_all _ fun θ => norm_augmentedTiledPotentialValue_le
        G U ν hν P ((ω, σ), θ) x)
    simpa [measureReal_def, measure_univ] using h
  have h := norm_integral_le_of_norm_le_const
    (μ := phaseLaw) (C := augmentedLocalPotentialBound G U ν P)
    (f := fun σ => ∫ θ, augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) x
      ∂offsetLaw U) (ae_of_all _ hinner)
  simpa [fairMeanPotential, measureReal_def, measure_univ] using h

lemma fairMeanMinimizingValue_translate
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (z x : Lattice) (ω : Environment) :
    fairMeanMinimizingValue G U ν hν P i (translate z ω) x =
      fairMeanMinimizingValue G U ν hν P i ω (x + z) := by
  unfold fairMeanMinimizingValue
  rw [fairMeanPotential_translate, fairMeanPotential_translate,
    show x + step i + z = x + z + step i by abel]

lemma abs_fairMeanMinimizingValue_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (ω : Environment) (x : Lattice) :
    |fairMeanMinimizingValue G U ν hν P i ω x| ≤ fairTiledMinimizingBound G U ν P := by
  have hd : |(WithLp.fst P).ofLp i| ≤ ‖P‖ := by
    calc
      |(WithLp.fst P).ofLp i| = ‖(WithLp.fst P).ofLp i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖WithLp.fst P‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖P‖ := WithLp.norm_fst_le _ P
  have hg : |fairMeanPotential G U ν hν P ω (x + step i) -
      fairMeanPotential G U ν hν P ω x| ≤ 2 * augmentedLocalPotentialBound G U ν P := by
    calc
      _ ≤ |fairMeanPotential G U ν hν P ω (x + step i)| +
          |fairMeanPotential G U ν hν P ω x| := abs_sub _ _
      _ ≤ augmentedLocalPotentialBound G U ν P + augmentedLocalPotentialBound G U ν P := by
        exact add_le_add
          (by simpa only [Real.norm_eq_abs] using norm_fairMeanPotential_le G U ν hν P ω (x + step i))
          (by simpa only [Real.norm_eq_abs] using norm_fairMeanPotential_le G U ν hν P ω x)
      _ = _ := by ring
  unfold fairMeanMinimizingValue fairTiledMinimizingBound
  exact (abs_add_le _ _).trans (add_le_add hd hg)

lemma measurable_fullStreamData {α : Type*} [MeasurableSpace α]
    {H : α → Lattice → ℝ} {F : Axis → α → Lattice → ℝ}
    (hH : ∀ x, Measurable (fun a => H a x))
    (hF : ∀ j x, Measurable (fun a => F j a x)) (i : Axis) (x : Lattice) :
    Measurable (fun a => fullStreamData (H a) (fun j y => F j a y) i x) := by
  fin_cases i <;> simp only [fullStreamData, fullFaceA, fullFaceB] <;> measurability

lemma abs_fullStreamData_le {H : Lattice → ℝ} {F : Axis → Lattice → ℝ}
    {B K : ℝ} (hH : ∀ y, |H y| ≤ B) (hF : ∀ j y, |F j y| ≤ K)
    (hB : 0 ≤ B) (i : Axis) (x : Lattice) :
    |fullStreamData H F i x| ≤ 2 * B * K := by
  have hK : 0 ≤ K := (abs_nonneg (F 0 0)).trans (hF 0 0)
  have hA (y : Lattice) : |fullFaceA F y| ≤ K := by
    have htri := abs_add_le (F 0 y) (F 0 (y + step 1))
    have hsum : |F 0 y + F 0 (y + step 1)| ≤ K + K :=
      htri.trans (add_le_add (hF 0 y) (hF 0 (y + step 1)))
    unfold fullFaceA
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    nlinarith
  have hC (y : Lattice) : |fullFaceB F y| ≤ K := by
    have htri := abs_add_le (F 1 y) (F 1 (y + step 0))
    have hsum : |F 1 y + F 1 (y + step 0)| ≤ K + K :=
      htri.trans (add_le_add (hF 1 y) (hF 1 (y + step 0)))
    unfold fullFaceB
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    nlinarith
  have hmulA (y z : Lattice) : |H y * fullFaceA F z| ≤ B * K := by
    rw [abs_mul]
    exact mul_le_mul (hH y) (hA z) (abs_nonneg _) hB
  have hmulC (y z : Lattice) : |H y * fullFaceB F z| ≤ B * K := by
    rw [abs_mul]
    exact mul_le_mul (hH y) (hC z) (abs_nonneg _) hB
  fin_cases i
  · change |-(H x * fullFaceB F x + H (x - step 1) * fullFaceB F (x - step 1))| ≤ _
    rw [abs_neg]
    exact (abs_add_le _ _).trans ((add_le_add (hmulC x x) (hmulC (x - step 1) (x - step 1))).trans_eq
      (by ring))
  · change |H (x - step 0) * fullFaceA F (x - step 0) + H x * fullFaceA F x| ≤ _
    exact (abs_add_le _ _).trans ((add_le_add
      (hmulA (x - step 0) (x - step 0)) (hmulA x x)).trans_eq (by ring))

lemma fairProductStreamCurrentValue_translate
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (z x : Lattice) (ω : Environment) :
    fairProductStreamCurrentValue G U ν hν P i (translate z ω) x =
      fairProductStreamCurrentValue G U ν hν P i ω (x + z) := by
  unfold fairProductStreamCurrentValue
  change fullStreamData (fun y => fairMeanFace G (translate z ω) y)
    (fun j y => fairMeanMinimizingValue G U ν hν P j (translate z ω) y) i x = _
  have hH : (fun y => fairMeanFace G (translate z ω) y) =
      (fun y => fairMeanFace G ω (y + z)) := by
    funext y
    exact fairMeanFace_translate G z y ω
  have hF : (fun j y => fairMeanMinimizingValue G U ν hν P j (translate z ω) y) =
      (fun j y => fairMeanMinimizingValue G U ν hν P j ω (y + z)) := by
    funext j y
    exact fairMeanMinimizingValue_translate G U ν hν P j z y ω
  rw [hH, hF]
  simpa only [add_sub_cancel_right] using fullStreamData_translate (fairMeanFace G ω)
    (fun j y => fairMeanMinimizingValue G U ν hν P j ω y) i z (x + z)

lemma measurable_fairProductStreamCurrentValue
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    Measurable (fun ω => fairProductStreamCurrentValue G U ν hν P i ω x) := by
  apply measurable_fullStreamData (fun x => measurable_fairMeanFace G x)
    (fun j x => ?_) i x
  exact measurable_const.add ((measurable_fairMeanPotential G U ν hν P (x + step j)).sub
    (measurable_fairMeanPotential G U ν hν P x))

lemma abs_fairProductStreamCurrentValue_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (ω : Environment) (x : Lattice) :
    |fairProductStreamCurrentValue G U ν hν P i ω x| ≤
      fairTiledStreamCurrentBound G U ν P := by
  have hG : 0 ≤ G.bound := (norm_nonneg (fairMeanFace G ω 0)).trans
    (norm_fairMeanFace_le G ω 0)
  have h := abs_fullStreamData_le
    (H := fairMeanFace G ω)
    (F := fun j y => fairMeanMinimizingValue G U ν hν P j ω y)
    (fun y => by simpa only [Real.norm_eq_abs] using norm_fairMeanFace_le G ω y)
    (fun j y => abs_fairMeanMinimizingValue_le G U ν hν P j ω y) hG i x
  exact h

/-- The product-of-marginals current as a genuine base `L²` observable. -/
noncomputable def fairProductStreamCurrentL2
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) : D.H :=
  D.boundedLp 2
    (Complex.measurable_ofReal.comp (measurable_fairProductStreamCurrentValue G U ν hν P i x))
    (fairTiledStreamCurrentBound G U ν P) (fun ω => by
      change ‖(fairProductStreamCurrentValue G U ν hν P i ω x : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_fairProductStreamCurrentValue_le G U ν hν P i ω x)

lemma coeFn_fairProductStreamCurrentL2
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    fairProductStreamCurrentL2 G D U ν hν P i x =ᵐ[D.π]
      fun ω => (fairProductStreamCurrentValue G U ν hν P i ω x : ℂ) := by
  exact D.coeFn_boundedLp 2 _ _ _

/-- Exact spatial covariance of the product current in `L²`. -/
theorem translateL_fairProductStreamCurrentL2
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (z x : Lattice) :
    D.translateL z (fairProductStreamCurrentL2 G D U ν hν P i x) =
      fairProductStreamCurrentL2 G D U ν hν P i (x + z) := by
  apply Lp.ext
  filter_upwards [D.coeFn_translateL z (fairProductStreamCurrentL2 G D U ν hν P i x),
    coeFn_fairProductStreamCurrentL2 G D U ν hν P i (x + z),
    (D.stationary z).quasiMeasurePreserving.ae
      (coeFn_fairProductStreamCurrentL2 G D U ν hν P i x)]
    with ω htrans hright hleft
  rw [htrans, hleft, hright, fairProductStreamCurrentValue_translate]

/-- Translation of the actual marginalized literal current. -/
theorem translateL_fairMarginal_streamCurrent
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (z x : Lattice) :
    D.translateL z (fairEnvironmentMarginal D U
      (fairTiledStreamCurrentL2 G D U ν hν P i x)) =
      fairEnvironmentMarginal D U (fairTiledStreamCurrentL2 G D U ν hν P i (x + z)) := by
  have h := fairEnvironmentMarginal_commute_translate D U z
    (fairTiledStreamCurrentL2 G D U ν hν P i x)
  rw [fairJointTranslateL_fairTiledStreamCurrentL2] at h
  exact h.symm

/-- Current whose backward divergence is the conditional-product defect:
literal marginalized current minus the current of the two marginal fields. -/
noncomputable def fairResidualCurrentDefect
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) : D.H :=
  fairEnvironmentMarginal D U (fairTiledStreamCurrentL2 G D U ν hν P i x) -
    fairProductStreamCurrentL2 G D U ν hν P i x

/-- The current defect has the same exact spatial translation law. -/
theorem translateL_fairResidualCurrentDefect
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (z x : Lattice) :
    D.translateL z (fairResidualCurrentDefect G D U ν hν P i x) =
      fairResidualCurrentDefect G D U ν hν P i (x + z) := by
  unfold fairResidualCurrentDefect
  rw [map_sub, translateL_fairMarginal_streamCurrent, translateL_fairProductStreamCurrentL2]

/-- Raw divergence of the current formed from the two marginal fields. -/
theorem fairProductStreamCurrentValue_divergence
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (ω : Environment) :
    fairProductStreamCurrentValue G U ν hν P 0 ω (0 - step 0) -
        fairProductStreamCurrentValue G U ν hν P 0 ω 0 +
      (fairProductStreamCurrentValue G U ν hν P 1 ω (0 - step 1) -
        fairProductStreamCurrentValue G U ν hν P 1 ω 0) =
      rawDiagonalStream (fairMeanFace G ω) (fairMeanPotential G U ν hν P ω) +
        rawHeightForcing (fairMeanFace G ω) (fun i => (WithLp.fst P).ofLp i) := by
  let H := fairMeanFace G ω
  let u := fairMeanPotential G U ν hν P ω
  let xi : Axis → ℝ := fun i => (WithLp.fst P).ofLp i
  have hF : (fun j y => fairMeanMinimizingValue G U ν hν P j ω y) =
      (fun j y => xi j + forwardGradient u j y) := by
    funext j y
    rfl
  have hc := backwardDivergence_fullStreamData_forwardGradient H u
  have hd := backwardDivergence_datumStream H xi
  change backwardDivergence (fun i x => fullStreamData H
    (fun j y => fairMeanMinimizingValue G U ν hν P j ω y) i x) 0 = _
  rw [hF]
  simp_rw [fullStreamData_add]
  change _ = rawDiagonalStream H u + rawHeightForcing H xi
  rw [← hc, ← hd]
  unfold backwardDivergence datumStream
  ring

/-- The forward divergence of the product current is exactly the cutoff
stream plus its aligned datum forcing. -/
theorem coeFn_forwardDivergence_fairProductStreamCurrentL2
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    D.forwardDivergence (fairProductStreamCurrentL2 G D U ν hν P 0 0)
      (fairProductStreamCurrentL2 G D U ν hν P 1 0) =ᵐ[D.π]
      fun ω => (rawDiagonalStream (fairMeanFace G ω) (fairMeanPotential G U ν hν P ω) +
        rawHeightForcing (fairMeanFace G ω) (fun i => (WithLp.fst P).ofLp i) : ℂ) := by
  rw [StationaryModel.forwardDivergence_eq]
  simp only [StationaryModel.difference, sub_apply, ContinuousLinearMap.id_apply]
  have htrans0 := D.coeFn_translateL (-step 0)
    (fairProductStreamCurrentL2 G D U ν hν P 0 0)
  have htrans1 := D.coeFn_translateL (-step 1)
    (fairProductStreamCurrentL2 G D U ν hν P 1 0)
  have hcov0 := htrans0
  have hcov1 := htrans1
  rw [translateL_fairProductStreamCurrentL2] at hcov0 hcov1
  simp only [zero_add] at hcov0 hcov1
  filter_upwards [
    Lp.coeFn_add
      (D.translateL (-step 0) (fairProductStreamCurrentL2 G D U ν hν P 0 0) -
        fairProductStreamCurrentL2 G D U ν hν P 0 0)
      (D.translateL (-step 1) (fairProductStreamCurrentL2 G D U ν hν P 1 0) -
        fairProductStreamCurrentL2 G D U ν hν P 1 0),
    Lp.coeFn_sub (D.translateL (-step 0) (fairProductStreamCurrentL2 G D U ν hν P 0 0))
      (fairProductStreamCurrentL2 G D U ν hν P 0 0),
    Lp.coeFn_sub (D.translateL (-step 1) (fairProductStreamCurrentL2 G D U ν hν P 1 0))
      (fairProductStreamCurrentL2 G D U ν hν P 1 0),
    htrans0, htrans1, hcov0, hcov1,
    coeFn_fairProductStreamCurrentL2 G D U ν hν P 0 (-step 0),
    coeFn_fairProductStreamCurrentL2 G D U ν hν P 0 0,
    coeFn_fairProductStreamCurrentL2 G D U ν hν P 1 (-step 1),
    coeFn_fairProductStreamCurrentL2 G D U ν hν P 1 0]
    with ω hadd hsub0 hsub1 ht0 ht1 hc0 hc1 h0n h0 h1n h1
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsub0, hsub1]
  simp only [Pi.sub_apply]
  rw [ht0, ht1, ← hc0, ← hc1, h0n, h0, h1n, h1]
  have h := congrArg (fun r : ℝ => (r : ℂ))
    (fairProductStreamCurrentValue_divergence G U ν hν P ω)
  push_cast at h ⊢
  exact h

/-- Strong form of the product-current dictionary. -/
theorem forwardDivergence_fairProductStreamCurrentL2
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    D.forwardDivergence (fairProductStreamCurrentL2 G D U ν hν P 0 0)
      (fairProductStreamCurrentL2 G D U ν hν P 1 0) =
      streamOperator D (fairCutoffFace G D) (fairTiledTrial G D U ν hν P) +
        streamForcing D (fairCutoffFace G D) (fun i => (WithLp.fst P).ofLp i) := by
  apply Lp.ext
  filter_upwards [coeFn_forwardDivergence_fairProductStreamCurrentL2 G D U ν hν P,
    Lp.coeFn_add
      (streamOperator D (fairCutoffFace G D) (fairTiledTrial G D U ν hν P))
      (streamForcing D (fairCutoffFace G D) (fun i => (WithLp.fst P).ofLp i)),
    coeFn_fairCutoff_stream G D U ν hν P,
    coeFn_fairCutoff_forcing G D (fun i => (WithLp.fst P).ofLp i)]
    with ω hdiv hadd hstream hforcing
  rw [hdiv, hadd]
  simp only [Pi.add_apply]
  rw [hstream, hforcing]

/-- **Hodge representation of the actual fair residual defect.**  The two
current components retain their individual phase/offset product defects. -/
theorem fairResidualCutoffDefect_datum_eq_neg_forwardDivergence
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    fairResidualCutoffDefect G D U ν hν P (fun i => (WithLp.fst P).ofLp i) =
      -D.forwardDivergence (fairResidualCurrentDefect G D U ν hν P 0 0)
        (fairResidualCurrentDefect G D U ν hν P 1 0) := by
  have hM := fairEnvironmentMarginal_backwardDivergence D U
    (fairTiledStreamCurrentL2 G D U ν hν P 0 0)
    (fairTiledStreamCurrentL2 G D U ν hν P 1 0)
  have hB := forwardDivergence_fairProductStreamCurrentL2 G D U ν hν P
  unfold fairResidualCutoffDefect fairResidualCurrentDefect
  rw [← hB, hM]
  simp only [StationaryModel.forwardDivergence_eq, map_sub]
  abel

/-- Negation preserves the genuine scaled stream dual energy. -/
theorem scaledStreamDualEnergy_neg (D : StationaryModel) {nu mass : ℝ}
    (hnu : 0 ≤ nu) (hmass : 0 < mass) (F : D.H) :
    D.scaledStreamDualEnergy hnu hmass (-F) = D.scaledStreamDualEnergy hnu hmass F := by
  have h := D.scaledStreamDualEnergy_real_smul hnu hmass (-1) F
  norm_num at h ⊢
  exact h

/-- The `nu⁻¹` Hodge dual-energy estimate for the literal residual defect,
in terms of the two covariance-current norms on the original fair carrier. -/
theorem scaledStreamDualEnergy_fairResidualCutoffDefect_le_current
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) {mass : ℝ} (hmass : 0 < mass) :
    D.scaledStreamDualEnergy hν.le hmass
        (fairResidualCutoffDefect G D U ν hν P (fun i => (WithLp.fst P).ofLp i)) ≤
      (2 * (‖fairResidualCurrentDefect G D U ν hν P 0 0‖ ^ 2 +
        ‖fairResidualCurrentDefect G D U ν hν P 1 0‖ ^ 2)) / ν := by
  rw [fairResidualCutoffDefect_datum_eq_neg_forwardDivergence,
    scaledStreamDualEnergy_neg D hν.le hmass]
  exact D.scaledStreamDualEnergy_forwardDivergence_le hν hmass _ _

/-- Scalar phase/offset product defect of one forward current component. -/
noncomputable def fairResidualCurrentDefectValue
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (ω : Environment) (x : Lattice) : ℝ :=
  (∫ a, fairTiledStreamCurrentValue G U ν hν P i ((ω, a.1), a.2) x
      ∂phaseLaw.prod (offsetLaw U)) -
    fairProductStreamCurrentValue G U ν hν P i ω x

/-- The actual marginalized current is the integral of its bounded literal
representative on the phase/offset product fibre. -/
theorem coeFn_fairMarginal_streamCurrent
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    fairEnvironmentMarginal D U (fairTiledStreamCurrentL2 G D U ν hν P i x) =ᵐ[D.π]
      fun ω => ((∫ a, fairTiledStreamCurrentValue G U ν hν P i ((ω, a.1), a.2) x
        ∂phaseLaw.prod (offsetLaw U) : ℝ) : ℂ) := by
  have hm := coeFn_fairEnvironmentMarginal_of_ae D U
    (coeFn_fairTiledStreamCurrentL2 G D U ν hν P i x)
  filter_upwards [hm] with ω hω
  rw [hω]
  let f : Phase × GridOffset U → ℝ := fun a =>
    fairTiledStreamCurrentValue G U ν hν P i ((ω, a.1), a.2) x
  change (∫ σ, ∫ θ, (f (σ, θ) : ℂ) ∂offsetLaw U ∂phaseLaw) =
    ((∫ a, f a ∂phaseLaw.prod (offsetLaw U) : ℝ) : ℂ)
  calc
    (∫ σ, ∫ θ, (f (σ, θ) : ℂ) ∂offsetLaw U ∂phaseLaw) =
        ∫ σ, ((∫ θ, f (σ, θ) ∂offsetLaw U : ℝ) : ℂ) ∂phaseLaw := by
      apply integral_congr_ae
      filter_upwards with σ
      exact integral_ofReal
    _ = ((∫ σ, ∫ θ, f (σ, θ) ∂offsetLaw U ∂phaseLaw : ℝ) : ℂ) := integral_ofReal
    _ = _ := by
      congr 1
      exact integral_phaseOffset_eq_prod U f

/-- Concrete representative of the covariance current used in the Hodge
bound; no factorization is imposed on either current term. -/
theorem coeFn_fairResidualCurrentDefect
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    fairResidualCurrentDefect G D U ν hν P i x =ᵐ[D.π]
      fun ω => (fairResidualCurrentDefectValue G U ν hν P i ω x : ℂ) := by
  unfold fairResidualCurrentDefect fairResidualCurrentDefectValue
  filter_upwards [
    Lp.coeFn_sub (fairEnvironmentMarginal D U (fairTiledStreamCurrentL2 G D U ν hν P i x))
      (fairProductStreamCurrentL2 G D U ν hν P i x),
    coeFn_fairMarginal_streamCurrent G D U ν hν P i x,
    coeFn_fairProductStreamCurrentL2 G D U ν hν P i x]
    with ω hsub hactual hproduct
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hactual, hproduct]
  exact (Complex.ofReal_sub _ _).symm

/-- Exact integrated second moment of either covariance-current component. -/
theorem norm_sq_fairResidualCurrentDefect
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    ‖fairResidualCurrentDefect G D U ν hν P i x‖ ^ 2 =
      ∫ ω, fairResidualCurrentDefectValue G U ν hν P i ω x ^ 2 ∂D.π :=
  norm_sq_eq_integral_sq_of_ae_real _ (coeFn_fairResidualCurrentDefect G D U ν hν P i x)

/-- Fully explicit `nu⁻¹` dual-energy bound by the two current-defect second
moments on the fair tiled phase/offset carrier. -/
theorem scaledStreamDualEnergy_fairResidualCutoffDefect_le_current_moment
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) {mass : ℝ} (hmass : 0 < mass) :
    D.scaledStreamDualEnergy hν.le hmass
        (fairResidualCutoffDefect G D U ν hν P (fun i => (WithLp.fst P).ofLp i)) ≤
      (2 * ((∫ ω, fairResidualCurrentDefectValue G U ν hν P 0 ω 0 ^ 2 ∂D.π) +
        (∫ ω, fairResidualCurrentDefectValue G U ν hν P 1 ω 0 ^ 2 ∂D.π))) / ν := by
  have h := scaledStreamDualEnergy_fairResidualCutoffDefect_le_current G D U ν hν P hmass
  rw [norm_sq_fairResidualCurrentDefect, norm_sq_fairResidualCurrentDefect] at h
  exact h

end
end SquareIce.ComponentBandBridge.CumulativeFairResidualDefectHodge
