import SquareIce.Analysis.FiniteCell.CellStationaryRestriction
import SquareIce.Analysis.FiniteCell.CellFirstCurrentBoundary
import SquareIce.Analysis.FiniteCell.CellCutoffBoundary
import SquareIce.Analysis.FiniteCell.CellScalarTrialEnergy
import SquareIce.Analysis.Comparison.CelwideRealObservables
import SquareIce.Analysis.Comparison.LongProjection

/-! # The planar scalar comparison on the real, weighted edge space -/

set_option autoImplicit false

open MeasureTheory Filter InnerProductSpace
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.FinitePVector
open PhaseAugmented.StreamResolvent.O2ForwardProjection
open PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open PhaseAugmented.StreamResolvent.O2HodgeProjection
open PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.Analysis.O3CelwideScalarRealInput O3CelwideScalarTrial
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
open SquareIce.Analysis.O3WideCorrectorMacroMoments (edgeBase edgeDirection)

noncomputable section

/-- The planar interval observable has a real representative. -/
theorem aeReal_planarObservable (D : StationaryModel) (I : Set ℝ) (M : ℕ)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Set.Iic ((M : ℝ) + 1)) :
    AeReal D (planarObservable D I M hI) := by
  have h := AugmentedCutoffSpectral.translateLp_fieldObservable D (SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.phaseField I M hI) 0
  rw [translateLp_zero] at h
  filter_upwards [h] with ω hω
  change planarObservable D I M hI ω = _ at hω
  rw [hω, Complex.ofReal_im]

theorem aeReal_forwardGradient {D : StationaryModel} {ψ : phaseH D} (hψ : AeReal D ψ)
    (i : Fin 2) : AeReal D (forwardGradient D ψ i) := by
  fin_cases i
  · exact (hψ.translate (step 0)).sub hψ
  · exact (hψ.translate (step 1)).sub hψ

theorem aeReal_curlGradient {D : StationaryModel} {ψ : phaseH D} (hψ : AeReal D ψ)
    (i : Fin 2) : AeReal D (curlGradient D ψ i) := by
  fin_cases i
  · exact ((hψ.translate (-step 1)).sub hψ).neg
  · exact (hψ.translate (-step 0)).sub hψ

theorem aeReal_streamCurrentOne {D : StationaryModel} {ψ : phaseH D} (hψ : AeReal D ψ)
    (i : Fin 2) : AeReal D (streamCurrentOne D ψ i) := by
  fin_cases i
  · exact aeReal_zero D 2
  · exact hψ.add (hψ.translate (-step 0))

/-- Realness passes to the zero-mass projection by closedness in (L^2). -/
theorem aeReal_forwardProjection_streamCurrentOne {D : StationaryModel} {ψ : phaseH D}
    (hψ : AeReal D ψ) (i : Fin 2) :
    AeReal D ((forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentOne D ψ) i) := by
  let T : phaseH D →L[ℝ] Lp ℝ 2 (law D) := Complex.imCLM.compLpL 2 (law D)
  have hreal (u : phaseH D) : AeReal D u ↔ T u = 0 := by
    have hT := Complex.imCLM.coeFn_compLpL u
    change (T u : Ω → ℝ) =ᵐ[law D] _ at hT
    constructor
    · intro hu
      apply Lp.ext
      filter_upwards [hT, hu, Lp.coeFn_zero ℝ 2 (law D)] with ω hw hr hz
      exact hw.trans (hr.trans hz.symm)
    · intro hu
      filter_upwards [hT, Lp.coeFn_zero ℝ 2 (law D)] with ω hw hz
      rw [hu, hz] at hw
      exact hw.symm
  let m (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hm (n : ℕ) : 0 < m n := by dsimp only [m]; positivity
  have hconv := tendsto_forwardGradient_streamCorrectorOne D m hm
    tendsto_one_div_add_atTop_nhds_zero_nat ψ
  have hev : Continuous (fun u : PiLp 2 (fun _ : Fin 2 => phaseH D) => u i) :=
    PiLp.continuous_apply _ _ i
  apply (hreal _).2
  have hlim := (T.continuous.comp hev).continuousAt.tendsto.comp hconv
  apply tendsto_nhds_unique hlim
  have hn (n : ℕ) : T (forwardGradient D (streamCorrectorOne D 2 (m n) ψ) i) = 0 := by
    apply (hreal _).1
    have hres : AeReal D (streamCorrectorOne D 2 (m n) ψ) :=
      hψ.phaseForcingOne.walkResolvent (hm n)
    exact aeReal_forwardGradient hres i
  change Tendsto (fun n => T (forwardGradient D (streamCorrectorOne D 2 (m n) ψ) i)) atTop (𝓝 0)
  simp_rw [hn]
  exact tendsto_const_nhds

/-- The comparison potential for a real datum has the actual adjoint
source. -/
theorem comparisonV_eq_neg_resolvent_adjoint (D : StationaryModel) (μ : ℝ)
    (ψ : phaseH D) (a b : ℂ) :
    comparisonV D 2 μ ψ a b =
      -walkResolvent D 2 μ ((forwardGradient D).adjoint (streamCurrent D ψ a b)) := by
  rw [comparisonV, adjoint_forwardGradient_streamCurrent]

/-- The comparison stream for a real datum has the actual adjoint source. -/
theorem comparisonW_eq_resolvent_adjoint (D : StationaryModel) (μ : ℝ)
    (ψ : phaseH D) (a b : ℂ) :
    comparisonW D 2 μ ψ a b =
      walkResolvent D 2 μ ((curlGradient D).adjoint (streamCurrent D ψ a b)) := by
  simp only [comparisonW, streamCurrent, map_add, map_smul, adjoint_curlGradient_streamCurrentOne,
    adjoint_curlGradient_streamCurrentTwo]
  rfl

private theorem ae_stationaryRestriction_eq
    (D : StationaryModel) (U : Rect) (u : PiLp 2 (fun _ : Fin 2 => phaseH D))
    (e : Edge U) (ω : Ω) :
    stationaryRestriction D U u ω e =
      spatialReal D (u (edgeDirection e)) (edgeBase e) ω := by
  cases e <;> rfl

/-- Restriction of the stationary forward gradient gives the full-lattice
first difference of the same real scalar representatives. -/
theorem ae_stationaryRestriction_forwardGradient (D : StationaryModel) (U : Rect)
    (u : phaseH D) :
    stationaryRestriction D U (forwardGradient D u) =ᵐ[law D]
      fun ω => (fun e => forwardDifference (edgeDirection e)
        (fun z => spatialReal D u z ω) (edgeBase e) : EdgeField U) := by
  have h (e : Edge U) : ∀ᵐ ω ∂law D,
      stationaryRestriction D U (forwardGradient D u) ω e =
        forwardDifference (edgeDirection e) (fun z => spatialReal D u z ω) (edgeBase e) := by
    simp_rw [ae_stationaryRestriction_eq D U _ e]
    have he (i : Fin 2) : forwardGradient D u i = differenceLp D 2 (step i) u := by
      fin_cases i <;> rfl
    simp_rw [he]
    exact (ae_spatialReal_differenceLp D u (edgeBase e) (step (edgeDirection e))).symm
  filter_upwards [ae_all_iff.mpr h] with ω hw
  exact funext hw

/-- Restriction of the stationary backward curl gives the corresponding
full-lattice curl of the real scalar representatives. -/
theorem ae_stationaryRestriction_curlGradient (D : StationaryModel) (U : Rect)
    (u : phaseH D) :
    stationaryRestriction D U (curlGradient D u) =ᵐ[law D]
      fun ω => (fun e => backwardCurl (fun z => spatialReal D u z ω) (edgeBase e) (edgeDirection e) :
        EdgeField U) := by
  have h (e : Edge U) : ∀ᵐ ω ∂law D,
      stationaryRestriction D U (curlGradient D u) ω e =
        backwardCurl (fun z => spatialReal D u z ω) (edgeBase e) (edgeDirection e) := by
    simp_rw [ae_stationaryRestriction_eq D U _ e]
    cases e with
    | inl e =>
      let z := edgeBase (Sum.inl e : Edge U)
      let w := (differenceLp D 2 (-step 1)) u
      have hneg := Lp.coeFn_neg w
      filter_upwards [ae_comp (measurePreserving_augTranslate D z) hneg,
        ae_spatialReal_differenceLp D u z (-step 1)] with ω hω hdiff
      change (-w : phaseH D) (augTranslate z ω) = _ at hω
      change ((-w : phaseH D) (augTranslate z ω)).re =
        spatialReal D u z ω - spatialReal D u (z - step 1) ω
      rw [hω, Pi.neg_apply, Complex.neg_re]
      rw [← sub_eq_add_neg] at hdiff
      exact (congrArg Neg.neg hdiff.symm).trans (neg_sub _ _)
    | inr e =>
      exact (ae_spatialReal_differenceLp D u _ (-step 0)).symm
  filter_upwards [ae_all_iff.mpr h] with ω hw
  exact funext hw

/-- Restriction of the real scalar field to the faces of the rectangle. -/
def stationaryFaceRestriction (D : StationaryModel) (U : Rect)
    (ψ : phaseH D) (ω : Ω) (z : Face U) : ℝ :=
  spatialReal D ψ (z.1.val, z.2.val) ω

theorem ae_stationaryRestriction_streamCurrentOne (D : StationaryModel) (U : Rect)
    (ψ : phaseH D) :
    stationaryRestriction D U (streamCurrentOne D ψ) =ᵐ[law D]
      fun ω => (fun e => match e with
        | Sum.inl _ => 0
        | Sum.inr e => spatialReal D ψ (e.1.val, e.2.val) ω +
          spatialReal D ψ ((e.1.val : ℤ) - 1, e.2.val) ω : EdgeField U) := by
  have h₀ (z : Lattice) : spatialReal D (0 : phaseH D) z =ᵐ[law D] 0 := by
    filter_upwards [ae_comp (measurePreserving_augTranslate D z) (Lp.coeFn_zero ℂ 2 (law D))]
      with ω hω
    change (0 : phaseH D) (augTranslate z ω) = _ at hω
    simp only [spatialReal, spatial, hω, Pi.zero_apply, Complex.zero_re]
  have h₁ (z : Lattice) : spatialReal D (ψ + phaseTranslate D (-step 0) ψ) z =ᵐ[law D]
      fun ω => spatialReal D ψ z ω + spatialReal D ψ (z - step 0) ω := by
    filter_upwards [ae_comp (measurePreserving_augTranslate D z)
      (Lp.coeFn_add ψ (phaseTranslate D (-step 0) ψ)),
      ae_comp (measurePreserving_augTranslate D z) (coeFn_phaseTranslate D (-step 0) ψ)]
      with ω ha ht
    change (ψ + phaseTranslate D (-step 0) ψ : phaseH D) (augTranslate z ω) = _ at ha
    change phaseTranslate D (-step 0) ψ (augTranslate z ω) = _ at ht
    simp only [spatialReal, spatial, ha, Pi.add_apply, ht, Complex.add_re, sub_eq_add_neg,
      augTranslate_add]
    rw [← augTranslate_add, ← augTranslate_add, add_comm (-step 0) z]
  have h (e : Edge U) : ∀ᵐ ω ∂law D,
      stationaryRestriction D U (streamCurrentOne D ψ) ω e =
        match e with
        | Sum.inl _ => 0
        | Sum.inr e => spatialReal D ψ (e.1.val, e.2.val) ω +
          spatialReal D ψ ((e.1.val : ℤ) - 1, e.2.val) ω := by
    cases e with
    | inl e =>
      simp only [stationaryRestriction, streamCurrentOne_zero]
      exact h₀ _
    | inr e =>
      filter_upwards [h₁ ((e.1.val : ℤ), (e.2.val : ℤ))] with ω hω
      simpa only [stationaryRestriction, streamCurrentOne_one, step_zero, Prod.mk_sub_mk, sub_zero]
        using hω
  filter_upwards [ae_all_iff.mpr h] with ω hw
  exact funext hw

theorem memLp_streamOperator_stationaryFace_first (D : StationaryModel) (U : Rect)
    (ψ : phaseH D) :
    MemLp (fun ω => streamOperator U (stationaryFaceRestriction D U ψ ω)
      (constantField U ![1, 0])) 2 (law D) := by
  apply memLp_edgeField_two_of_coordinates U
  intro e
  cases e with
  | inl e =>
    refine (MemLp.zero (μ := law D) (p := 2) (ε := ℝ)).ae_eq (ae_of_all _ fun ω => ?_)
    exact ((streamOperator_constantFirst_apply U (fun z => spatialReal D ψ z ω)).1 e).symm
  | inr e =>
    let B (ω : Ω) := if e.1.val = 0 then 2 * spatialReal D ψ (0, e.2.val) ω
      else if e.1.val = U.m then 2 * spatialReal D ψ ((U.m : ℤ) - 1, e.2.val) ω
      else spatialReal D ψ (e.1.val, e.2.val) ω + spatialReal D ψ ((e.1.val : ℤ) - 1, e.2.val) ω
    have hB : MemLp B 2 (law D) := by
      unfold B
      split_ifs
      · exact (memLp_spatialReal D ψ _).const_mul 2
      · exact (memLp_spatialReal D ψ _).const_mul 2
      · exact (memLp_spatialReal D ψ _).add (memLp_spatialReal D ψ _)
    exact hB.ae_eq (ae_of_all _ fun ω =>
      ((streamOperator_constantFirst_apply U (fun z => spatialReal D ψ z ω)).2 e).symm)

/-- The first-direction finite cell current differs from the stationary
restriction by an error supported on the two vertical sides. -/
theorem norm_sq_streamOperator_stationaryFace_first_sub_le
    (D : StationaryModel) (U : Rect) (ψ : phaseH D) :
    let F := fun ω => streamOperator U (stationaryFaceRestriction D U ψ ω)
      (constantField U ![1, 0])
    let hF := memLp_streamOperator_stationaryFace_first D U ψ
    ‖hF.toLp F - stationaryRestrictionLp D U (streamCurrentOne D ψ)‖ ^ 2 ≤
      4 * ‖ψ‖ ^ 2 / (U.m : ℝ) := by
  intro F hF
  let Y := streamCurrentOne D ψ
  rw [SquareIce.Analysis.norm_Lp_pow_eq_integral (by decide : 0 < (2 : ℕ))]
  refine (le_of_eq ?_).trans
    (integral_norm_sq_firstCurrent_boundary_le U (fun ω z => spatialReal D ψ z ω)
      (memLp_spatialReal D ψ) (integral_sq_spatialReal_le D ψ))
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hF.toLp F) (stationaryRestrictionLp D U Y),
    hF.coeFn_toLp, coeFn_stationaryRestrictionLp D U Y,
    ae_stationaryRestriction_streamCurrentOne D U ψ] with ω hsub hf hy hcomp
  rw [hsub, Pi.sub_apply, hf, hy]
  change ‖F ω - stationaryRestriction D U Y ω‖ ^ 2 = _
  rw [show stationaryRestriction D U Y ω = _ from hcomp]
  rfl

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
