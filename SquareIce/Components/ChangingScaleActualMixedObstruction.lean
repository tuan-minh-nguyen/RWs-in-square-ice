import SquareIce.Components.ChangingScaleActualStrictFlux

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Evaluated mixed inputs in the strict unequal-scale finite-orbit cell

The old cell is the literal normalized cumulative cell at cutoff zero and side
`2`; the new cell is at cutoff one and side `1`, with phase zero and unit mass.
The new one-face stream vanishes at the centre, so its pure potential and pure
flux responses are both one and its defect is exactly zero. Nevertheless the
old-scale potential and current responses are nonzero. We evaluate their
mixed contribution and give explicit positive lower bounds for both absolute
mixed inputs and for the equator residual.

This is a computation on the original finite torus orbit, not a uniform law or
a changing-cell contraction theorem. In particular, zero new defect does not
license setting the mixed potential/current inputs to zero.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ChangingScaleActualMixedObstruction

open SquareIce.Environment SquareIce.Environment.Torus Components ComponentBandBridge
open SquareIce.ComponentTranslation InfiniteVolume SquareIce.TorusLimit
open SquareIce FiniteOrbitExample
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect.TwoScaleEquator
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client
open SquareIce.ChangingScaleActualStrictFlux
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CellGrid SquareIce.FiniteCell SquareIce.FiniteCell.Grid
open SquareIce.FiniteCell.Response SquareIce.CelisoReflection.GridTranspose
open Classical

noncomputable section

/-- The unique size-one grid offset has centre anchor zero. -/
theorem cellAnchor_oneByOne_eq_zero (h1 : 0 < 1)
    (θ : GridOffset (squareRect 1 h1)) :
    cellAnchor (squareRect 1 h1) θ 0 = 0 := by
  let _ : NeZero (squareRect 1 h1).m := ⟨by change (1 : ℕ) ≠ 0; norm_num⟩
  let _ : NeZero (squareRect 1 h1).n := ⟨by change (1 : ℕ) ≠ 0; norm_num⟩
  have hθ₁ : θ.1 = 0 := by
    let a : ZMod 1 := θ.1
    have ha : a = 0 := Subsingleton.elim _ _
    exact ha
  have hθ₂ : θ.2 = 0 := by
    let b : ZMod 1 := θ.2
    have hb : b = 0 := Subsingleton.elim _ _
    exact hb
  apply Prod.ext
  · change (0 : ℤ) - (localCoordinate θ.1 (0 : ℤ) : ℤ) = 0
    simp [localCoordinate, hθ₁]
  · change (0 : ℤ) - (localCoordinate θ.2 (0 : ℤ) : ℤ) = 0
    simp [localCoordinate, hθ₂]

/-- At phase zero the literal cutoff-one one-face cell data vanish on every
sample of the original finite orbit. -/
theorem cumulative_oneByOne_cellData_eq_zero_sample (h1 : 0 < 1)
    (θ : GridOffset (squareRect 1 h1)) (z : Vertex 4) :
    cellFaceData (squareRect 1 h1) θ 0
      (fun y => cumulativeNormalizedPhaseObservable FiniteOrbitExample.model
        orbitOddFiniteField 1 0 y (sampleEnv z)) = 0 := by
  funext f
  have hf₁ : f.1.val = 0 := by
    let i : Fin 1 := f.1
    have hi : i = 0 := Subsingleton.elim _ _
    exact congrArg Fin.val hi
  have hf₂ : f.2.val = 0 := by
    let j : Fin 1 := f.2
    have hj : j = 0 := Subsingleton.elim _ _
    exact congrArg Fin.val hj
  change cumulativeNormalizedPhaseObservable FiniteOrbitExample.model
    orbitOddFiniteField 1 0
      (cellAnchor (squareRect 1 h1) θ 0 +
        ((f.1.val : ℤ), (f.2.val : ℤ))) (sampleEnv z) = 0
  rw [hf₁, hf₂]
  change cumulativeNormalizedPhaseObservable FiniteOrbitExample.model
    orbitOddFiniteField 1 0
      (cellAnchor (squareRect 1 h1) θ 0 + (0, 0)) (sampleEnv z) = 0
  change cumulativeNormalizedPhaseObservable FiniteOrbitExample.model
    orbitOddFiniteField 1 0 (cellAnchor (squareRect 1 h1) θ 0 + 0) (sampleEnv z) = 0
  rw [add_zero, cellAnchor_oneByOne_eq_zero]
  change (cumulativeNormalizedPhaseField FiniteOrbitExample.model
    orbitOddFiniteField 1).toFun 0 (sampleEnv z) 0 = 0
  rw [cumulativeOrbit_one_eq_zero]
  rw [show (cumulativeNormalizedPhaseField FiniteOrbitExample.model
      orbitOddFiniteField 0).toFun 0 (sampleEnv z) 0 =
    cumulativeNormalizedPhaseObservable FiniteOrbitExample.model
      orbitOddFiniteField 0 0 0 (sampleEnv z) from rfl]
  rw [cumulative_phaseObservable_zero_sample]
  norm_num [OddFace, Int.odd_iff]

/-- The pure-potential response of the literal new one-face cell is exactly
one at every orbit sample and grid offset. -/
theorem cumulative_oneByOne_pp_sample (h1 : 0 < 1)
    (θ : GridOffset (squareRect 1 h1)) (z : Vertex 4) :
    inner ℝ (pair (SquareIce.CelisoTranspose.SquareOrbit.e0) 0)
      (observableCoarse
        (cumulativeNormalizedPhaseObservable FiniteOrbitExample.model
          orbitOddFiniteField 1 0)
        (squareRect 1 h1) 1 one_pos θ 0 (sampleEnv z)
        (pair (SquareIce.CelisoTranspose.SquareOrbit.e0) 0)) = 1 := by
  unfold observableCoarse
  rw [cumulative_oneByOne_cellData_eq_zero_sample]
  rw [show (0 : Rect.Face (squareRect 1 h1) → ℝ) = (fun _ => 0) from rfl]
  simpa using FiniteCell.CellIsotropy.grid_coarseQuadratic_zero
    (squareRect 1 h1) 1 one_pos
    (pair (SquareIce.CelisoTranspose.SquareOrbit.e0) 0)

/-- The old/new scalar cell coefficients used below. -/
noncomputable abbrev oldTwoByTwoMatrix (h2 : 0 < 2) :=
  cumulativeNormalizedMeanCellMatrix FiniteOrbitExample.model
    orbitOddFiniteField 0 0 h2 1 one_pos

noncomputable abbrev newOneByOneMatrix (h1 : 0 < 1) :=
  cumulativeNormalizedMeanCellMatrix FiniteOrbitExample.model
    orbitOddFiniteField 1 0 h1 1 one_pos

/-- The new mean pure-potential coefficient is exactly one. -/
theorem cumulativeNormalized_oneByOne_pp_eq_one (h1 : 0 < 1) :
    meanCellPP00 (newOneByOneMatrix h1) = 1 := by
  let U := squareRect 1 h1
  let P : Datum2 := pair (SquareIce.CelisoTranspose.SquareOrbit.e0) 0
  let H := cumulativeNormalizedPhaseObservable FiniteOrbitExample.model
    orbitOddFiniteField 1 0
  let f := fun (θ : GridOffset U) (ω : Environment) =>
    inner ℝ P (observableCoarse H U 1 one_pos θ 0 ω P)
  let _ : IsProbabilityMeasure (offsetLaw U) := by
    unfold offsetLaw
    infer_instance
  have hpoint (θ : GridOffset U) (z : Vertex 4) : f θ (sampleEnv z) = 1 := by
    exact cumulative_oneByOne_pp_sample h1 θ z
  have hmap (θ : GridOffset U) :
      (∫ ω, f θ ω ∂FiniteOrbitExample.model.π) = 1 := by
    change (∫ ω, f θ ω ∂orbitMeasure) = 1
    rw [orbitMeasure, integral_map measurable_sampleEnv.aemeasurable
      (FiniteOrbitExample.OriginalCell.orbit_aestronglyMeasurable _)]
    rw [integral_congr_ae (ae_of_all _ (hpoint θ))]
    simp
  change (∫ θ, ∫ ω, f θ ω ∂FiniteOrbitExample.model.π ∂offsetLaw U) = 1
  simp_rw [hmap]
  simp

/-- The new one-cell defect is exactly zero, not merely nonnegative. -/
theorem cumulativeNormalized_oneByOne_defect_eq_zero (h1 : 0 < 1) :
    meanCellDefect (newOneByOneMatrix h1) = 0 := by
  rw [meanCellDefect, meanCellPressure, cumulativeNormalized_oneByOne_pp_eq_one,
    cumulativeNormalized_oneByOne_qq_eq_one]
  norm_num

/-- Main evaluated two-scale response. Besides the previously known current
mismatch, this gives the exact new potential/defect values, the mixed
potential contribution, and explicit lower bounds for all three nonzero
quantities. -/
theorem actual_two_scale_evaluated_mixed_obstruction (h2 : 0 < 2) (h1 : 0 < 1) :
    let M₀ := oldTwoByTwoMatrix h2
    let M := newOneByOneMatrix h1
    let q := meanCellQQ00 M₀
    let c := oldScaleCurrentResidual M₀ M
    meanCellPP00 M = 1 ∧ meanCellQQ00 M = 1 ∧ meanCellDefect M = 0 ∧
    q * c = 1 - q ∧
    oldScaleEquatorResidual M₀ M = q * c ^ 2 ∧
    q * (meanCellPP00 M - meanCellPP00 M₀) = q - 1 - meanCellDefect M₀ / 2 ∧
    q * (meanCellPP00 M - meanCellPP00 M₀) ≤ -(3 / 3968 : ℝ) ∧
    3 / 3968 ≤ |q * (meanCellPP00 M - meanCellPP00 M₀)| ∧
    meanCellPP00 M - meanCellPP00 M₀ ≤ -(3 / 3965 : ℝ) ∧
    3 / 3965 ≤ |meanCellPP00 M - meanCellPP00 M₀| ∧
    3 / 3965 ≤ c ∧
    9 / (3968 * 3965 : ℝ) ≤ oldScaleEquatorResidual M₀ M := by
  dsimp only
  let M₀ := oldTwoByTwoMatrix h2
  let M := newOneByOneMatrix h1
  let q := meanCellQQ00 M₀
  let c := oldScaleCurrentResidual M₀ M
  have hp : meanCellPP00 M = 1 := cumulativeNormalized_oneByOne_pp_eq_one h1
  have hqnew : meanCellQQ00 M = 1 := cumulativeNormalized_oneByOne_qq_eq_one
    FiniteOrbitExample.model orbitOddFiniteField 1 0 h1
  have hd : meanCellDefect M = 0 := cumulativeNormalized_oneByOne_defect_eq_zero h1
  have hqpos : 0 < q := cumulativeNormalizedMeanCellMatrix_qq00_pos
    FiniteOrbitExample.model orbitOddFiniteField 0 0 h2 1 one_pos
  have hqle : q ≤ 3965 / 3968 := cumulativeNormalized_cutoffZero_twoByTwo_qq_le h2
  have hd₀ : 0 ≤ meanCellDefect M₀ := cumulativeNormalizedMeanCellDefect_nonneg
    FiniteOrbitExample.model orbitOddFiniteField 0 0 h2 1 one_pos
  have hprod : 1 ≤ meanCellPP00 M₀ * q := by
    have h := hd₀
    change 0 ≤ 2 * (meanCellPP00 M₀ * q - 1) at h
    linarith
  have hp₀ : 1 / q ≤ meanCellPP00 M₀ := by
    apply (div_le_iff₀ hqpos).2
    exact hprod
  have hbase := actual_two_scale_flux_current_and_equator h2 h1
  dsimp only at hbase
  rcases hbase with ⟨_, _, hflux, _, hc, hclower, _⟩
  change oldScaleFlux M₀ M = q⁻¹ at hflux
  change c = (1 - q) / q at hc
  change 3 / 3965 ≤ c at hclower
  have hcpos : 0 < c := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 3965) hclower
  have hqc : q * c = 1 - q := by
    rw [hc]
    field_simp [hqpos.ne']
  have he : oldScaleEquatorResidual M₀ M = q * c ^ 2 := by
    rw [oldScaleEquatorResidual_eq_defect_add_current_sq_div_flux
      M₀ M hqpos.ne' (by rw [hflux]; exact inv_ne_zero hqpos.ne')]
    rw [hd, hflux]
    change (0 / 2 + c ^ 2) / q⁻¹ = q * c ^ 2
    field_simp [hqpos.ne']
    ring
  have hmixed : q * (meanCellPP00 M - meanCellPP00 M₀) =
      q - 1 - meanCellDefect M₀ / 2 := by
    rw [hp]
    change q * (1 - meanCellPP00 M₀) =
      q - 1 - (2 * (meanCellPP00 M₀ * q - 1)) / 2
    ring
  have hmixupper : q * (meanCellPP00 M - meanCellPP00 M₀) ≤ -(3 / 3968 : ℝ) := by
    rw [hmixed]
    linarith
  have hmixneg : q * (meanCellPP00 M - meanCellPP00 M₀) < 0 :=
    hmixupper.trans_lt (by norm_num)
  have hmixabs : 3 / 3968 ≤ |q * (meanCellPP00 M - meanCellPP00 M₀)| := by
    rw [abs_of_neg hmixneg]
    linarith
  have hgap : meanCellPP00 M - meanCellPP00 M₀ ≤ -(3 / 3965 : ℝ) := by
    rw [hp]
    have hδ : 1 - meanCellPP00 M₀ ≤ -c := by
      have hc' : c = 1 / q - 1 := by
        rw [hc]
        field_simp [hqpos.ne']
      rw [hc']
      linarith
    exact hδ.trans (neg_le_neg hclower)
  have hgapneg : meanCellPP00 M - meanCellPP00 M₀ < 0 :=
    hgap.trans_lt (by norm_num)
  have hgapabs : 3 / 3965 ≤ |meanCellPP00 M - meanCellPP00 M₀| := by
    rw [abs_of_neg hgapneg]
    linarith
  have hone_sub_q : 3 / 3968 ≤ 1 - q := by linarith
  have helower : 9 / (3968 * 3965 : ℝ) ≤ oldScaleEquatorResidual M₀ M := by
    rw [he, show q * c ^ 2 = (q * c) * c by ring, hqc]
    have hmul := mul_le_mul hone_sub_q hclower (by norm_num)
      (by linarith : (0 : ℝ) ≤ 1 - q)
    have hnum : 9 / (3968 * 3965 : ℝ) = (3 / 3968) * (3 / 3965) := by norm_num
    exact hnum.trans_le hmul
  exact ⟨hp, hqnew, hd, hqc, he, hmixed, hmixupper, hmixabs,
    hgap, hgapabs, hclower, helower⟩

end
end SquareIce.ChangingScaleActualMixedObstruction
