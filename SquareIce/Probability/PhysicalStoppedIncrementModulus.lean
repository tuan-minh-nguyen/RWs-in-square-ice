/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ContinuousCorrectedNaturalArbitraryOptionalSampling
import SquareIce.Probability.CorrectedNaturalArbitraryStoppedFourth
import SquareIce.Probability.CorrectedNaturalProjectedResidueVersion

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Arbitrary stopped increments of the actual corrected process

The exact stopped-increment second-moment identity is extended from
countable-range times to every bounded stopping time of the corrected natural
filtration. Optional sampling cancels the mixed term; the unfinished current
correction remains inside both sampled values.

No lag-smallness, normalized Aldous condition, tightness, FCLT or QIP is
asserted. Later results retain the complete occupied/current/unfinished
correction rather than setting it to zero.
-/

open Filter Function MeasurableSpace MeasureTheory Set TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.PhysicalStoppedIncrementModulus

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.CorrectedNaturalJointRawExitStopped
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquare
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedResidueVersion

/-- Arbitrary bounded stopped values of the actual corrected coordinate are
square integrable. This is the `L²` form of the existing terminal fourth
moment bound; no countable-range premise is needed. -/
theorem memLp_stoppedValue_realizedContinuousCorrectedProcess_two_arbitrary
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    MemLp (stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) τ) 2 (independentQuenchedLaw ω start) := by
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  apply (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_stoppedValue_realizedContinuousCorrectedProcess
      i F ω start hτ hτT)).2
  simpa only [Complex.normSq_eq_norm_sq] using
    integrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_normSq
      i F ω start hτ hτT

/-- **Exact arbitrary-stopped mixed product.** The earlier stopped value is
pulled out of conditional expectation on its actual corrected-natural past.
Neither spatial independence nor a countable range is assumed. -/
theorem integral_stoppedValue_realizedContinuousCorrectedProcess_mul_conj_eq_arbitrary
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (correctedNaturalFiltration i F ω start) σ)
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    (∫ z, stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ z *
      conj (stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) σ z) ∂independentQuenchedLaw ω start) =
      ((∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) σ z)
        ∂independentQuenchedLaw ω start : ℝ) : ℂ) := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let Y := stoppedValue X τ
  let Z := stoppedValue X σ
  have hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0) := fun z => (hστ z).trans (hτT z)
  have hmσ : hσ.measurableSpace ≤ (inferInstance : MeasurableSpace QuenchedSpace) :=
    hσ.measurableSpace_le_of_le hσT
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmσ) := isFiniteMeasure_trim hmσ
  let _ : SigmaFinite (P.trim hmσ) := inferInstance
  have hY : MemLp Y 2 P :=
    memLp_stoppedValue_realizedContinuousCorrectedProcess_two_arbitrary
      i F ω start hτ hτT
  have hZ : MemLp Z 2 P :=
    memLp_stoppedValue_realizedContinuousCorrectedProcess_two_arbitrary
      i F ω start hσ hσT
  have hZstar : MemLp (fun z => conj (Z z)) 2 P := by
    change MemLp (star Z) 2 P
    exact hZ.star
  have hprod : Integrable (fun z => Y z * conj (Z z)) P := hY.integrable_mul hZstar
  have hoptional : Z =ᵐ[P] P[Y | hσ.measurableSpace] :=
    stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp_stoppedValue_arbitrary
      i F ω start hσ hτ hστ hτT
  have hZscalarPast : AEStronglyMeasurable[hσ.measurableSpace] Z P :=
    (stronglyMeasurable_condExp (μ := P) (m := hσ.measurableSpace)
      (f := Y)).aestronglyMeasurable.congr hoptional.symm
  have hZpast : AEStronglyMeasurable[hσ.measurableSpace] (fun z => conj (Z z)) P := by
    change AEStronglyMeasurable[hσ.measurableSpace] (star Z) P
    exact Complex.continuous_conj.comp_aestronglyMeasurable hZscalarPast
  have hpull := condExp_bilin_of_aestronglyMeasurable_right
    (μ := P) (m := hσ.measurableSpace) (ContinuousLinearMap.mul ℝ ℂ)
    hZpast hprod (hY.integrable one_le_two)
  have hcond : P[fun z => Y z * conj (Z z) | hσ.measurableSpace] =ᵐ[P]
      fun z => Z z * conj (Z z) := by
    filter_upwards [hpull, hoptional] with z hz hoz
    change P[fun z => Y z * conj (Z z) | hσ.measurableSpace] z =
      P[Y | hσ.measurableSpace] z * conj (Z z) at hz
    rw [hz, ← hoz]
  change (∫ z, Y z * conj (Z z) ∂P) = _
  calc
    _ = ∫ z, P[fun z => Y z * conj (Z z) | hσ.measurableSpace] z ∂P :=
      (integral_condExp hmσ).symm
    _ = ∫ z, Z z * conj (Z z) ∂P := integral_congr_ae hcond
    _ = ((∫ z, Complex.normSq (Z z) ∂P : ℝ) : ℂ) := by
      simp only [Complex.mul_conj]
      exact integral_ofReal

/-- **Exact second moment of an arbitrary bounded stopped increment.** This
removes the countable-range restriction from the existing natural-path
identity while retaining the literal corrected values and their unfinished
current terms. -/
theorem integral_normSq_stoppedValue_realizedContinuousCorrectedProcess_sub_arbitrary
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (correctedNaturalFiltration i F ω start) σ)
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    (∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) τ z -
      stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) σ z) ∂independentQuenchedLaw ω start) =
    (∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) τ z) ∂independentQuenchedLaw ω start) -
    ∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) σ z) ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let Y := stoppedValue X τ
  let Z := stoppedValue X σ
  have hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0) := fun z => (hστ z).trans (hτT z)
  have hY : MemLp Y 2 P :=
    memLp_stoppedValue_realizedContinuousCorrectedProcess_two_arbitrary
      i F ω start hτ hτT
  have hZ : MemLp Z 2 P :=
    memLp_stoppedValue_realizedContinuousCorrectedProcess_two_arbitrary
      i F ω start hσ hσT
  have hYsq : Integrable (fun z => Complex.normSq (Y z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hY.integrable_norm_pow (by norm_num)
  have hZsq : Integrable (fun z => Complex.normSq (Z z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hZ.integrable_norm_pow (by norm_num)
  have hZstar : MemLp (fun z => conj (Z z)) 2 P := by
    change MemLp (star Z) 2 P
    exact hZ.star
  have hprod : Integrable (fun z => Y z * conj (Z z)) P := hY.integrable_mul hZstar
  have hcrossC := integral_stoppedValue_realizedContinuousCorrectedProcess_mul_conj_eq_arbitrary
    i F ω start hσ hτ hστ hτT
  change (∫ z, Y z * conj (Z z) ∂P) =
    ((∫ z, Complex.normSq (Z z) ∂P : ℝ) : ℂ) at hcrossC
  have hcross : (∫ z, (Y z * conj (Z z)).re ∂P) = ∫ z, Complex.normSq (Z z) ∂P := by
    calc
      _ = (∫ z, Y z * conj (Z z) ∂P).re := integral_re hprod
      _ = _ := by rw [hcrossC]; rfl
  change (∫ z, Complex.normSq (Y z - Z z) ∂P) =
    (∫ z, Complex.normSq (Y z) ∂P) - ∫ z, Complex.normSq (Z z) ∂P
  calc
    _ = ∫ z, (Complex.normSq (Y z) + Complex.normSq (Z z) -
        2 * (Y z * conj (Z z)).re) ∂P := by
      apply integral_congr_ae
      filter_upwards with z
      exact Complex.normSq_sub _ _
    _ = (∫ z, Complex.normSq (Y z) ∂P) + (∫ z, Complex.normSq (Z z) ∂P) -
        2 * ∫ z, (Y z * conj (Z z)).re ∂P := by
      rw [integral_sub (μ := P)
          (f := fun z => Complex.normSq (Y z) + Complex.normSq (Z z))
          (g := fun z => 2 * (Y z * conj (Z z)).re)
          (hYsq.add hZsq) (hprod.re.const_mul 2),
        integral_add hYsq hZsq, integral_const_mul]
    _ = _ := by rw [hcross]; ring

/-- Square integrability of the full corrected vector at an arbitrary bounded
joint-natural stopping time.  The proof uses the actual stopped-vector fourth
moment dominant, not independent coordinates. -/
theorem memLp_stoppedValue_realizedCorrectedVectorProcess_two_joint_arbitrary
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    MemLp (stoppedValue (realizedCorrectedVectorProcess F ω start) τ) 2
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let V := realizedCorrectedVectorProcess F ω start
  have hself : stoppedValue (stoppedProcess V τ) τ = stoppedValue V τ := by
    funext z
    rw [stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_jointExit
      F ω start hτT]
    simp only [min_self, V]
  have hmeas : AEStronglyMeasurable (stoppedValue V τ) P := by
    rw [← hself]
    exact aestronglyMeasurable_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_jointExit
      F ω start hτ hτ hτT
  have hfourth : Integrable (fun z => ‖stoppedValue V τ z‖ ^ 4) P := by
    rw [← hself]
    exact integrable_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_fourth_jointExit
      F ω start hτ hτ hτT
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  apply ((integrable_const 1).add hfourth).mono' (hmeas.norm.pow 2)
  filter_upwards with z
  simp only [Pi.add_apply, Pi.pow_apply, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) 2)]
  nlinarith [sq_nonneg (‖stoppedValue V τ z‖ ^ 2 - 1)]

/-- Coordinate square integrability at a joint-natural optional time. -/
theorem memLp_stoppedValue_realizedContinuousCorrectedProcess_two_joint_arbitrary
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    MemLp (stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) τ) 2 (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let V := realizedCorrectedVectorProcess F ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let L : EuclideanSpace ℂ Axis →L[ℝ] ℂ :=
    PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i
  have hV : MemLp (stoppedValue V τ) 2 P :=
    memLp_stoppedValue_realizedCorrectedVectorProcess_two_joint_arbitrary
      F ω start hτ hτT
  have hL : MemLp (L ∘ stoppedValue V τ) 2 P := by
    apply hV.of_le_mul (L.continuous.comp_aestronglyMeasurable hV.aestronglyMeasurable)
    filter_upwards with z
    exact L.le_opNorm (stoppedValue V τ z)
  exact hL

/-- Ordered arbitrary optional sampling of one corrected coordinate on the
full two-axis natural filtration.  The vector optional-sampling theorem is
projected through its continuous coordinate map; no enlargement of a
coordinate martingale after the fact is used. -/
theorem stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp_stoppedValue_joint_arbitrary
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) σ)
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) σ =ᵐ[independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ | hσ.measurableSpace] := by
  let P := independentQuenchedLaw ω start
  let V := realizedCorrectedVectorProcess F ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let L : EuclideanSpace ℂ Axis →L[ℝ] ℂ :=
    PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i
  have hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0) := fun z => (hστ z).trans (hτT z)
  have hmσ : hσ.measurableSpace ≤ (inferInstance : MeasurableSpace QuenchedSpace) :=
    hσ.measurableSpace_le_of_le hσT
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmσ) := isFiniteMeasure_trim hmσ
  let _ : SigmaFinite (P.trim hmσ) := inferInstance
  have hY : MemLp (stoppedValue V τ) 2 P :=
    memLp_stoppedValue_realizedCorrectedVectorProcess_two_joint_arbitrary
      F ω start hτ hτT
  have hcomm := L.comp_condExp_comm (m := hσ.measurableSpace)
    (hY.integrable one_le_two)
  have hoptional := stoppedValue_realizedCorrectedVectorProcess_ae_eq_condExp_stoppedValue_jointExit
    F ω start hσ hτ hστ hτT
  change stoppedValue X σ =ᵐ[P] P[stoppedValue X τ | hσ.measurableSpace]
  filter_upwards [hoptional, hcomm] with z hz hc
  have hz' := congrArg (fun y : EuclideanSpace ℂ Axis => y i) hz
  have hc' := hc
  change stoppedValue X σ z = P[stoppedValue X τ | hσ.measurableSpace] z
  calc
    stoppedValue X σ z = (stoppedValue V σ z) i := rfl
    _ = (P[stoppedValue V τ | hσ.measurableSpace] z) i := hz'
    _ = (L ∘ P[stoppedValue V τ | hσ.measurableSpace]) z := rfl
    _ = P[L ∘ stoppedValue V τ | hσ.measurableSpace] z := hc'
    _ = P[stoppedValue X τ | hσ.measurableSpace] z := by rfl

/-- Exact arbitrary stopped increment second moment on the **joint** corrected
natural filtration. -/
theorem integral_normSq_stoppedValue_realizedContinuousCorrectedProcess_sub_joint_arbitrary
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) σ)
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    (∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) τ z -
      stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) σ z) ∂independentQuenchedLaw ω start) =
    (∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) τ z) ∂independentQuenchedLaw ω start) -
    ∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) σ z) ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let Y := stoppedValue X τ
  let Z := stoppedValue X σ
  have hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0) := fun z => (hστ z).trans (hτT z)
  have hmσ : hσ.measurableSpace ≤ (inferInstance : MeasurableSpace QuenchedSpace) :=
    hσ.measurableSpace_le_of_le hσT
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmσ) := isFiniteMeasure_trim hmσ
  let _ : SigmaFinite (P.trim hmσ) := inferInstance
  have hY : MemLp Y 2 P :=
    memLp_stoppedValue_realizedContinuousCorrectedProcess_two_joint_arbitrary
      i F ω start hτ hτT
  have hZ : MemLp Z 2 P :=
    memLp_stoppedValue_realizedContinuousCorrectedProcess_two_joint_arbitrary
      i F ω start hσ hσT
  have hYsq : Integrable (fun z => Complex.normSq (Y z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hY.integrable_norm_pow (by norm_num)
  have hZsq : Integrable (fun z => Complex.normSq (Z z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hZ.integrable_norm_pow (by norm_num)
  have hZstar : MemLp (fun z => conj (Z z)) 2 P := by
    change MemLp (star Z) 2 P
    exact hZ.star
  have hprod : Integrable (fun z => Y z * conj (Z z)) P := hY.integrable_mul hZstar
  have hoptional : Z =ᵐ[P] P[Y | hσ.measurableSpace] :=
    stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp_stoppedValue_joint_arbitrary
      i F ω start hσ hτ hστ hτT
  have hZscalarPast : AEStronglyMeasurable[hσ.measurableSpace] Z P :=
    (stronglyMeasurable_condExp (μ := P) (m := hσ.measurableSpace)
      (f := Y)).aestronglyMeasurable.congr hoptional.symm
  have hZpast : AEStronglyMeasurable[hσ.measurableSpace] (fun z => conj (Z z)) P := by
    change AEStronglyMeasurable[hσ.measurableSpace] (star Z) P
    exact Complex.continuous_conj.comp_aestronglyMeasurable hZscalarPast
  have hpull := condExp_bilin_of_aestronglyMeasurable_right
    (μ := P) (m := hσ.measurableSpace) (ContinuousLinearMap.mul ℝ ℂ)
    hZpast hprod (hY.integrable one_le_two)
  have hcond : P[fun z => Y z * conj (Z z) | hσ.measurableSpace] =ᵐ[P]
      fun z => Z z * conj (Z z) := by
    filter_upwards [hpull, hoptional] with z hz hoz
    change P[fun z => Y z * conj (Z z) | hσ.measurableSpace] z =
      P[Y | hσ.measurableSpace] z * conj (Z z) at hz
    rw [hz, ← hoz]
  have hcrossC : (∫ z, Y z * conj (Z z) ∂P) =
      ((∫ z, Complex.normSq (Z z) ∂P : ℝ) : ℂ) := by
    calc
      _ = ∫ z, P[fun z => Y z * conj (Z z) | hσ.measurableSpace] z ∂P :=
        (integral_condExp hmσ).symm
      _ = ∫ z, Z z * conj (Z z) ∂P := integral_congr_ae hcond
      _ = ((∫ z, Complex.normSq (Z z) ∂P : ℝ) : ℂ) := by
        simp only [Complex.mul_conj]
        exact integral_ofReal
  have hcross : (∫ z, (Y z * conj (Z z)).re ∂P) = ∫ z, Complex.normSq (Z z) ∂P := by
    calc
      _ = (∫ z, Y z * conj (Z z) ∂P).re := integral_re hprod
      _ = _ := by rw [hcrossC]; rfl
  change (∫ z, Complex.normSq (Y z - Z z) ∂P) =
    (∫ z, Complex.normSq (Y z) ∂P) - ∫ z, Complex.normSq (Z z) ∂P
  calc
    _ = ∫ z, (Complex.normSq (Y z) + Complex.normSq (Z z) -
        2 * (Y z * conj (Z z)).re) ∂P := by
      apply integral_congr_ae
      filter_upwards with z
      exact Complex.normSq_sub _ _
    _ = (∫ z, Complex.normSq (Y z) ∂P) + (∫ z, Complex.normSq (Z z) ∂P) -
        2 * ∫ z, (Y z * conj (Z z)).re ∂P := by
      rw [integral_sub (μ := P)
          (f := fun z => Complex.normSq (Y z) + Complex.normSq (Z z))
          (g := fun z => 2 * (Y z * conj (Z z)).re)
          (hYsq.add hZsq) (hprod.re.const_mul 2),
        integral_add hYsq hZsq, integral_const_mul]
    _ = _ := by rw [hcross]; ring

/-- **Stopped occupation/residue decomposition on the joint filtration.**
For arbitrary bounded joint-natural optional times, the exact second moment
is the expected increment of the selected physical occupation plus the entire
projected current/unfinished residue. The common right version is used only
for optional sampling; the statement retains the literal canonical projection. -/
theorem integral_normSq_stoppedValue_realizedContinuousCorrectedProcess_sub_arbitrary_eq_occupation_add_projectedResidue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (v : ProjectedResidueRightVersion i F ω start)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) σ)
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    (∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) τ z -
      stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) σ z) ∂independentQuenchedLaw ω start) =
    ∫ z, ((stoppedValue A τ z +
        stoppedValue (jointNaturalCurrentResidueProjection i F ω start) τ z) -
      (stoppedValue A σ z +
        stoppedValue (jointNaturalCurrentResidueProjection i F ω start) σ z))
      ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let Q := jointNaturalCurrentResidueProjection i F ω start
  let K := fittedCompensatedSquareProcess i F ω start A
  let S : (QuenchedSpace → WithTop ℝ≥0) → QuenchedSpace → ℝ :=
    fun ρ z => stoppedValue A ρ z + stoppedValue Q ρ z
  have hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0) := fun z => (hστ z).trans (hτT z)
  have hstop (ρ : QuenchedSpace → WithTop ℝ≥0) (z : QuenchedSpace) :
      stoppedValue K ρ z = Complex.normSq (stoppedValue X ρ z) - S ρ z := by
    simp only [K, S, X, Q, stoppedValue, fittedCompensatedSquareProcess,
      realizedCorrectedVectorProcess]
    ring
  have hYtwo := memLp_stoppedValue_realizedContinuousCorrectedProcess_two_joint_arbitrary
    i F ω start hτ hτT
  have hZtwo := memLp_stoppedValue_realizedContinuousCorrectedProcess_two_joint_arbitrary
    i F ω start hσ hσT
  have hYsq : Integrable (fun z => Complex.normSq (stoppedValue X τ z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hYtwo.integrable_norm_pow (by norm_num)
  have hZsq : Integrable (fun z => Complex.normSq (stoppedValue X σ z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hZtwo.integrable_norm_pow (by norm_num)
  have hKτ : Integrable (stoppedValue K τ) P :=
    integrable_stoppedValue_fittedCompensatedSquareProcess_arbitrary_of_commonVersion
      i F ω start A hApred hAversion hAcont v hτ hτT
  have hKσ : Integrable (stoppedValue K σ) P :=
    integrable_stoppedValue_fittedCompensatedSquareProcess_arbitrary_of_commonVersion
      i F ω start A hApred hAversion hAcont v hσ hσT
  have hSτ : Integrable (S τ) P := by
    apply (hYsq.sub hKτ).congr
    filter_upwards with z
    simp only [Pi.sub_apply]
    rw [hstop]
    ring
  have hSσ : Integrable (S σ) P := by
    apply (hZsq.sub hKσ).congr
    filter_upwards with z
    simp only [Pi.sub_apply]
    rw [hstop]
    ring
  have hKτintegral : (∫ z, stoppedValue K τ z ∂P) =
      (∫ z, Complex.normSq (stoppedValue X τ z) ∂P) - ∫ z, S τ z ∂P := by
    calc
      _ = ∫ z, (Complex.normSq (stoppedValue X τ z) - S τ z) ∂P :=
        integral_congr_ae (Eventually.of_forall (hstop τ))
      _ = _ := integral_sub hYsq hSτ
  have hKσintegral : (∫ z, stoppedValue K σ z ∂P) =
      (∫ z, Complex.normSq (stoppedValue X σ z) ∂P) - ∫ z, S σ z ∂P := by
    calc
      _ = ∫ z, (Complex.normSq (stoppedValue X σ z) - S σ z) ∂P :=
        integral_congr_ae (Eventually.of_forall (hstop σ))
      _ = _ := integral_sub hZsq hSσ
  have hmeanτ : (∫ z, stoppedValue K τ z ∂P) = ∫ z, K T z ∂P :=
    integral_stoppedValue_fittedCompensatedSquareProcess_arbitrary_of_commonVersion
      i F ω start A hApred hAversion hAcont v hτ hτT
  have hmeanσ : (∫ z, stoppedValue K σ z ∂P) = ∫ z, K T z ∂P :=
    integral_stoppedValue_fittedCompensatedSquareProcess_arbitrary_of_commonVersion
      i F ω start A hApred hAversion hAcont v hσ hσT
  rw [integral_normSq_stoppedValue_realizedContinuousCorrectedProcess_sub_joint_arbitrary
    i F ω start hσ hτ hστ hτT]
  change (∫ z, Complex.normSq (stoppedValue X τ z) ∂P) -
      (∫ z, Complex.normSq (stoppedValue X σ z) ∂P) =
    ∫ z, (S τ z - S σ z) ∂P
  calc
    _ = ((∫ z, Complex.normSq (stoppedValue X τ z) ∂P) - ∫ z, S τ z ∂P) -
        ((∫ z, Complex.normSq (stoppedValue X σ z) ∂P) - ∫ z, S σ z ∂P) +
        ((∫ z, S τ z ∂P) - ∫ z, S σ z ∂P) := by ring
    _ = ((∫ z, stoppedValue K τ z ∂P) - ∫ z, stoppedValue K σ z ∂P) +
        ((∫ z, S τ z ∂P) - ∫ z, S σ z ∂P) := by
      rw [hKτintegral, hKσintegral]
    _ = (∫ z, S τ z ∂P) - ∫ z, S σ z ∂P := by
      rw [hmeanτ, hmeanσ]
      ring
    _ = _ := (integral_sub hSτ hSσ).symm

end

end SquareIce.FullPlaneWalk.PhysicalStoppedIncrementModulus
