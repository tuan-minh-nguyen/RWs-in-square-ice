import SquareIce.Probability.ContinuousCorrectedNaturalMartingale
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Countable-valued optional sampling of the natural corrected path

The continuous corrected trajectory is sampled at genuine stopping times of its
own natural filtration.  All times are bounded by a deterministic horizon and
have countable range, exactly the hypotheses of Mathlib's continuous-index
optional-sampling theorem.  The conclusions concern the literal continuous
corrected process, including its unfinished current correction; they are not
statements about the completed-arrival subprocess.

The stopped second moment is controlled by the second moment at the
deterministic horizon.  For ordered stopping times, the stopped increment is
centred on the earlier stopping past.  No normalized bracket, Aldous condition,
or tightness assertion is made.
-/

open Filter Function MeasurableSpace MeasureTheory Set
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

/-- Optional sampling at one bounded countable-valued stopping time of the
actual continuous corrected path's natural filtration. -/
theorem stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hτcount : (Set.range τ).Countable) :
    stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) τ =ᵐ[independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      (fun z => continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (T : ℝ)) | hτ.measurableSpace] := by
  let P := independentQuenchedLaw ω start
  have hmτ : hτ.measurableSpace ≤ (inferInstance : MeasurableSpace QuenchedSpace) :=
    hτ.measurableSpace_le_of_le hτT
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmτ) := isFiniteMeasure_trim hmτ
  let _ : SigmaFinite (P.trim hmτ) := inferInstance
  exact Martingale.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
    (martingale_realizedContinuousCorrectedProcess_natural i F ω start) hτ hτT hτcount

/-- Ordered optional sampling for the actual natural continuous corrected
trajectory, retaining both genuine stopping-time sigma-algebras. -/
theorem stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp_stoppedValue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (correctedNaturalFiltration i F ω start) σ)
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hσcount : (Set.range σ).Countable) (hτcount : (Set.range τ).Countable) :
    stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) σ =ᵐ[independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ | hσ.measurableSpace] := by
  let P := independentQuenchedLaw ω start
  have hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0) :=
    fun z => (hστ z).trans (hτT z)
  have hmσ : hσ.measurableSpace ≤ (inferInstance : MeasurableSpace QuenchedSpace) :=
    hσ.measurableSpace_le_of_le hσT
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmσ) := isFiniteMeasure_trim hmσ
  let _ : SigmaFinite (P.trim hmσ) := inferInstance
  exact Martingale.stoppedValue_ae_eq_condExp_of_le_of_countable_range
    (martingale_realizedContinuousCorrectedProcess_natural i F ω start) hτ hσ hστ hτT
      hτcount hσcount

/-- A bounded countable-valued natural stopped value belongs to `L²`.  The
unfinished correction is included because the sampled process is the literal
continuous corrected trajectory. -/
theorem memLp_stoppedValue_realizedContinuousCorrectedProcess_two
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hτcount : (Set.range τ).Countable) :
    MemLp (stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) τ) 2 (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  have hmτ : hτ.measurableSpace ≤ (inferInstance : MeasurableSpace QuenchedSpace) :=
    hτ.measurableSpace_le_of_le hτT
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmτ) := isFiniteMeasure_trim hmτ
  let _ : SigmaFinite (P.trim hmτ) := inferInstance
  have hcond : MemLp (P[(fun z => continuousCorrectedProcess
      (realizedJumpClock z.1) i F ω start z.2 (T : ℝ)) |
      hτ.measurableSpace]) 2 P :=
    (memLp_realizedContinuousCorrectedProcess_two i F ω start T).condExp (by norm_num)
  exact MemLp.ae_eq
    (stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp
      i F ω start hτ hτT hτcount).symm hcond

/-- Integrability of a bounded countable-valued natural stopped value. -/
theorem integrable_stoppedValue_realizedContinuousCorrectedProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hτcount : (Set.range τ).Countable) :
    Integrable (stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) τ) (independentQuenchedLaw ω start) := by
  exact (memLp_stoppedValue_realizedContinuousCorrectedProcess_two
    i F ω start hτ hτT hτcount).integrable one_le_two

/-- Optional sampling preserves the exact stopped expectation at the natural
horizon; no terminal approximation or vanished-residue premise is used. -/
theorem integral_stoppedValue_realizedContinuousCorrectedProcess_eq
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hτcount : (Set.range τ).Countable) :
    (∫ z, stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) τ z ∂independentQuenchedLaw ω start) =
    ∫ z, continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (T : ℝ) ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  have hmτ : hτ.measurableSpace ≤ (inferInstance : MeasurableSpace QuenchedSpace) :=
    hτ.measurableSpace_le_of_le hτT
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmτ) := isFiniteMeasure_trim hmτ
  let _ : SigmaFinite (P.trim hmτ) := inferInstance
  change (∫ z, stoppedValue X τ z ∂P) = ∫ z, X T z ∂P
  calc
    _ = ∫ z, P[X T | hτ.measurableSpace] z ∂P := integral_congr_ae
      (stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp
        i F ω start hτ hτT hτcount)
    _ = _ := integral_condExp hmτ

/-- The stopped increment between two ordered countable-valued natural times
has conditional mean zero on the earlier stopping-time past. -/
theorem condExp_stoppedValue_realizedContinuousCorrectedProcess_sub_natural
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (correctedNaturalFiltration i F ω start) σ)
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hσcount : (Set.range σ).Countable) (hτcount : (Set.range τ).Countable) :
    (independentQuenchedLaw ω start)[
      (stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ) -
      (stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) σ) | hσ.measurableSpace] =ᵐ[
      independentQuenchedLaw ω start] 0 := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  have hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0) := fun z => (hστ z).trans (hτT z)
  have hmσ : hσ.measurableSpace ≤ (inferInstance : MeasurableSpace QuenchedSpace) :=
    hσ.measurableSpace_le_of_le hσT
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmσ) := isFiniteMeasure_trim hmσ
  let _ : SigmaFinite (P.trim hmσ) := inferInstance
  have hY : Integrable (stoppedValue X τ) P :=
    integrable_stoppedValue_realizedContinuousCorrectedProcess
      i F ω start hτ hτT hτcount
  have hZ : Integrable (stoppedValue X σ) P :=
    integrable_stoppedValue_realizedContinuousCorrectedProcess
      i F ω start hσ hσT hσcount
  have hoptional : stoppedValue X σ =ᵐ[P] P[stoppedValue X τ | hσ.measurableSpace] :=
    stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp_stoppedValue
      i F ω start hσ hτ hστ hτT hσcount hτcount
  have hZpast : AEStronglyMeasurable[hσ.measurableSpace] (stoppedValue X σ) P :=
    (stronglyMeasurable_condExp (μ := P) (m := hσ.measurableSpace)
      (f := stoppedValue X τ)).aestronglyMeasurable.congr hoptional.symm
  have hself : P[stoppedValue X σ | hσ.measurableSpace] =ᵐ[P] stoppedValue X σ :=
    condExp_of_aestronglyMeasurable' hmσ hZpast hZ
  have hsub := condExp_sub hY hZ hσ.measurableSpace
  filter_upwards [hsub, hoptional, hself] with z hz hoz hsz
  simp only [Pi.sub_apply, Pi.zero_apply] at hz ⊢
  rw [hz, hsz, ← hoz, sub_self]

/-- The stopped natural-path second moment is bounded by the terminal
fixed-time second moment, without a completed-arrival approximation. -/
theorem integral_normSq_stoppedValue_realizedContinuousCorrectedProcess_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hτcount : (Set.range τ).Countable) :
    (∫ z, Complex.normSq (stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ z) ∂independentQuenchedLaw ω start) ≤
    ∫ z, Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (T : ℝ)) ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  have hmτ : hτ.measurableSpace ≤ (inferInstance : MeasurableSpace QuenchedSpace) :=
    hτ.measurableSpace_le_of_le hτT
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmτ) := isFiniteMeasure_trim hmτ
  let _ : SigmaFinite (P.trim hmτ) := inferInstance
  have hXT : MemLp (X T) 2 P := memLp_realizedContinuousCorrectedProcess_two i F ω start T
  have hnorm : Integrable (fun z => ‖X T z‖ ^ (2 : ℝ)) P := by
    simpa using hXT.integrable_norm_rpow (p := 2) (by norm_num) (by norm_num)
  have hcond := integral_norm_condExp_rpow_le
    (μ := P) (m := hτ.measurableSpace) (by norm_num : (1 : ℝ) ≤ 2) hnorm
  have hstop := stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp
    i F ω start hτ hτT hτcount
  change (∫ z, Complex.normSq (stoppedValue X τ z) ∂P) ≤ ∫ z, Complex.normSq (X T z) ∂P
  have hsq : (fun z => Complex.normSq (stoppedValue X τ z)) =ᵐ[P]
      (fun z => Complex.normSq (P[X T | hτ.measurableSpace] z)) := by
    filter_upwards [hstop] with z hz
    rw [hz]
  rw [integral_congr_ae hsq]
  simpa only [Complex.normSq_eq_norm_sq, Real.rpow_two] using hcond


/-- The stopped mixed product coalesces to the earlier stopped second moment.
The proof uses the actual earlier stopping past and conditional pull-out; it
assumes neither independence nor a completed-arrival representation. -/
theorem integral_stoppedValue_realizedContinuousCorrectedProcess_mul_conj_eq
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (correctedNaturalFiltration i F ω start) σ)
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hσcount : (Set.range σ).Countable) (hτcount : (Set.range τ).Countable) :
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
  have hY : MemLp Y 2 P := memLp_stoppedValue_realizedContinuousCorrectedProcess_two
    i F ω start hτ hτT hτcount
  have hZ : MemLp Z 2 P := memLp_stoppedValue_realizedContinuousCorrectedProcess_two
    i F ω start hσ hσT hσcount
  have hZstar : MemLp (fun z => conj (Z z)) 2 P := by
    change MemLp (star Z) 2 P
    exact hZ.star
  have hprod : Integrable (fun z => Y z * conj (Z z)) P := hY.integrable_mul hZstar
  have hoptional : Z =ᵐ[P] P[Y | hσ.measurableSpace] :=
    stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp_stoppedValue
      i F ω start hσ hτ hστ hτT hσcount hτcount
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

/-- **Exact stopped-increment second moment of the natural continuous path.**
Optional sampling cancels the mixed product, leaving the difference of the two
stopped second moments.  The unfinished current residue is still inside both
sampled path values and is never set to zero. -/
theorem integral_normSq_stoppedValue_realizedContinuousCorrectedProcess_sub
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (correctedNaturalFiltration i F ω start) σ)
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hσcount : (Set.range σ).Countable) (hτcount : (Set.range τ).Countable) :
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
  have hY : MemLp Y 2 P := memLp_stoppedValue_realizedContinuousCorrectedProcess_two
    i F ω start hτ hτT hτcount
  have hZ : MemLp Z 2 P := memLp_stoppedValue_realizedContinuousCorrectedProcess_two
    i F ω start hσ hσT hσcount
  have hYsq : Integrable (fun z => Complex.normSq (Y z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hY.integrable_norm_pow (by norm_num)
  have hZsq : Integrable (fun z => Complex.normSq (Z z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hZ.integrable_norm_pow (by norm_num)
  have hZstar : MemLp (fun z => conj (Z z)) 2 P := by
    change MemLp (star Z) 2 P
    exact hZ.star
  have hprod : Integrable (fun z => Y z * conj (Z z)) P := hY.integrable_mul hZstar
  have hcrossC := integral_stoppedValue_realizedContinuousCorrectedProcess_mul_conj_eq
    i F ω start hσ hτ hστ hτT hσcount hτcount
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

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
