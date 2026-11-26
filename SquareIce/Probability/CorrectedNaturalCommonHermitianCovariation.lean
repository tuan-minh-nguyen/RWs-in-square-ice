import SquareIce.Probability.CorrectedNaturalMixedPreStopping
import SquareIce.Probability.PhysicalOccupationConditionalDefect

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# A common Hermitian occupation covariation

The mixed all-count cancellation is upgraded in two stages. First the two
completed-arrival residual primitives are sampled at ordered first-arrival
times. The estimates needed for uniform integrability use only the existing
diagonal raw-square and bracket estimates. Secondly (below), the physical
product decomposition and the mixed joint-past cancellation identify the
result with the product minus its occupied Hermitian bracket.

No independence between axes, residual pathwise vanishing, normalized limit,
null completion, or QIP assertion is made.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalCommonHermitianCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensation
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedZeroArrival
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedPreStopping

private theorem uniformIntegrable_add {Ω E ι : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] {μ : Measure Ω} {f g : ι → Ω → E} {p : ℝ≥0∞}
    (hf : UniformIntegrable f p μ) (hg : UniformIntegrable g p μ) (hp : 1 ≤ p) :
    UniformIntegrable (f + g) p μ := by
  refine ⟨fun i => (hf.1 i).add (hg.1 i), hf.2.1.add hg.2.1 hp hf.1 hg.1, ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2.2
  obtain ⟨Cg, hCg⟩ := hg.2.2
  refine ⟨Cf + Cg, fun i => (eLpNorm_add_le (hf.1 i) (hg.1 i) hp).trans ?_⟩
  exact (add_le_add (hCf i) (hCg i)).trans_eq (ENNReal.coe_add _ _).symm

private theorem uniformIntegrable_sub {Ω E ι : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] {μ : Measure Ω} {f g : ι → Ω → E} {p : ℝ≥0∞}
    (hf : UniformIntegrable f p μ) (hg : UniformIntegrable g p μ) (hp : 1 ≤ p) :
    UniformIntegrable (f - g) p μ := by
  refine ⟨fun i => (hf.1 i).sub (hg.1 i), hf.2.1.sub hg.2.1 hp hf.1 hg.1, ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2.2
  obtain ⟨Cg, hCg⟩ := hg.2.2
  refine ⟨Cf + Cg, fun i => (eLpNorm_sub_le (hf.1 i) (hg.1 i) hp).trans ?_⟩
  exact (add_le_add (hCf i) (hCg i)).trans_eq (ENNReal.coe_add _ _).symm

private theorem uniformIntegrable_of_real_norm_dominated
    {Ω E ι : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → Ω → E} {g : ι → Ω → ℝ}
    (hg : UniformIntegrable g 1 μ) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hfg : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ ‖g i x‖) : UniformIntegrable f 1 μ := by
  refine ⟨hf, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hg.2.1 hε
    refine ⟨δ, hδ, fun i s hs hμs => (eLpNorm_mono_ae ?_).trans (hbound i s hs hμs)⟩
    filter_upwards [hfg i] with x hx
    by_cases hxs : x ∈ s
    · simpa only [Set.indicator_of_mem hxs] using hx
    · simp [Set.indicator_of_notMem hxs]
  · obtain ⟨C, hC⟩ := hg.2.2
    exact ⟨C, fun i => (eLpNorm_mono_ae (hfg i)).trans (hC i)⟩

private lemma norm_completedJumpNextHermitianMoment_le_diagonal
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a : ℕ} (p : ((k : ↥(Finset.Iic a)) → ℝ) ×
      ((k : ↥(Finset.Iic a)) → Choice)) :
    ‖completedJumpNextHermitianMoment i j F ω start p‖ ≤
      completedJumpNextSecondMoment i F ω start p +
        completedJumpNextSecondMoment j F ω start p := by
  let Ji : Choice → ℂ := nextCorrectedIncrement i F ω start p.2
  let Jj : Choice → ℂ := nextCorrectedIncrement j F ω start p.2
  let di : ℂ := continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1)
  let dj : ℂ := continuousCorrectedDrift j F ω start (prefixChoices p.2) (a + 1)
  let ν : Measure Choice := nextChoiceKernel ω start a p.2
  have hpoint (c : Choice) : ‖Ji c * conj (Jj c)‖ ≤
      Complex.normSq (Ji c) + Complex.normSq (Jj c) := by
    rw [norm_mul, Complex.norm_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖Ji c‖ - ‖Jj c‖)]
  have hprod : Integrable (fun c => Ji c * conj (Jj c)) ν := Integrable.of_finite
  have hsum : Integrable (fun c => Complex.normSq (Ji c) + Complex.normSq (Jj c)) ν :=
    Integrable.of_finite
  have hJ : ‖∫ c, Ji c * conj (Jj c) ∂ν‖ ≤
      (∫ c, Complex.normSq (Ji c) ∂ν) + ∫ c, Complex.normSq (Jj c) ∂ν := by
    calc
      _ ≤ ∫ c, ‖Ji c * conj (Jj c)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ c, (Complex.normSq (Ji c) + Complex.normSq (Jj c)) ∂ν :=
        integral_mono hprod.norm hsum hpoint
      _ = _ := integral_add Integrable.of_finite Integrable.of_finite
  have hd : ‖((1 / 4 : ℝ) : ℂ) * di * conj dj‖ ≤
      (1 / 4 : ℝ) * (Complex.normSq di + Complex.normSq dj) := by
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    norm_num only
    nlinarith [sq_nonneg (‖di‖ - ‖dj‖)]
  unfold completedJumpNextHermitianMoment completedJumpNextSecondMoment
  calc
    _ ≤ ‖∫ c, Ji c * conj (Jj c) ∂ν‖ +
        ‖((1 / 4 : ℝ) : ℂ) * di * conj dj‖ := norm_add_le _ _
    _ ≤ ((∫ c, Complex.normSq (Ji c) ∂ν) + ∫ c, Complex.normSq (Jj c) ∂ν) +
        (1 / 4 : ℝ) * (Complex.normSq di + Complex.normSq dj) :=
      add_le_add hJ hd
    _ = _ := by ring

private lemma completedHermitianBracketDensity_zero_norm_le
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    ‖completedHermitianBracketDensity i j F ω start 0 z‖ ≤
      completedJumpInitialSecondMoment i F ω start +
        completedJumpInitialSecondMoment j F ω start := by
  rw [completedHermitianBracketDensity_zero]
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let Ji : (ℕ → ℝ) × (ℕ → Choice) → ℂ := fun w =>
    rawContinuousDynkinInnovation w.1 i F ω start w.2 0
  let Jj : (ℕ → ℝ) × (ℕ → Choice) → ℂ := fun w =>
    rawContinuousDynkinInnovation w.1 j F ω start w.2 0
  have hpoint (w : (ℕ → ℝ) × (ℕ → Choice)) : ‖Ji w * conj (Jj w)‖ ≤
      Complex.normSq (Ji w) + Complex.normSq (Jj w) := by
    rw [norm_mul, Complex.norm_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖Ji w‖ - ‖Jj w‖)]
  have hprod : Integrable (fun w => Ji w * conj (Jj w)) P :=
    integrable_rawContinuousDynkinInnovation_mul_conj i j F ω start 0
  have hsqi : Integrable (fun w => Complex.normSq (Ji w)) P := by
    exact integrable_normSq_rawContinuousDynkinInnovation i F ω start 0
  have hsqj : Integrable (fun w => Complex.normSq (Jj w)) P := by
    exact integrable_normSq_rawContinuousDynkinInnovation j F ω start 0
  change ‖∫ w, Ji w * conj (Jj w) ∂P‖ ≤ _
  calc
    _ ≤ ∫ w, ‖Ji w * conj (Jj w)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ w, (Complex.normSq (Ji w) + Complex.normSq (Jj w)) ∂P :=
      integral_mono hprod.norm (hsqi.add hsqj) hpoint
    _ = _ := by
      rw [integral_add hsqi hsqj]
      rfl

private lemma completedHermitianBracketDensity_norm_le
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) :
    (fun z => ‖completedHermitianBracketDensity i j F ω start k z‖) ≤ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      (fun z => completedJumpBracketDensity i F ω start k z +
        completedJumpBracketDensity j F ω start k z) := by
  cases k with
  | zero =>
    apply ae_of_all
    intro z
    exact (completedHermitianBracketDensity_zero_norm_le i j F ω start z).trans_eq rfl
  | succ a =>
    filter_upwards [completedHermitianBracketDensity_succ_ae_eq i j F ω start a] with z hz
    rw [hz]
    exact norm_completedJumpNextHermitianMoment_le_diagonal i j F ω start
      (completedJumpPrefix a z)

/-- The completed Hermitian covariation is dominated by the sum of the two
literal diagonal brackets. This is an AE estimate of conditional-expectation
representatives, not an every-path modification claim. -/
theorem completedJumpHermitianCovariation_norm_le
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) :
    (fun z => ‖completedJumpHermitianCovariation i j F ω start n z‖) ≤ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      (fun z => completedJumpCumulativeBracket i F ω start n z +
        completedJumpCumulativeBracket j F ω start n z) := by
  have hsum (z : (ℕ → ℝ) × (ℕ → Choice)) :
      completedJumpHermitianCovariation i j F ω start n z =
        ∑ k ∈ Finset.range n, completedHermitianBracketDensity i j F ω start k z := by
    unfold completedHermitianBracketDensity
    rw [Finset.sum_range_sub
      (fun k => completedJumpHermitianCovariation i j F ω start k z) n]
    simp only [completedJumpHermitianCovariation_zero, sub_zero]
  filter_upwards [ae_all_iff.2 (completedHermitianBracketDensity_norm_le i j F ω start)]
    with z hz
  rw [hsum]
  calc
    ‖∑ k ∈ Finset.range n, completedHermitianBracketDensity i j F ω start k z‖ ≤
        ∑ k ∈ Finset.range n, ‖completedHermitianBracketDensity i j F ω start k z‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, (completedJumpBracketDensity i F ω start k z +
        completedJumpBracketDensity j F ω start k z) :=
      Finset.sum_le_sum fun k _ => hz k
    _ = completedJumpCumulativeBracket i F ω start n z +
        completedJumpCumulativeBracket j F ω start n z := by
      simp [completedJumpCumulativeBracket, Finset.sum_add_distrib]

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCommonHermitianCovariation


namespace SquareIce.FullPlaneWalk.CorrectedNaturalCommonHermitianCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket

/-- Crossed stopped raw products inherit UI from the two diagonal stopped
raw-square families, using only the pointwise arithmetic-geometric bound. -/
theorem uniformIntegrable_completedJumpStoppedHermitianProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    UniformIntegrable (fun n z =>
      completedJumpStoppedRawProcess i F ω start τ n z *
        conj (completedJumpStoppedRawProcess j F ω start τ n z)) 1
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hi := uniformIntegrable_completedJumpStoppedSquare i F ω start hτ hfin htail
  have hj := uniformIntegrable_completedJumpStoppedSquare j F ω start hτ hfin htail
  have hg : UniformIntegrable (fun n z =>
      Complex.normSq (completedJumpStoppedRawProcess i F ω start τ n z) +
        Complex.normSq (completedJumpStoppedRawProcess j F ω start τ n z)) 1 P := by
    simpa only [P, Pi.add_def] using uniformIntegrable_add hi hj le_rfl
  apply uniformIntegrable_of_real_norm_dominated hg
  · intro n
    have hi2 := memLp_stoppedProcess hτ (memLp_completedJumpRawProcess i F ω start) n
    have hj2 := memLp_stoppedProcess hτ (memLp_completedJumpRawProcess j F ω start) n
    exact (hi2.integrable_mul hj2.star).aestronglyMeasurable
  · intro n
    apply ae_of_all
    intro z
    rw [Real.norm_of_nonneg (add_nonneg (Complex.normSq_nonneg _)
      (Complex.normSq_nonneg _)), norm_mul, Complex.norm_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖completedJumpStoppedRawProcess i F ω start τ n z‖ -
      ‖completedJumpStoppedRawProcess j F ω start τ n z‖)]

/-- The stopped mixed predictable bracket is UI by diagonal bracket
 domination, including every natural truncation of the stopping time. -/
theorem uniformIntegrable_stoppedHermitianCovariation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    UniformIntegrable (stoppedProcess
      (completedJumpHermitianCovariation i j F ω start) τ) 1
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hi := uniformIntegrable_completedJumpStoppedBracket i F ω start hτ hfin htail
  have hj := uniformIntegrable_completedJumpStoppedBracket j F ω start hτ hfin htail
  have hg : UniformIntegrable (fun n z =>
      completedJumpStoppedBracket i F ω start τ n z +
        completedJumpStoppedBracket j F ω start τ n z) 1 P := by
    simpa only [P, Pi.add_def] using uniformIntegrable_add hi hj le_rfl
  apply uniformIntegrable_of_real_norm_dominated hg
  · intro n
    have hmem : MemLp (stoppedProcess
        (completedJumpHermitianCovariation i j F ω start) τ n) 1 P := by
      apply memLp_stoppedProcess hτ _ n
      intro k
      exact memLp_one_iff_integrable.mpr
        (integrable_completedJumpHermitianCovariation i j F ω start k)
    exact hmem.1
  · intro n
    filter_upwards [ae_all_iff.2 (completedJumpHermitianCovariation_norm_le i j F ω start)]
      with z hz
    have hbounded := hz (min (n : WithTop ℕ) (τ z)).untopA
    rw [Real.norm_of_nonneg (add_nonneg
      (completedJumpStoppedBracket_nonneg i F ω start τ n z)
      (completedJumpStoppedBracket_nonneg j F ω start τ n z))]
    exact hbounded

/-- UI of the mixed compensated product at every natural truncation. -/
theorem uniformIntegrable_stoppedCompensatedHermitianProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    UniformIntegrable (fun (n : ℕ) =>
      stoppedValue (completedJumpCompensatedHermitianProduct i j F ω start)
        (fun z => min (τ z) (n : WithTop ℕ))) 1
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hprod := uniformIntegrable_completedJumpStoppedHermitianProduct
    i j F ω start hτ hfin htail
  have hcov := uniformIntegrable_stoppedHermitianCovariation
    i j F ω start hτ hfin htail
  have hsub := uniformIntegrable_sub hprod hcov le_rfl
  convert hsub using 1
  funext n z
  simp [completedJumpCompensatedHermitianProduct, completedJumpStoppedRawProcess,
    stoppedProcess, stoppedValue, min_comm]

/-- Terminal integrability follows from UI rather than an added stopping-time
moment hypothesis. -/
theorem integrable_stoppedCompensatedHermitianProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    Integrable (stoppedValue
      (completedJumpCompensatedHermitianProduct i j F ω start) τ)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  apply (uniformIntegrable_stoppedCompensatedHermitianProduct
    i j F ω start hτ hfin htail).integrable_of_ae_tendsto (u := atTop)
  filter_upwards [hfin] with z hz
  exact tendsto_stoppedValue_min_const
    (f := completedJumpCompensatedHermitianProduct i j F ω start) hz

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCommonHermitianCovariation


namespace SquareIce.FullPlaneWalk.CorrectedNaturalCommonHermitianCovariation

noncomputable section

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate
open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket

private theorem tendsto_condExp_unique_of_uniformIntegrable
    {Ω E : Type*} {m0 m : MeasurableSpace Ω} {μ : @Measure Ω m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsFiniteMeasure μ] (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    (fs gs : ℕ → Ω → E) (f g : Ω → E)
    (hfs_int : ∀ n, Integrable (fs n) μ) (hgs_int : ∀ n, Integrable (gs n) μ)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hfs : ∀ᵐ x ∂μ, Tendsto (fun n => fs n x) atTop (𝓝 (f x)))
    (hgs : ∀ᵐ x ∂μ, Tendsto (fun n => gs n x) atTop (𝓝 (g x)))
    (hfs_ui : UniformIntegrable fs 1 μ) (hgs_ui : UniformIntegrable gs 1 μ)
    (hfg : ∀ n, μ[fs n | m] =ᵐ[μ] μ[gs n | m]) :
    μ[f | m] =ᵐ[μ] μ[g | m] := by
  have hnorm_fs : Tendsto (fun n => eLpNorm (fs n - f) 1 μ) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => (hfs_int n).1) (memLp_one_iff_integrable.mpr hf_int)
      hfs_ui.2.1 hfs
  have hnorm_gs : Tendsto (fun n => eLpNorm (gs n - g) 1 μ) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => (hgs_int n).1) (memLp_one_iff_integrable.mpr hg_int)
      hgs_ui.2.1 hgs
  have hLp_fs : Tendsto (fun n => (hfs_int n).toL1 (fs n)) atTop
      (𝓝 (hf_int.toL1 f)) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fs
      (fun n => memLp_one_iff_integrable.mpr (hfs_int n)) f
      (memLp_one_iff_integrable.mpr hf_int)).mpr hnorm_fs
  have hLp_gs : Tendsto (fun n => (hgs_int n).toL1 (gs n)) atTop
      (𝓝 (hg_int.toL1 g)) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gs
      (fun n => memLp_one_iff_integrable.mpr (hgs_int n)) g
      (memLp_one_iff_integrable.mpr hg_int)).mpr hnorm_gs
  have hcond_fs : Tendsto (fun n => condExpL1 hm μ (fs n)) atTop
      (𝓝 (condExpL1 hm μ f)) := by
    simp_rw [condExpL1_eq (hfs_int _), condExpL1_eq hf_int]
    exact ((condExpL1CLM E hm μ).continuous.tendsto _).comp hLp_fs
  have hcond_gs : Tendsto (fun n => condExpL1 hm μ (gs n)) atTop
      (𝓝 (condExpL1 hm μ g)) := by
    simp_rw [condExpL1_eq (hgs_int _), condExpL1_eq hg_int]
    exact ((condExpL1CLM E hm μ).continuous.tendsto _).comp hLp_gs
  have hn_eq : ∀ n, condExpL1 hm μ (gs n) = condExpL1 hm μ (fs n) := by
    intro n
    ext1
    exact (condExp_ae_eq_condExpL1 hm (gs n)).symm.trans
      ((hfg n).symm.trans (condExp_ae_eq_condExpL1 hm (fs n)))
  refine (condExp_ae_eq_condExpL1 hm f).trans
    ((condExp_ae_eq_condExpL1 hm g).trans ?_).symm
  rw [← Lp.ext_iff]
  exact tendsto_nhds_unique_of_eventuallyEq hcond_gs hcond_fs
    (Eventually.of_forall hn_eq)


/-- Ordered unbounded optional sampling from uniform integrability of the two
naturally truncated stopped processes. Unlike the stopped-variation version,
this does not require a uniform conditional bound on `f (n+1) - f n`. -/
private theorem stoppedValue_ae_eq_condExp_of_le_unbounded_of_uniformIntegrable
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsFiniteMeasure μ]
    {f : ℕ → Ω → E} {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ}
    [SigmaFiniteFiltration μ ℱ]
    (hf : Martingale f ℱ μ) (hτ : IsStoppingTime ℱ τ) {σ : Ω → WithTop ℕ}
    (hσ : IsStoppingTime ℱ σ) (_hστ : σ ≤ τ) (hτfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hτ_int : Integrable (stoppedValue f τ) μ)
    (hσ_int : Integrable (stoppedValue f σ) μ)
    (hτ_ui : UniformIntegrable
      (fun n : ℕ => stoppedValue f (fun x => min (τ x) (n : WithTop ℕ))) 1 μ)
    (hσ_ui : UniformIntegrable
      (fun n : ℕ => stoppedValue f (fun x => min (σ x) (n : WithTop ℕ))) 1 μ) :
    stoppedValue f σ =ᵐ[μ] μ[stoppedValue f τ | hσ.measurableSpace] := by
  let σn : ℕ → Ω → WithTop ℕ := fun n ω => min (σ ω) (n : WithTop ℕ)
  let τn : ℕ → Ω → WithTop ℕ := fun n ω => min (τ ω) (n : WithTop ℕ)
  have hσfin : ∀ᵐ ω ∂μ, σ ω ≠ ⊤ :=
    hτfin.mono fun ω hω => ne_top_of_le_ne_top hω (_hστ ω)
  have hσn (n : ℕ) : IsStoppingTime ℱ (σn n) := hσ.min_const n
  have hτn (n : ℕ) : IsStoppingTime ℱ (τn n) := hτ.min_const n
  have hσn_int (n : ℕ) : Integrable (stoppedValue f (σn n)) μ :=
    integrable_stoppedValue ℕ (hσn n) hf.integrable (fun _ => min_le_right _ _)
  have hτn_int (n : ℕ) : Integrable (stoppedValue f (τn n)) μ :=
    integrable_stoppedValue ℕ (hτn n) hf.integrable (fun _ => min_le_right _ _)
  have hprog := hf.stronglyAdapted.isStronglyProgressive_of_discrete
  have hbounded (n : ℕ) : stoppedValue f (σn n) =ᵐ[μ]
      μ[stoppedValue f (τn n) | hσ.measurableSpace] := by
    have h := hf.stoppedValue_min_ae_eq_condExp (hτn n) hσ
      (fun _ => min_le_right _ _)
    have hmin : (fun ω => min (σ ω) (τn n ω)) = σn n := by
      funext ω
      dsimp only [σn, τn]
      rw [← min_assoc, min_eq_left (_hστ ω)]
    rw [hmin] at h
    exact h
  have hself (n : ℕ) : μ[stoppedValue f (σn n) | hσ.measurableSpace] =
      stoppedValue f (σn n) := by
    apply condExp_of_stronglyMeasurable hσ.measurableSpace_le
    · exact (measurable_stoppedValue hprog (hσn n)).stronglyMeasurable.mono
        ((hσn n).measurableSpace_mono hσ (fun _ => min_le_left _ _))
    · exact hσn_int n
  have hstep (n : ℕ) : μ[stoppedValue f (σn n) | hσ.measurableSpace] =ᵐ[μ]
      μ[stoppedValue f (τn n) | hσ.measurableSpace] := by
    rw [hself n]
    exact hbounded n
  have hlimσ : ∀ᵐ ω ∂μ, Tendsto (fun n => stoppedValue f (σn n) ω) atTop
      (𝓝 (stoppedValue f σ ω)) := by
    filter_upwards [hσfin] with ω hω
    exact tendsto_stoppedValue_min_const hω
  have hlimτ : ∀ᵐ ω ∂μ, Tendsto (fun n => stoppedValue f (τn n) ω) atTop
      (𝓝 (stoppedValue f τ ω)) := by
    filter_upwards [hτfin] with ω hω
    exact tendsto_stoppedValue_min_const hω
  have hlim := tendsto_condExp_unique_of_uniformIntegrable hσ.measurableSpace_le
    (fun n => stoppedValue f (σn n)) (fun n => stoppedValue f (τn n))
    (stoppedValue f σ) (stoppedValue f τ) hσn_int hτn_int hσ_int hτ_int
    hlimσ hlimτ (by simpa only [σn] using hσ_ui) (by simpa only [τn] using hτ_ui)
    hstep
  have hselfTop : μ[stoppedValue f σ | hσ.measurableSpace] = stoppedValue f σ := by
    apply condExp_of_stronglyMeasurable hσ.measurableSpace_le
    · exact (measurable_stoppedValue hprog hσ).stronglyMeasurable
    · exact hσ_int
  rw [hselfTop] at hlim
  exact hlim



end

end SquareIce.FullPlaneWalk.CorrectedNaturalCommonHermitianCovariation


namespace SquareIce.FullPlaneWalk.CorrectedNaturalCommonHermitianCovariation

noncomputable section

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate
open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket

/-- Ordered optional sampling of the completed Hermitian product at the two
literal first-arrival endpoints. -/
theorem condExp_completedJumpCompensatedHermitianProduct_firstArrivalAfter
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let hσ := isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
    (independentQuenchedLaw ω start)[
      stoppedValue (completedJumpCompensatedHermitianProduct i j F ω start)
        (firstArrivalAfter (t : ℝ)) | hσ.measurableSpace] =ᵐ[
      independentQuenchedLaw ω start]
      stoppedValue (completedJumpCompensatedHermitianProduct i j F ω start)
        (firstArrivalAfter (s : ℝ)) := by
  dsimp only
  rw [independentQuenchedLaw_eq_dynkin]
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hτ := isStoppingTime_firstArrivalAfter (s := (t : ℝ)) (by positivity)
  have hσ := isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
  have hτint : Integrable (stoppedValue
      (completedJumpCompensatedHermitianProduct i j F ω start)
        (firstArrivalAfter (t : ℝ))) P :=
    integrable_stoppedCompensatedHermitianProduct i j F ω start hτ
      (firstArrivalAfter_ne_top_ae ω start t) (summable_tail_firstArrivalAfter ω start t)
  have hσint : Integrable (stoppedValue
      (completedJumpCompensatedHermitianProduct i j F ω start)
        (firstArrivalAfter (s : ℝ))) P :=
    integrable_stoppedCompensatedHermitianProduct i j F ω start hσ
      (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s)
  have hmain := stoppedValue_ae_eq_condExp_of_le_unbounded_of_uniformIntegrable
    (μ := P) (f := completedJumpCompensatedHermitianProduct i j F ω start)
    (martingale_completedJumpCompensatedHermitianProduct i j F ω start) hτ hσ
    (firstArrivalAfter_mono (by exact_mod_cast hst : (s : ℝ) ≤ (t : ℝ)))
    (firstArrivalAfter_ne_top_ae ω start t) hτint hσint
    (uniformIntegrable_stoppedCompensatedHermitianProduct i j F ω start hτ
      (firstArrivalAfter_ne_top_ae ω start t) (summable_tail_firstArrivalAfter ω start t))
    (uniformIntegrable_stoppedCompensatedHermitianProduct i j F ω start hσ
      (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s))
  exact hmain.symm

/-- The subordinated Hermitian compensator is adapted to the completed-arrival
real-time filtration. -/
theorem stronglyAdapted_stoppedCompensatedHermitianProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyAdapted completedArrivalRealTimeFiltration
      (fun s => stoppedValue (completedJumpCompensatedHermitianProduct i j F ω start)
        (firstArrivalAfter (s : ℝ))) := by
  intro s
  exact (measurable_stoppedValue
    (martingale_completedJumpCompensatedHermitianProduct
      i j F ω start).stronglyAdapted.isStronglyProgressive_of_discrete
    (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity))).stronglyMeasurable

/-- Fixed-time integrability of the actual subordinated mixed compensator. -/
theorem integrable_stoppedCompensatedHermitianProduct_firstArrivalAfter
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable (stoppedValue (completedJumpCompensatedHermitianProduct i j F ω start)
      (firstArrivalAfter (s : ℝ))) (independentQuenchedLaw ω start) := by
  rw [independentQuenchedLaw_eq_dynkin]
  exact integrable_stoppedCompensatedHermitianProduct i j F ω start
    (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity))
    (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s)

/-- A genuine real-indexed martingale for the completed-arrival filtration. -/
theorem martingale_stoppedCompensatedHermitianProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (fun (s : ℝ≥0) => stoppedValue
      (completedJumpCompensatedHermitianProduct i j F ω start)
        (firstArrivalAfter (s : ℝ)))
      completedArrivalRealTimeFiltration (independentQuenchedLaw ω start) := by
  refine ⟨stronglyAdapted_stoppedCompensatedHermitianProduct i j F ω start, ?_⟩
  intro s t hst
  exact condExp_completedJumpCompensatedHermitianProduct_firstArrivalAfter
    i j F ω start hst

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCommonHermitianCovariation


namespace SquareIce.FullPlaneWalk.CorrectedNaturalCommonHermitianCovariation

noncomputable section

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate
open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensation
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedZeroArrival

private lemma stronglyMeasurable_hermitianBracketDensity_completed
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) :
    StronglyMeasurable[completedJumpFiltration k]
      (completedHermitianBracketDensity i j F ω start k) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  cases k with
  | zero =>
    have heq : completedHermitianBracketDensity i j F ω start 0 =
        fun _ => ∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
          conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0) ∂P := by
      funext z
      exact completedHermitianBracketDensity_zero i j F ω start z
    rw [heq]
    exact stronglyMeasurable_const
  | succ a =>
    unfold completedHermitianBracketDensity completedJumpHermitianCovariation
    rw [predictablePart_add_one]
    exact ((stronglyAdapted_predictablePart' (a + 1)).add
      stronglyMeasurable_condExp).sub
      (stronglyAdapted_predictablePart' (a + 1))

private lemma ae_norm_hermitianBracketDensity_le_energy
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) :
    ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start,
      ‖completedHermitianBracketDensity i j F ω start k z‖ ≤
        completedJumpEnergyCap i F ω start + completedJumpEnergyCap j F ω start := by
  filter_upwards [completedHermitianBracketDensity_norm_le i j F ω start k] with z hz
  exact hz.trans (add_le_add
    (completedJumpBracketDensity_le_energyCap i F ω start k z)
    (completedJumpBracketDensity_le_energyCap j F ω start k z))

private lemma integrable_hermitianHoldingDefectIncrement
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) :
    Integrable (hermitianHoldingDefectIncrement i j F ω start k)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hlaw : HasLaw (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 k)
      (expMeasure (2 : ℝ)) P := hasLaw_quenchedGap ω start k
  have hφ : Integrable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      ((centeredHoldingReal (z.1 k) : ℝ) : ℂ)) P := by
    exact (((hlaw.measurePreserving ((measurable_pi_apply k).comp measurable_fst)).integrable_comp
      (Complex.measurable_ofReal.comp measurable_centeredHoldingReal).aestronglyMeasurable).2
      integrable_centeredHoldingReal.ofReal)
  apply hφ.mul_bdd ((stronglyMeasurable_hermitianBracketDensity_completed
    i j F ω start k).mono (completedJumpFiltration.le k)).aestronglyMeasurable
  exact ae_norm_hermitianBracketDensity_le_energy i j F ω start k

private lemma condExp_hermitianHoldingDefectIncrement
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[
      hermitianHoldingDefectIncrement i j F ω start k |
        completedJumpFiltration k] =ᵐ[dynkinQuenchedClockSkeletonLaw ω start] 0 := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  cases k with
  | zero =>
    let B : ℂ := ∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
      conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0) ∂P
    have heq : hermitianHoldingDefectIncrement i j F ω start 0 =
        fun z => ((centeredHoldingReal (z.1 0) : ℝ) : ℂ) * B := by
      funext z
      simp only [hermitianHoldingDefectIncrement, completedHermitianBracketDensity_zero]
      dsimp [B]
    rw [heq]
    change P[fun z => ((centeredHoldingReal (z.1 0) : ℝ) : ℂ) * B | ⊥] =ᵐ[P] 0
    rw [condExp_bot, integral_mul_const]
    have hlaw : HasLaw (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 0)
        (expMeasure (2 : ℝ)) P := hasLaw_quenchedGap ω start 0
    have hmean : (∫ z : (ℕ → ℝ) × (ℕ → Choice),
        ((centeredHoldingReal (z.1 0) : ℝ) : ℂ) ∂P) = 0 := by
      have h := hlaw.integral_comp
        (f := fun r : ℝ => ((centeredHoldingReal r : ℝ) : ℂ))
        (Complex.measurable_ofReal.comp measurable_centeredHoldingReal).aestronglyMeasurable
      simp only [Function.comp_apply] at h
      rw [h, integral_complex_ofReal, integral_centeredHoldingReal]
      exact Complex.ofReal_zero
    rw [hmean, zero_mul]
    filter_upwards with z
    rfl
  | succ a =>
    let X := completedJumpPrefix a
    let Y := completedJumpNext a
    have hD : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
        (completedHermitianBracketDensity i j F ω start (a + 1)) := by
      rw [← completedJumpPast_eq_comap_prefix]
      exact stronglyMeasurable_hermitianBracketDensity_completed i j F ω start (a + 1)
    obtain ⟨B, hBm, hBD⟩ := hD.exists_eq_measurable_comp
    let H : (((j : ↥(Finset.Iic a)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) ×
        (ℝ × Choice) → ℂ := fun q =>
      ((centeredHoldingReal q.2.1 : ℝ) : ℂ) * B q.1
    have hfun : (fun z => ((centeredHoldingReal (z.1 (a + 1)) : ℝ) : ℂ) *
        completedHermitianBracketDensity i j F ω start (a + 1) z) =
        fun z => H (X z, Y z) := by
      funext z
      change ((centeredHoldingReal (z.1 (a + 1)) : ℝ) : ℂ) *
        completedHermitianBracketDensity i j F ω start (a + 1) z =
          ((centeredHoldingReal (z.1 (a + 1)) : ℝ) : ℂ) * B (X z)
      rw [show B (X z) = completedHermitianBracketDensity i j F ω start (a + 1) z from
        congrFun hBD.symm z]
    have hφ : Integrable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
        ((centeredHoldingReal (z.1 (a + 1)) : ℝ) : ℂ)) P := by
      have hlaw : HasLaw (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 (a + 1))
          (expMeasure (2 : ℝ)) P := hasLaw_quenchedGap ω start (a + 1)
      exact (((hlaw.measurePreserving
        ((measurable_pi_apply (a + 1)).comp measurable_fst)).integrable_comp
        (Complex.measurable_ofReal.comp measurable_centeredHoldingReal).aestronglyMeasurable).2
        integrable_centeredHoldingReal.ofReal)
    have hfi : Integrable (fun z => H (X z, Y z)) P := by
      rw [← hfun]
      exact hφ.mul_bdd ((stronglyMeasurable_hermitianBracketDensity_completed
        i j F ω start (a + 1)).mono (completedJumpFiltration.le (a + 1))).aestronglyMeasurable
        (ae_norm_hermitianBracketDensity_le_energy i j F ω start (a + 1))
    have hX : Measurable X := by unfold X completedJumpPrefix; fun_prop
    have hY : Measurable Y := by unfold Y completedJumpNext; fun_prop
    have hHm : StronglyMeasurable H := by
      exact (Complex.measurable_ofReal.comp
        (measurable_centeredHoldingReal.comp measurable_snd.fst)).stronglyMeasurable.mul
        (hBm.comp_measurable measurable_fst)
    have hcond := condExp_prod_ae_eq_integral_condDistrib
      (μ := P) (X := X) (Y := Y) (f := H) hX hY.aemeasurable hHm hfi
    have hdist : condDistrib Y X P =ᵐ[P.map X] completedJumpNextKernel ω start a :=
      condDistrib_completedJumpNext ω start a
    have hdist' : ∀ᵐ z ∂P, condDistrib Y X P (X z) = completedJumpNextKernel ω start a (X z) :=
      ae_of_ae_map hX.aemeasurable hdist
    change P[fun z => ((centeredHoldingReal (z.1 (a + 1)) : ℝ) : ℂ) *
      completedHermitianBracketDensity i j F ω start (a + 1) z |
        (Filtration.piLE a).prod (Filtration.piLE a)] =ᵐ[P] 0
    rw [hfun, completedJumpPast_eq_comap_prefix]
    filter_upwards [hcond, hdist'] with z hz hk
    rw [hz, hk]
    simp only [completedJumpNextKernel, Kernel.prod_apply, Kernel.const_apply,
      Kernel.prodMkLeft_apply, H]
    change (∫ y : ℝ × Choice, ((centeredHoldingReal y.1 : ℝ) : ℂ) * B (X z)
      ∂(expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a (X z).2)) = 0
    calc
      _ = B (X z) * ∫ r, ((centeredHoldingReal r : ℝ) : ℂ)
          ∂expMeasure (2 : ℝ) := by
        have hfirst := integral_fun_fst
          (μ := expMeasure (2 : ℝ)) (ν := nextChoiceKernel ω start a (X z).2)
          (f := fun r : ℝ => ((centeredHoldingReal r : ℝ) : ℂ))
        rw [integral_mul_const, hfirst]
        simp [mul_comm]
      _ = 0 := by rw [integral_complex_ofReal, integral_centeredHoldingReal]; simp

private lemma stronglyMeasurable_hermitianHoldingDefectIncrement
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) :
    StronglyMeasurable[completedJumpFiltration (k + 1)]
      (hermitianHoldingDefectIncrement i j F ω start k) := by
  apply StronglyMeasurable.mul
  · cases k with
    | zero =>
      have hT0 : Measurable[Filtration.piLE 0 (X := fun _ : ℕ => ℝ)]
          (fun T : ℕ → ℝ => T 0) := measurable_eval_piLE 0 0 le_rfl
      have hEval : Measurable[(Filtration.piLE 0).prod (Filtration.piLE 0)]
          (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 0) := hT0.comp measurable_fst
      exact (Complex.measurable_ofReal.comp
        (measurable_centeredHoldingReal.comp hEval)).stronglyMeasurable
    | succ a =>
      have hT : Measurable[Filtration.piLE (a + 1) (X := fun _ : ℕ => ℝ)]
          (fun T : ℕ → ℝ => T (a + 1)) := measurable_eval_piLE (a + 1) (a + 1) le_rfl
      have hEval : Measurable[(Filtration.piLE (a + 1)).prod (Filtration.piLE (a + 1))]
          (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 (a + 1)) := hT.comp measurable_fst
      exact (Complex.measurable_ofReal.comp
        (measurable_centeredHoldingReal.comp hEval)).stronglyMeasurable
  · exact (stronglyMeasurable_hermitianBracketDensity_completed
      i j F ω start k).mono (completedJumpFiltration.mono (Nat.le_succ k))

private lemma stronglyAdapted_hermitianHoldingDefectProcess
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyAdapted completedJumpFiltration
      (hermitianHoldingDefectProcess i j F ω start) := by
  intro n
  unfold hermitianHoldingDefectProcess
  rw [← Finset.sum_fn]
  exact stronglyMeasurable_sum (Finset.range n) (fun k hk =>
    (stronglyMeasurable_hermitianHoldingDefectIncrement
      i j F ω start k).mono (completedJumpFiltration.mono
        (Nat.succ_le_of_lt (Finset.mem_range.mp hk))))

private lemma integrable_hermitianHoldingDefectProcess
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) :
    Integrable (hermitianHoldingDefectProcess i j F ω start n)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  unfold hermitianHoldingDefectProcess
  rw [← Finset.sum_fn]
  exact integrable_finsetSum' _ fun k _ =>
    integrable_hermitianHoldingDefectIncrement i j F ω start k

/-- The genuine mixed centered-holding process is a discrete martingale. -/
theorem martingale_hermitianHoldingDefectProcess
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (hermitianHoldingDefectProcess i j F ω start)
      completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  apply martingale_nat (stronglyAdapted_hermitianHoldingDefectProcess i j F ω start)
    (integrable_hermitianHoldingDefectProcess i j F ω start)
  intro n
  have hadd := condExp_add (μ := P)
    (integrable_hermitianHoldingDefectProcess i j F ω start n)
    (integrable_hermitianHoldingDefectIncrement i j F ω start n) (completedJumpFiltration n)
  have hself := condExp_of_stronglyMeasurable (completedJumpFiltration.le n)
    (stronglyAdapted_hermitianHoldingDefectProcess i j F ω start n)
    (integrable_hermitianHoldingDefectProcess i j F ω start n)
  have hzero := condExp_hermitianHoldingDefectIncrement i j F ω start n
  have hsucc : hermitianHoldingDefectProcess i j F ω start (n + 1) =
      hermitianHoldingDefectProcess i j F ω start n +
        hermitianHoldingDefectIncrement i j F ω start n := by
    funext z
    simp [hermitianHoldingDefectProcess, Finset.sum_range_succ]
  filter_upwards [hadd, hzero, Filter.EventuallyEq.of_eq hself] with z hz h0 hselfz
  symm
  rw [hsucc, hz]
  simp only [Pi.add_apply]
  rw [h0]
  simpa using hselfz

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCommonHermitianCovariation
