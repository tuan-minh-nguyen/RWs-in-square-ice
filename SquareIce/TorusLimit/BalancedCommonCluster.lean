import SquareIce.TorusLimit.BalancedCenteredDensityComparison

/-!
# Common balanced, zero-winding, and conditioning-density clusters

The additional horizontal-zero-winding event changes with the torus size, so
weak convergence of the balanced laws alone does not identify a limit of its
probabilities.  Nevertheless compactness lets one refine a balanced weak-cluster
sequence once, simultaneously for the actual both-zero-winding laws and the
real-valued conditioning probabilities.

Along such a common subsequence, conditioning identifies the limit of every
charged bounded-continuous integral.  The full complementary-winding integral
converges to the remaining difference.  In particular, its nonnegativity
survives.  No positivity of the limiting density, fixed-cylinder mixing,
uniqueness, or DKKLM/Gibbs identification is assumed.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Integral of a bounded continuous observable on the additional
horizontal-zero-winding event, under the actual balanced torus law. -/
noncomputable def balancedHorizontalPeriodChargedIntegral (k : ℕ)
    (f : BoundedContinuousFunction Environment ℝ) : ℝ :=
  ∫ ω in horizontalPeriodZero (2 * (k + 1)), f ω
    ∂(balancedProbability k : Measure Environment)

/-- Integral of the same observable on the entire complementary-winding
event.  This term is kept even when the conditioning density tends to zero. -/
noncomputable def balancedHorizontalPeriodComplementIntegral (k : ℕ)
    (f : BoundedContinuousFunction Environment ℝ) : ℝ :=
  ∫ ω in (horizontalPeriodZero (2 * (k + 1)))ᶜ, f ω
    ∂(balancedProbability k : Measure Environment)

/-- The exact conditioning identity for an arbitrary real bounded continuous
observable, with its actual changing probability normalizer. -/
theorem balancedHorizontalPeriodProbability_mul_integral_eq_chargedIntegral
    (k : ℕ) (f : BoundedContinuousFunction Environment ℝ) :
    balancedHorizontalPeriodProbability k *
        ∫ ω, f ω ∂(zeroWindingProbability k : Measure Environment) =
      balancedHorizontalPeriodChargedIntegral k f := by
  unfold balancedHorizontalPeriodChargedIntegral balancedHorizontalPeriodProbability
  rw [zeroWindingProbability_eq_cond_balancedProbability]
  exact integral_cond_mul_real _ _ (balancedHorizontalPeriodProbability_ne_zero k) _

/-- The unrestricted balanced integral is exactly the charged part plus the
whole complementary-winding part. -/
theorem integral_balancedProbability_eq_chargedIntegral_add_complementIntegral
    (k : ℕ) (f : BoundedContinuousFunction Environment ℝ) :
    ∫ ω, f ω ∂(balancedProbability k : Measure Environment) =
      balancedHorizontalPeriodChargedIntegral k f +
        balancedHorizontalPeriodComplementIntegral k f := by
  unfold balancedHorizontalPeriodChargedIntegral balancedHorizontalPeriodComplementIntegral
  exact (integral_add_compl
    (measurableSet_horizontalPeriodZero (2 * (k + 1)))
    (f.integrable (balancedProbability k : Measure Environment))).symm

/-- The complementary integral written as the exact residual after subtracting
the charged contribution. -/
theorem balancedHorizontalPeriodComplementIntegral_eq_sub
    (k : ℕ) (f : BoundedContinuousFunction Environment ℝ) :
    balancedHorizontalPeriodComplementIntegral k f =
      (∫ ω, f ω ∂(balancedProbability k : Measure Environment)) -
        balancedHorizontalPeriodChargedIntegral k f := by
  rw [integral_balancedProbability_eq_chargedIntegral_add_complementIntegral]
  ring

/-- Nonnegative observables have nonnegative full complementary-winding
contribution; there is no diagonal or cancellation estimate hidden here. -/
theorem balancedHorizontalPeriodComplementIntegral_nonneg
    (k : ℕ) (f : BoundedContinuousFunction Environment ℝ)
    (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ balancedHorizontalPeriodComplementIntegral k f := by
  unfold balancedHorizontalPeriodComplementIntegral
  exact setIntegral_nonneg
    (measurableSet_horizontalPeriodZero (2 * (k + 1))).compl
    (fun ω _ => hf ω)

/-- Along common zero-winding and density convergence, every charged
bounded-continuous integral has the explicit conditional-cluster limit. -/
theorem tendsto_balancedHorizontalPeriodChargedIntegral
    {ν : ProbabilityMeasure Environment} {φ : ℕ → ℕ} {p : ℝ}
    (hzero : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 ν))
    (hdensity : Tendsto (balancedHorizontalPeriodProbability ∘ φ) atTop (𝓝 p))
    (f : BoundedContinuousFunction Environment ℝ) :
    Tendsto (fun k => balancedHorizontalPeriodChargedIntegral (φ k) f) atTop
      (𝓝 (p * ∫ ω, f ω ∂(ν : Measure Environment))) := by
  have hf : Tendsto
      (fun k => ∫ ω, f ω ∂(zeroWindingProbability (φ k) : Measure Environment))
      atTop (𝓝 (∫ ω, f ω ∂(ν : Measure Environment))) := by
    simpa only [Function.comp_def] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hzero f)
  have hmul := hdensity.mul hf
  simpa only [Function.comp_def,
    ← balancedHorizontalPeriodProbability_mul_integral_eq_chargedIntegral] using hmul

/-- The full complementary-winding integral converges to the exact residual
between the balanced and density-weighted zero-winding cluster integrals. -/
theorem tendsto_balancedHorizontalPeriodComplementIntegral
    {π ν : ProbabilityMeasure Environment} {φ : ℕ → ℕ} {p : ℝ}
    (hbal : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π))
    (hzero : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 ν))
    (hdensity : Tendsto (balancedHorizontalPeriodProbability ∘ φ) atTop (𝓝 p))
    (f : BoundedContinuousFunction Environment ℝ) :
    Tendsto (fun k => balancedHorizontalPeriodComplementIntegral (φ k) f) atTop
      (𝓝 ((∫ ω, f ω ∂(π : Measure Environment)) -
        p * ∫ ω, f ω ∂(ν : Measure Environment))) := by
  have hfull : Tendsto
      (fun k => ∫ ω, f ω ∂(balancedProbability (φ k) : Measure Environment))
      atTop (𝓝 (∫ ω, f ω ∂(π : Measure Environment))) := by
    simpa only [Function.comp_def] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hbal f)
  have hcharged := tendsto_balancedHorizontalPeriodChargedIntegral hzero hdensity f
  have hsub := hfull.sub hcharged
  simpa only [Function.comp_def, balancedHorizontalPeriodComplementIntegral_eq_sub] using hsub

/-- The charged zero-winding contribution remains dominated by the full
balanced contribution at common cluster points.  The difference is precisely
the complementary-winding limit above. -/
theorem balancedHorizontalPeriodProbability_mul_cluster_integral_le
    {π ν : ProbabilityMeasure Environment} {φ : ℕ → ℕ} {p : ℝ}
    (hbal : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π))
    (hzero : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 ν))
    (hdensity : Tendsto (balancedHorizontalPeriodProbability ∘ φ) atTop (𝓝 p))
    (f : BoundedContinuousFunction Environment ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    p * ∫ ω, f ω ∂(ν : Measure Environment) ≤
      ∫ ω, f ω ∂(π : Measure Environment) := by
  have hnonneg : 0 ≤ (∫ ω, f ω ∂(π : Measure Environment)) -
      p * ∫ ω, f ω ∂(ν : Measure Environment) := by
    apply ge_of_tendsto
      (tendsto_balancedHorizontalPeriodComplementIntegral hbal hzero hdensity f)
    exact Eventually.of_forall
      (fun k => balancedHorizontalPeriodComplementIntegral_nonneg (φ k) f hf)
  linarith

/-- Refine any exactly balanced weak-cluster sequence so that the actual
zero-winding laws and the additional horizontal-zero-winding probabilities
converge along the same new strictly increasing sequence.  The density limit
can be zero; only its automatic interval bounds are proved. -/
theorem exists_common_balanced_zeroWinding_density_cluster_refinement
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hbal : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π)) :
    ∃ ν : ProbabilityMeasure Environment, ∃ p : ℝ, ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧
      Tendsto (balancedProbability ∘ φ ∘ ψ) atTop (𝓝 π) ∧
      Tendsto (zeroWindingProbability ∘ φ ∘ ψ) atTop (𝓝 ν) ∧
      Tendsto (balancedHorizontalPeriodProbability ∘ φ ∘ ψ) atTop (𝓝 p) ∧
      0 ≤ p ∧ p ≤ 1 := by
  obtain ⟨ν, χ, hχ, hzero⟩ :=
    SeqCompactSpace.tendsto_subseq (zeroWindingProbability ∘ φ)
  have hmem : ∀ k, (balancedHorizontalPeriodProbability ∘ φ ∘ χ) k ∈
      Set.Icc (0 : ℝ) 1 := by
    intro k
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨p, hp, ρ, hρ, hdensity⟩ := isCompact_Icc.tendsto_subseq hmem
  let ψ := χ ∘ ρ
  have hψ : StrictMono ψ := hχ.comp hρ
  refine ⟨ν, p, ψ, hψ, ?_, ?_, ?_, hp.1, hp.2⟩
  · have h := hbal.comp hψ.tendsto_atTop
    simpa only [ψ, Function.comp_def] using h
  · have h := hzero.comp hρ.tendsto_atTop
    simpa only [ψ, Function.comp_def] using h
  · simpa only [ψ, Function.comp_def] using hdensity

/-- Compactness supplies an actual common balanced/zero-winding/density weak
cluster of the positive-even torus sequences, with no statistical premise. -/
theorem exists_common_balanced_zeroWinding_density_cluster :
    ∃ π ν : ProbabilityMeasure Environment, ∃ p : ℝ, ∃ θ : ℕ → ℕ,
      StrictMono θ ∧
      Tendsto (balancedProbability ∘ θ) atTop (𝓝 π) ∧
      Tendsto (zeroWindingProbability ∘ θ) atTop (𝓝 ν) ∧
      Tendsto (balancedHorizontalPeriodProbability ∘ θ) atTop (𝓝 p) ∧
      0 ≤ p ∧ p ≤ 1 := by
  obtain ⟨π, φ, hφ, hbal⟩ := exists_balanced_cluster
  obtain ⟨ν, p, ψ, hψ, hbal', hzero, hdensity, hp0, hp1⟩ :=
    exists_common_balanced_zeroWinding_density_cluster_refinement hbal
  exact ⟨π, ν, p, φ ∘ ψ, hφ.comp hψ, hbal', hzero, hdensity, hp0, hp1⟩

/-- Height-second-moment specialization of the exact complementary-winding
cluster limit. -/
theorem tendsto_balancedHorizontalPeriodComplementSecondMoment_of_common_cluster
    {π ν : ProbabilityMeasure Environment} {φ : ℕ → ℕ} {p : ℝ}
    (hbal : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π))
    (hzero : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 ν))
    (hdensity : Tendsto (balancedHorizontalPeriodProbability ∘ φ) atTop (𝓝 p))
    (x y : Lattice) :
    Tendsto (fun k => balancedHorizontalPeriodComplementSecondMoment (φ k) x y)
      atTop (𝓝 (heightSecondMoment (π : Measure Environment) x y -
        p * heightSecondMoment (ν : Measure Environment) x y)) := by
  simpa only [balancedHorizontalPeriodComplementSecondMoment,
    balancedHorizontalPeriodComplementIntegral, heightSecondMoment,
    heightSecondObservable_apply] using
    (tendsto_balancedHorizontalPeriodComplementIntegral hbal hzero hdensity
      (heightSecondObservable x y))

/-- Common-cluster charged lower comparison for genuinely centred height
second moments.  Reversal supplies centering separately at both actual weak
clusters; the full complementary term remains the gap. -/
theorem balanced_density_mul_zeroWinding_centeredMoment_le_of_common_cluster
    {π ν : ProbabilityMeasure Environment} {φ : ℕ → ℕ} {p : ℝ}
    (hbal : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π))
    (hzero : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 ν))
    (hdensity : Tendsto (balancedHorizontalPeriodProbability ∘ φ) atTop (𝓝 p))
    (x y : Lattice) :
    p * centeredHeightSecondMoment (ν : Measure Environment) x y ≤
      centeredHeightSecondMoment (π : Measure Environment) x y := by
  rw [centeredHeightSecondMoment_eq_raw
      (measurePreserving_reverse_of_zeroWinding_cluster hzero) x y,
    centeredHeightSecondMoment_eq_raw
      (measurePreserving_reverse_of_balanced_cluster hbal) x y]
  simpa only [heightSecondMoment, heightSecondObservable_apply] using
    (balancedHorizontalPeriodProbability_mul_cluster_integral_le hbal hzero hdensity
      (heightSecondObservable x y) (fun ω => sq_nonneg _))

end
end SquareIce.TorusLimit
