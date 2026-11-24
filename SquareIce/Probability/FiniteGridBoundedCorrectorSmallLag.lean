import SquareIce.Probability.FiniteGridSmallLagClockCorrector

/-!
# Small lags for arbitrary bounded correctors on a finite grid

The Wave 70/71 stopped small-lag estimate retains the exact corrector
oscillation. This module bounds that oscillation using only the boundedness
already carried by `BoundedObservable`: on a jump-free realized-clock interval
its increment is zero, and otherwise its squared norm is at most
`(2 * F.bound)^2` times the squared clock lag. The finite-grid stopping time
has values in `insert S grid`, so the same cardinality/clock budget controls
the stopped corrector increment.

The resulting estimate applies to nonconstant and path-oscillating bounded
correctors, without a vanishing-corrector premise. A common bound on the
observable bounds and grid cardinalities gives one envelope uniformly over an
arbitrary family of targets and grids. This is not a mesh-uniform Aldous
condition: no common cardinality bound is supplied for refining meshes, and
no tightness, bracket convergence, or QIP conclusion is drawn.
-/

open Filter Function MeasurableSpace MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.ArrivalPointProcess
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open ProbabilityTheory

private lemma integrable_nat_sq_poisson_two_mul_aux (δ : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure ((2 : ℝ≥0) * δ)) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  apply (SquareIce.summable_nat_sq_mul_rateTwoPoissonWeight (δ : ℝ)).congr
  intro n
  rw [Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  simp only [SquareIce.rateTwoPoissonWeight, NNReal.coe_mul, NNReal.coe_ofNat]
  ring

private lemma integral_nat_sq_poisson_two_mul_aux (δ : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure ((2 : ℝ≥0) * δ)) =
      (2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ) := by
  rw [ProbabilityTheory.integral_poissonMeasure' (integrable_nat_sq_poisson_two_mul_aux δ)]
  calc
    _ = ∑' n : ℕ, (n : ℝ) ^ 2 * SquareIce.rateTwoPoissonWeight (δ : ℝ) n := by
      apply tsum_congr
      intro n
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, SquareIce.rateTwoPoissonWeight,
        smul_eq_mul]
      ring
    _ = _ := SquareIce.tsum_nat_sq_mul_rateTwoPoissonWeight _

private lemma hasLaw_quenchedRealizedCount_lag_aux
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    HasLaw (fun z : QuenchedSpace =>
      realizedCount z.1 (s + δ) - realizedCount z.1 s)
      (poissonMeasure ((2 : ℝ≥0) * δ)) (independentQuenchedLaw ω start) := by
  have h := hasLaw_quenchedRealizedIncrement_of_canonical ω start s (s + δ)
    (hasLaw_canonical_count_sub s (s + δ) (le_add_of_nonneg_right (by exact zero_le)))
  simpa using h

private lemma integrable_quenchedRealizedCount_lag_sq_aux
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    Integrable (fun z : QuenchedSpace =>
      ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2)
      (independentQuenchedLaw ω start) := by
  let N := fun z : QuenchedSpace => realizedCount z.1 (s + δ) - realizedCount z.1 s
  have hN := hasLaw_quenchedRealizedCount_lag_aux ω start s δ
  have hg : AEStronglyMeasurable (fun n : ℕ => (n : ℝ) ^ 2)
      ((independentQuenchedLaw ω start).map N) := by
    rw [hN.map_eq]
    exact (measurable_of_countable _).aestronglyMeasurable
  change Integrable (fun z => (N z : ℝ) ^ 2) (independentQuenchedLaw ω start)
  apply (integrable_map_measure hg hN.aemeasurable).1
  rw [hN.map_eq]
  exact integrable_nat_sq_poisson_two_mul_aux δ

private lemma integral_quenchedRealizedCount_lag_sq_aux
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    (∫ z : QuenchedSpace,
      ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2
      ∂independentQuenchedLaw ω start) =
      (2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ) := by
  let N := fun z : QuenchedSpace => realizedCount z.1 (s + δ) - realizedCount z.1 s
  have hN := hasLaw_quenchedRealizedCount_lag_aux ω start s δ
  have hg : AEStronglyMeasurable (fun n : ℕ => (n : ℝ) ^ 2)
      ((independentQuenchedLaw ω start).map N) := by
    rw [hN.map_eq]
    exact (measurable_of_countable _).aestronglyMeasurable
  change (∫ z, (N z : ℝ) ^ 2 ∂independentQuenchedLaw ω start) = _
  calc
    _ = ∫ n : ℕ, (n : ℝ) ^ 2 ∂(independentQuenchedLaw ω start).map N :=
      (integral_map hN.aemeasurable hg).symm
    _ = ∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure ((2 : ℝ≥0) * δ) := by rw [hN.map_eq]
    _ = _ := integral_nat_sq_poisson_two_mul_aux δ

private lemma exists_mem_finiteGridValues_aux
    {Ω : Type*} (X : ℝ≥0 → Ω → ℂ) (A : Set ℂ) (T : ℝ≥0) (grid : Finset ℝ≥0)
    (z : Ω) :
    ∃ s ∈ insert T grid, finiteGridHittingTime X A T grid z = (s : WithTop ℝ≥0) := by
  classical
  let hits := grid.filter fun s => X s z ∈ A
  by_cases hT : (T : WithTop ℝ≥0) ≤ hits.min
  · exact ⟨T, Finset.mem_insert_self _ _, by
      unfold finiteGridHittingTime
      exact min_eq_left hT⟩
  · have hne : hits.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.min_empty] at hT
      exact hT le_top
    obtain ⟨s, hsmin⟩ := Finset.min_of_nonempty hne
    have hsmem : s ∈ hits := Finset.mem_of_min hsmin
    have hsgrid : s ∈ grid := (Finset.mem_filter.mp hsmem).1
    refine ⟨s, Finset.mem_insert_of_mem hsgrid, ?_⟩
    have hsT : (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := by
      rw [← hsmin]
      exact le_of_not_ge hT
    simp only [finiteGridHittingTime, hits, hsmin]
    exact min_eq_right hsT

/-- **Bounded corrector versus realized-clock lag.** No spatial invariance,
constancy, or small-corrector hypothesis is used. If the realized count is
unchanged, both corrector values are literally equal; otherwise the squared
clock lag is at least one and the global observable bound applies. -/
theorem normSq_realizedCorrectorValue_sub_le_clockSq
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (z : QuenchedSpace) :
    Complex.normSq (realizedCorrectorValue F ω start (s + δ) z -
      realizedCorrectorValue F ω start s z) ≤
    (2 * F.bound) ^ 2 *
      (((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2) := by
  by_cases hN : realizedCount z.1 (s + δ) = realizedCount z.1 s
  · simp [realizedCorrectorValue, hN]
  · have hB : 0 ≤ F.bound :=
      (norm_nonneg (F.toFun (translate start ω))).trans (F.norm_le _)
    have hnorm : ‖realizedCorrectorValue F ω start (s + δ) z -
        realizedCorrectorValue F ω start s z‖ ≤ 2 * F.bound := by
      calc
        _ ≤ ‖realizedCorrectorValue F ω start (s + δ) z‖ +
            ‖realizedCorrectorValue F ω start s z‖ := norm_sub_le _ _
        _ ≤ F.bound + F.bound := add_le_add (F.norm_le _) (F.norm_le _)
        _ = 2 * F.bound := by ring
    have hsq : Complex.normSq (realizedCorrectorValue F ω start (s + δ) z -
        realizedCorrectorValue F ω start s z) ≤ (2 * F.bound) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
    have hmono : realizedCount z.1 s ≤ realizedCount z.1 (s + δ) :=
      monotone_realizedCount z.1 (le_add_of_nonneg_right (by exact zero_le))
    have hlt : realizedCount z.1 s < realizedCount z.1 (s + δ) :=
      lt_of_le_of_ne hmono (Ne.symm hN)
    have hpositive : 0 < realizedCount z.1 (s + δ) - realizedCount z.1 s :=
      Nat.sub_pos_of_lt hlt
    have hone : (1 : ℝ) ≤
        (((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2) := by
      have hcast : (1 : ℝ) ≤
          ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) := by
        exact_mod_cast hpositive
      nlinarith [sq_nonneg
        (((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) - 1)]
    calc
      _ ≤ (2 * F.bound) ^ 2 := hsq
      _ = (2 * F.bound) ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hone (sq_nonneg _)

/-- The stopped corrector residual has an explicit finite-cardinality clock
bound for every bounded observable. This estimate covers genuinely oscillating
correctors and does not postulate that their oscillation vanishes. -/
theorem integral_normSq_correctedFiniteGridCorrectorIncrement_le_clock
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    (∫ z, Complex.normSq (correctedFiniteGridCorrectorIncrement
      i F ω start A S grid δ z) ∂independentQuenchedLaw ω start) ≤
    (2 * F.bound) ^ 2 * ((insert S grid).card : ℝ) *
      ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) := by
  classical
  let τ : QuenchedSpace → WithTop ℝ≥0 := fun z =>
    correctedFiniteGridHittingTime i F ω start A S grid z
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let K : ℝ≥0 → QuenchedSpace → ℂ := realizedCorrectorValue F ω start
  let values : Finset ℝ≥0 := insert S grid
  let fixedSq := fun (s : ℝ≥0) (z : QuenchedSpace) =>
    ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2
  let corrSq := fun z : QuenchedSpace =>
    Complex.normSq (stoppedValue K (fun z => τ z + (δ : WithTop ℝ≥0)) z -
      stoppedValue K τ z)
  have hvalues : ∀ z, ∃ s ∈ values, τ z = (s : WithTop ℝ≥0) := by
    intro z
    exact exists_mem_finiteGridValues_aux X A S grid z
  have hInt (s : ℝ≥0) : Integrable (fixedSq s) (independentQuenchedLaw ω start) :=
    integrable_quenchedRealizedCount_lag_sq_aux ω start s δ
  have hsumInt : Integrable (fun z => ∑ s ∈ values, fixedSq s z)
      (independentQuenchedLaw ω start) :=
    integrable_finsetSum values (fun s _ => hInt s)
  have hpoint : corrSq ≤ᵐ[independentQuenchedLaw ω start]
      fun z => (2 * F.bound) ^ 2 * ∑ s ∈ values, fixedSq s z := by
    filter_upwards with z
    obtain ⟨s, hs, hτs⟩ := hvalues z
    have htime : (τ z).untopA = s := by
      rw [hτs, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    have hdelayed : (τ z + (δ : WithTop ℝ≥0)).untopA = s + δ := by
      rw [hτs, ← WithTop.coe_add, WithTop.untopA_eq_untop WithTop.coe_ne_top,
        WithTop.untop_coe]
    have hcorr : corrSq z ≤ (2 * F.bound) ^ 2 * fixedSq s z := by
      simp only [corrSq, stoppedValue, htime, hdelayed]
      exact normSq_realizedCorrectorValue_sub_le_clockSq F ω start s δ z
    calc
      _ ≤ (2 * F.bound) ^ 2 * fixedSq s z := hcorr
      _ ≤ (2 * F.bound) ^ 2 * ∑ r ∈ values, fixedSq r z := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact Finset.single_le_sum (f := fun r => fixedSq r z)
          (fun r _ => sq_nonneg _) hs
  calc
    _ ≤ ∫ z, (2 * F.bound) ^ 2 * ∑ s ∈ values, fixedSq s z
        ∂independentQuenchedLaw ω start := by
      apply integral_mono_of_nonneg
        (ae_of_all _ fun z => Complex.normSq_nonneg _)
        (hsumInt.const_mul ((2 * F.bound) ^ 2)) hpoint
    _ = (2 * F.bound) ^ 2 * ((values.card : ℝ) *
        ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ))) := by
      rw [integral_const_mul, integral_finsetSum values (fun s _ => hInt s)]
      simp_rw [fixedSq, integral_quenchedRealizedCount_lag_sq_aux]
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by ring

/-- **Arbitrary bounded-corrector finite-grid small-lag estimate.** The exact
Wave 70 decomposition and the new stopped-corrector estimate combine to give
one closed clock/drift envelope. The factor `card (insert S grid)` remains
explicit, including in the new corrector contribution. -/
theorem integral_normSq_correctedFiniteGridStoppedIncrement_le_boundedCorrector
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    (∫ z, Complex.normSq (correctedFiniteGridStoppedIncrement
      i F ω start A S grid δ z) ∂independentQuenchedLaw ω start) ≤
    3 * (((insert S grid).card : ℝ) * (1 + (2 * F.bound) ^ 2) *
      ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
      (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
  calc
    _ ≤ 3 * (((insert S grid).card : ℝ) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
        (∫ z, Complex.normSq (correctedFiniteGridCorrectorIncrement
          i F ω start A S grid δ z) ∂independentQuenchedLaw ω start) +
        (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) :=
      integral_normSq_correctedFiniteGridStoppedIncrement_le
        i F ω start A hA S grid δ
    _ ≤ 3 * (((insert S grid).card : ℝ) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
        (2 * F.bound) ^ 2 * ((insert S grid).card : ℝ) *
          ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
        (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
      gcongr
      exact integral_normSq_correctedFiniteGridCorrectorIncrement_le_clock
        i F ω start A S grid δ
    _ = _ := by ring

/-- Every bounded observable, including a nonconstant path-oscillating one,
has zero fixed-grid stopped corrected second moment in the small-lag limit.
The convergence is not claimed uniformly over grids of growing cardinality. -/
theorem tendsto_integral_normSq_correctedFiniteGridStoppedIncrement_boundedCorrector
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) :
    Tendsto (fun δ : ℝ≥0 => ∫ z, Complex.normSq
      (correctedFiniteGridStoppedIncrement i F ω start A S grid δ z)
      ∂independentQuenchedLaw ω start) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero
    (fun δ => integral_nonneg (fun z => Complex.normSq_nonneg _))
    (fun δ => integral_normSq_correctedFiniteGridStoppedIncrement_le_boundedCorrector
      i F ω start A hA S grid δ)
  have h := (by fun_prop : Continuous (fun δ : ℝ≥0 =>
    3 * (((insert S grid).card : ℝ) * (1 + (2 * F.bound) ^ 2) *
      ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
      (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2))).tendsto 0
  have hw := h.mono_left (show 𝓝[>] (0 : ℝ≥0) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simpa using hw

/-- **Uniform bounded-cardinality family envelope.** The index type may be
infinite; only a common observable bound `B` and grid-cardinality bound `K`
are required. Thus this also gives a genuinely uniform finite-family stopped
bound. It applies equally when the mesh spacing changes, provided `K` remains
fixed, but says nothing about an unbounded refining-grid family. -/
theorem integral_normSq_correctedFiniteGridStoppedIncrement_le_uniform_family
    {ι : Type*} (i : Axis) (F : ι → BoundedObservable)
    (ω : Environment) (start : Lattice) (A : ι → Set ℂ)
    (hA : ∀ j, MeasurableSet (A j)) (S : ι → ℝ≥0)
    (grid : ι → Finset ℝ≥0) (K : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ j, (F j).bound ≤ B)
    (hcard : ∀ j, (insert (S j) (grid j)).card ≤ K) (δ : ℝ≥0) (j : ι) :
    (∫ z, Complex.normSq (correctedFiniteGridStoppedIncrement
      i (F j) ω start (A j) (S j) (grid j) δ z)
      ∂independentQuenchedLaw ω start) ≤
    3 * ((K : ℝ) * (1 + (2 * B) ^ 2) *
      ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
      (1 + 8 * B) ^ 2 * (δ : ℝ) ^ 2) := by
  have hFj : 0 ≤ (F j).bound :=
    (norm_nonneg ((F j).toFun (translate start ω))).trans ((F j).norm_le _)
  have hK : (((insert (S j) (grid j)).card : ℕ) : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast hcard j
  have hclock : 0 ≤ (2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ) := by positivity
  calc
    _ ≤ 3 * (((insert (S j) (grid j)).card : ℝ) * (1 + (2 * (F j).bound) ^ 2) *
        ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
        (1 + 8 * (F j).bound) ^ 2 * (δ : ℝ) ^ 2) :=
      integral_normSq_correctedFiniteGridStoppedIncrement_le_boundedCorrector
        i (F j) ω start (A j) (hA j) (S j) (grid j) δ
    _ ≤ _ := by
      have htwice : 0 ≤ 2 * (F j).bound := by positivity
      have htwice_le : 2 * (F j).bound ≤ 2 * B := by linarith [hF j]
      have hsquare : (2 * (F j).bound) ^ 2 ≤ (2 * B) ^ 2 :=
        (sq_le_sq₀ htwice (by positivity)).2 htwice_le
      have hcorrector : (1 + (2 * (F j).bound) ^ 2) ≤ 1 + (2 * B) ^ 2 := by
        linarith
      have hdrift : (1 + 8 * (F j).bound) ^ 2 ≤ (1 + 8 * B) ^ 2 := by
        apply (sq_le_sq₀ (by positivity) (by positivity)).2
        linarith [hF j]
      gcongr

/-- The common family envelope tends to zero uniformly in the family index.
This is an explicit `∀ᶠ δ, ∀ j` conclusion, not a finite subfamily selection
and not an assertion about grids whose cardinality is unbounded in `j`. -/
theorem eventually_integral_normSq_correctedFiniteGridStoppedIncrement_le_uniform_family
    {ι : Type*} (i : Axis) (F : ι → BoundedObservable)
    (ω : Environment) (start : Lattice) (A : ι → Set ℂ)
    (hA : ∀ j, MeasurableSet (A j)) (S : ι → ℝ≥0)
    (grid : ι → Finset ℝ≥0) (K : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ j, (F j).bound ≤ B)
    (hcard : ∀ j, (insert (S j) (grid j)).card ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, ∀ j,
      (∫ z, Complex.normSq (correctedFiniteGridStoppedIncrement
        i (F j) ω start (A j) (S j) (grid j) δ z)
        ∂independentQuenchedLaw ω start) ≤ ε := by
  let U := fun δ : ℝ≥0 =>
    3 * ((K : ℝ) * (1 + (2 * B) ^ 2) *
      ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
      (1 + 8 * B) ^ 2 * (δ : ℝ) ^ 2)
  have hU : Tendsto U (𝓝 0) (𝓝 0) := by
    have h := (by fun_prop : Continuous U).tendsto 0
    simpa [U] using h
  have hevent : ∀ᶠ δ : ℝ≥0 in 𝓝 0, U δ < ε :=
    hU.eventually (gt_mem_nhds hε)
  filter_upwards [hevent.filter_mono nhdsWithin_le_nhds] with δ hδ j
  exact (integral_normSq_correctedFiniteGridStoppedIncrement_le_uniform_family
    i F ω start A hA S grid K B hB hF hcard δ j).trans hδ.le

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
