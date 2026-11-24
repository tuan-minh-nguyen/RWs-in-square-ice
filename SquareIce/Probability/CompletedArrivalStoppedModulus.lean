import SquareIce.Probability.CompletedJumpStoppedBracket
import SquareIce.Probability.CanonicalDisjointIntervalLaw

set_option maxHeartbeats 1000000

/-!
# Stopped-increment modulus for the completed-arrival skeleton

For two ordered completed-arrival stopping times, optional sampling identifies
the mixed stopped product.  Consequently the second moment of the literal
stopped increment is the integral of the difference of the two stopped
brackets.  The physical per-arrival energy cap bounds that bracket difference
by the elapsed arrival count.

The resulting estimate is a genuine stopped-modulus bound, rather than a
bound by the terminal second moment.  It applies to the discrete
completed-arrival skeleton with a deterministic count-lag bound.  It is not a
continuous-time Aldous theorem, a real-time occupation estimate, a running
maximum estimate, or a tightness/FCLT/QIP theorem.  In particular the
unfinished-jump correction is not claimed to vanish.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.CompletedArrival.StoppedModulus

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ArrivalPointProcess
open SquareIce.FixedTimePoisson

/-- The cumulative bracket increment between two finite indices is bounded by
the physical per-arrival energy cap times the elapsed count. -/
private lemma cumulativeBracket_sub_le_energyCap
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {n m : ℕ} (hnm : n ≤ m) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    completedJumpCumulativeBracket i F ω start m z -
        completedJumpCumulativeBracket i F ω start n z ≤
      completedJumpEnergyCap i F ω start * ((m - n : ℕ) : ℝ) := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
      rw [completedJumpCumulativeBracket_succ]
      have hdensity := completedJumpBracketDensity_le_energyCap i F ω start m z
      have hcap := completedJumpEnergyCap_nonneg i F ω start
      have hcast : (((m + 1 - n : ℕ) : ℝ)) = ((m - n : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hnm]
        push_cast
        ring
      rw [hcast]
      calc
        completedJumpCumulativeBracket i F ω start m z +
              completedJumpBracketDensity i F ω start m z -
            completedJumpCumulativeBracket i F ω start n z =
            (completedJumpCumulativeBracket i F ω start m z -
              completedJumpCumulativeBracket i F ω start n z) +
            completedJumpBracketDensity i F ω start m z := by ring
        _ ≤ completedJumpEnergyCap i F ω start * ((m - n : ℕ) : ℝ) +
            completedJumpEnergyCap i F ω start := add_le_add ih hdensity
        _ = _ := by ring

/-- The stopped mixed product coalesces to the earlier stopped second moment.
No independence of the two stopping times or of the two path values is used. -/
theorem integral_completedJumpTerminalRawProcess_mul_conj_left_eq_initial
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hσ : IsStoppingTime completedJumpFiltration σ)
    (hτ : IsStoppingTime completedJumpFiltration τ) (hστ : σ ≤ τ)
    (hτfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htailσ : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < σ z})
    (htailτ : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    (∫ z, completedJumpTerminalRawProcess i F ω start τ z *
        conj (completedJumpTerminalRawProcess i F ω start σ z)
      ∂dynkinQuenchedClockSkeletonLaw ω start) =
      ((∫ z, Complex.normSq (completedJumpTerminalRawProcess i F ω start σ z)
        ∂dynkinQuenchedClockSkeletonLaw ω start : ℝ) : ℂ) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let Mσ := completedJumpTerminalRawProcess i F ω start σ
  let Mτ := completedJumpTerminalRawProcess i F ω start τ
  have hσfin : ∀ᵐ z ∂P, σ z ≠ ⊤ :=
    hτfin.mono fun z hz => ne_top_of_le_ne_top hz (hστ z)
  have hMσ : MemLp Mσ 2 P :=
    memLp_completedJumpTerminalRawProcess i F ω start hσ hσfin htailσ
  have hMτ : MemLp Mτ 2 P :=
    memLp_completedJumpTerminalRawProcess i F ω start hτ hτfin htailτ
  have hMσstar : MemLp (fun z => conj (Mσ z)) 2 P := by
    change MemLp (star Mσ) 2 P
    exact hMσ.star
  have hprod : Integrable (fun z => Mτ z * conj (Mσ z)) P := by
    have h := hMτ.integrable_mul hMσstar
    exact h
  have hMσpast : StronglyMeasurable[hσ.measurableSpace]
      (fun z => conj (Mσ z)) := by
    apply Complex.continuous_conj.comp_stronglyMeasurable
    exact (measurable_stoppedValue
      (martingale_completedJumpRawProcess i F ω start).stronglyAdapted.isStronglyProgressive_of_discrete
      hσ).stronglyMeasurable
  have hoptional := stoppedValue_ae_eq_condExp_of_le_unbounded
    (μ := P) (f := completedJumpRawProcess i F ω start)
    (martingale_completedJumpRawProcess i F ω start) hτ hσ hστ hτfin
    (completedJumpConditionalBound_nonneg F ω)
    (setIntegral_norm_completedJumpIncrement_le i F ω start) htailτ htailσ
  change Mσ =ᵐ[P] P[Mτ | hσ.measurableSpace] at hoptional
  have hpull := condExp_bilin_of_stronglyMeasurable_right
    (μ := P) (m := hσ.measurableSpace) (ContinuousLinearMap.mul ℝ ℂ)
    hMσpast hprod (hMτ.integrable one_le_two)
  have hcond : P[fun z => Mτ z * conj (Mσ z) | hσ.measurableSpace] =ᵐ[P]
      fun z => Mσ z * conj (Mσ z) := by
    filter_upwards [hpull, hoptional] with z hz hosz
    change P[fun z => Mτ z * conj (Mσ z) | hσ.measurableSpace] z =
      P[Mτ | hσ.measurableSpace] z * conj (Mσ z) at hz
    rw [hz, ← hosz]
  change (∫ z, Mτ z * conj (Mσ z) ∂P) = _
  calc
    _ = ∫ z, P[fun z => Mτ z * conj (Mσ z) | hσ.measurableSpace] z ∂P :=
      (integral_condExp hσ.measurableSpace_le).symm
    _ = ∫ z, Mσ z * conj (Mσ z) ∂P := integral_congr_ae hcond
    _ = ((∫ z, Complex.normSq (Mσ z) ∂P : ℝ) : ℂ) := by
      simp only [Complex.mul_conj]
      exact integral_ofReal

/-- **Exact stopped-increment second moment.**  The mixed term is retained in
the proof and cancelled by optional sampling, leaving the bracket difference. -/
theorem integral_normSq_completedJumpTerminalIncrement_eq_bracket_sub
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hσ : IsStoppingTime completedJumpFiltration σ)
    (hτ : IsStoppingTime completedJumpFiltration τ) (hστ : σ ≤ τ)
    (hτfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htailσ : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < σ z})
    (htailτ : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    (∫ z, Complex.normSq (completedJumpTerminalRawProcess i F ω start τ z -
        completedJumpTerminalRawProcess i F ω start σ z)
      ∂dynkinQuenchedClockSkeletonLaw ω start) =
    (∫ z, completedJumpTerminalBracket i F ω start τ z -
        completedJumpTerminalBracket i F ω start σ z
      ∂dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let Mσ := completedJumpTerminalRawProcess i F ω start σ
  let Mτ := completedJumpTerminalRawProcess i F ω start τ
  have hσfin : ∀ᵐ z ∂P, σ z ≠ ⊤ :=
    hτfin.mono fun z hz => ne_top_of_le_ne_top hz (hστ z)
  have hMσ : MemLp Mσ 2 P :=
    memLp_completedJumpTerminalRawProcess i F ω start hσ hσfin htailσ
  have hMτ : MemLp Mτ 2 P :=
    memLp_completedJumpTerminalRawProcess i F ω start hτ hτfin htailτ
  have hσsq : Integrable (fun z => Complex.normSq (Mσ z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hMσ.integrable_norm_pow (by norm_num)
  have hτsq : Integrable (fun z => Complex.normSq (Mτ z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hMτ.integrable_norm_pow (by norm_num)
  have hMσstar : MemLp (fun z => conj (Mσ z)) 2 P := by
    change MemLp (star Mσ) 2 P
    exact hMσ.star
  have hprod : Integrable (fun z => Mτ z * conj (Mσ z)) P :=
    hMτ.integrable_mul hMσstar
  have hcrossC := integral_completedJumpTerminalRawProcess_mul_conj_left_eq_initial
    i F ω start hσ hτ hστ hτfin htailσ htailτ
  change (∫ z, Mτ z * conj (Mσ z) ∂P) =
    ((∫ z, Complex.normSq (Mσ z) ∂P : ℝ) : ℂ) at hcrossC
  have hcross : (∫ z, (Mτ z * conj (Mσ z)).re ∂P) =
      ∫ z, Complex.normSq (Mσ z) ∂P := by
    calc
      _ = (∫ z, Mτ z * conj (Mσ z) ∂P).re := integral_re hprod
      _ = _ := by rw [hcrossC]; rfl
  have hbrσ : Integrable (completedJumpTerminalBracket i F ω start σ) P :=
    integrable_completedJumpTerminalBracket i F ω start hσ hσfin htailσ
  have hbrτ : Integrable (completedJumpTerminalBracket i F ω start τ) P :=
    integrable_completedJumpTerminalBracket i F ω start hτ hτfin htailτ
  have hsqσ := integral_normSq_completedJumpTerminalRawProcess
    i F ω start hσ hσfin htailσ
  have hsqτ := integral_normSq_completedJumpTerminalRawProcess
    i F ω start hτ hτfin htailτ
  change (∫ z, Complex.normSq (Mσ z) ∂P) =
    ∫ z, completedJumpTerminalBracket i F ω start σ z ∂P at hsqσ
  change (∫ z, Complex.normSq (Mτ z) ∂P) =
    ∫ z, completedJumpTerminalBracket i F ω start τ z ∂P at hsqτ
  change (∫ z, Complex.normSq (Mτ z - Mσ z) ∂P) = _
  calc
    _ = ∫ z, (Complex.normSq (Mτ z) + Complex.normSq (Mσ z) -
        2 * (Mτ z * conj (Mσ z)).re) ∂P := by
      apply integral_congr_ae
      filter_upwards with z
      exact Complex.normSq_sub _ _
    _ = (∫ z, Complex.normSq (Mτ z) ∂P) + (∫ z, Complex.normSq (Mσ z) ∂P) -
        2 * ∫ z, (Mτ z * conj (Mσ z)).re ∂P := by
      rw [integral_sub (μ := P)
          (f := fun z => Complex.normSq (Mτ z) + Complex.normSq (Mσ z))
          (g := fun z => 2 * (Mτ z * conj (Mσ z)).re)
          (hτsq.add hσsq) (hprod.re.const_mul 2),
        integral_add hτsq hσsq, integral_const_mul]
    _ = (∫ z, Complex.normSq (Mτ z) ∂P) - ∫ z, Complex.normSq (Mσ z) ∂P := by
      rw [hcross]
      ring
    _ = (∫ z, completedJumpTerminalBracket i F ω start τ z ∂P) -
        ∫ z, completedJumpTerminalBracket i F ω start σ z ∂P := by rw [hsqτ, hsqσ]
    _ = _ := (integral_sub hbrτ hbrσ).symm

/-- **Stopped count-lag modulus bound.**  The numerator is the actual physical
completed-arrival energy cap multiplied by the deterministic elapsed-count
bound `k`, not a terminal-horizon second-moment envelope. -/
theorem integral_normSq_completedJumpTerminalIncrement_le_energyCap_mul
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hσ : IsStoppingTime completedJumpFiltration σ)
    (hτ : IsStoppingTime completedJumpFiltration τ) (hστ : σ ≤ τ)
    (hτfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htailσ : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < σ z})
    (htailτ : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z})
    {k : ℕ} (hlag : ∀ z, (τ z).untopA ≤ (σ z).untopA + k) :
    (∫ z, Complex.normSq (completedJumpTerminalRawProcess i F ω start τ z -
        completedJumpTerminalRawProcess i F ω start σ z)
      ∂dynkinQuenchedClockSkeletonLaw ω start) ≤
      completedJumpEnergyCap i F ω start * (k : ℝ) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  rw [integral_normSq_completedJumpTerminalIncrement_eq_bracket_sub
    i F ω start hσ hτ hστ hτfin htailσ htailτ]
  have hσfin : ∀ᵐ z ∂P, σ z ≠ ⊤ :=
    hτfin.mono fun z hz => ne_top_of_le_ne_top hz (hστ z)
  have hbrσ : Integrable (completedJumpTerminalBracket i F ω start σ) P :=
    integrable_completedJumpTerminalBracket i F ω start hσ hσfin htailσ
  have hbrτ : Integrable (completedJumpTerminalBracket i F ω start τ) P :=
    integrable_completedJumpTerminalBracket i F ω start hτ hτfin htailτ
  have hpoint : ∀ᵐ z ∂P,
      completedJumpTerminalBracket i F ω start τ z -
        completedJumpTerminalBracket i F ω start σ z ≤
      completedJumpEnergyCap i F ω start * (k : ℝ) := by
    filter_upwards [hτfin] with z hz
    have hnm : (σ z).untopA ≤ (τ z).untopA :=
      WithTop.untopA_mono hz (hστ z)
    have hdiff : (τ z).untopA - (σ z).untopA ≤ k := by
      have h := hlag z
      omega
    have hbr := cumulativeBracket_sub_le_energyCap i F ω start hnm z
    change completedJumpCumulativeBracket i F ω start (τ z).untopA z -
      completedJumpCumulativeBracket i F ω start (σ z).untopA z ≤ _
    calc
      _ ≤ completedJumpEnergyCap i F ω start *
          (((τ z).untopA - (σ z).untopA : ℕ) : ℝ) := hbr
      _ ≤ completedJumpEnergyCap i F ω start * (k : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (completedJumpEnergyCap_nonneg i F ω start)
        exact_mod_cast hdiff
  calc
    _ ≤ ∫ _z, completedJumpEnergyCap i F ω start * (k : ℝ) ∂P :=
      integral_mono_ae (hbrτ.sub hbrσ) (integrable_const _) hpoint
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-- The finite-index arrival lag of two extended stopping times.  On almost
surely finite times this is their ordinary difference of indices. -/
noncomputable def completedJumpArrivalLag
    (σ τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ)
    (z : (ℕ → ℝ) × (ℕ → Choice)) : ℕ :=
  (τ z).untopA - (σ z).untopA

/-- Expected-lag form of the stopped modulus.  Integrability of the literal
finite index lag is the only additional input; its value is not assumed. -/
theorem integral_normSq_completedJumpTerminalIncrement_le_energyCap_integral_lag
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hσ : IsStoppingTime completedJumpFiltration σ)
    (hτ : IsStoppingTime completedJumpFiltration τ) (hστ : σ ≤ τ)
    (hτfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htailσ : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < σ z})
    (htailτ : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z})
    (hlagInt : Integrable (fun z => (completedJumpArrivalLag σ τ z : ℝ))
      (dynkinQuenchedClockSkeletonLaw ω start)) :
    (∫ z, Complex.normSq (completedJumpTerminalRawProcess i F ω start τ z -
        completedJumpTerminalRawProcess i F ω start σ z)
      ∂dynkinQuenchedClockSkeletonLaw ω start) ≤
      completedJumpEnergyCap i F ω start *
        ∫ z, (completedJumpArrivalLag σ τ z : ℝ)
          ∂dynkinQuenchedClockSkeletonLaw ω start := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  rw [integral_normSq_completedJumpTerminalIncrement_eq_bracket_sub
    i F ω start hσ hτ hστ hτfin htailσ htailτ]
  have hσfin : ∀ᵐ z ∂P, σ z ≠ ⊤ :=
    hτfin.mono fun z hz => ne_top_of_le_ne_top hz (hστ z)
  have hbrσ : Integrable (completedJumpTerminalBracket i F ω start σ) P :=
    integrable_completedJumpTerminalBracket i F ω start hσ hσfin htailσ
  have hbrτ : Integrable (completedJumpTerminalBracket i F ω start τ) P :=
    integrable_completedJumpTerminalBracket i F ω start hτ hτfin htailτ
  have hpoint : ∀ᵐ z ∂P,
      completedJumpTerminalBracket i F ω start τ z -
        completedJumpTerminalBracket i F ω start σ z ≤
      completedJumpEnergyCap i F ω start * (completedJumpArrivalLag σ τ z : ℝ) := by
    filter_upwards [hτfin] with z hz
    have hnm : (σ z).untopA ≤ (τ z).untopA :=
      WithTop.untopA_mono hz (hστ z)
    exact cumulativeBracket_sub_le_energyCap i F ω start hnm z
  calc
    _ ≤ ∫ z, completedJumpEnergyCap i F ω start *
        (completedJumpArrivalLag σ τ z : ℝ) ∂P :=
      integral_mono_ae (hbrτ.sub hbrσ)
        (hlagInt.const_mul (completedJumpEnergyCap i F ω start)) hpoint
    _ = _ := integral_const_mul _ _

/-- The canonical interval count under the Dynkin product law, obtained from
the actual residual-renewal Poisson law rather than assumed stationarity. -/
private lemma hasLaw_canonicalCountSub_dynkin
    (ω : Environment) (start : Lattice) {r t : ℝ≥0} (hrt : r ≤ t) :
    HasLaw (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      count canonicalGap t z.1 - count canonicalGap r z.1)
      (poissonMeasure (2 * (t - r))) (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let N := fun z : RateTwoClockSpace × (ℕ → Choice) =>
    count canonicalGap t z.1 - count canonicalGap r z.1
  have hbase : HasLaw (fun g : RateTwoClockSpace =>
      count canonicalGap t g - count canonicalGap r g)
      (poissonMeasure (2 * (t - r))) dynkinRateTwoGapLaw := by
    simpa [canonicalGapMeasure, dynkinRateTwoGapLaw, rateTwoGapLaw] using
      (hasLaw_canonical_count_sub r t hrt)
  have hfst : HasLaw (fun z : RateTwoClockSpace × (ℕ → Choice) => z.1)
      dynkinRateTwoGapLaw P := by
    exact MeasureTheory.measurePreserving_fst.hasLaw
  simpa only [N, Function.comp_def] using hbase.comp hfst

/-- Integrability of the actual interval count under the Dynkin product law. -/
private lemma integrable_canonicalCountSub_dynkin
    (ω : Environment) (start : Lattice) {r t : ℝ≥0} (hrt : r ≤ t) :
    Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      ((count canonicalGap t z.1 - count canonicalGap r z.1 : ℕ) : ℝ))
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let N := fun z : RateTwoClockSpace × (ℕ → Choice) =>
    count canonicalGap t z.1 - count canonicalGap r z.1
  have hN : HasLaw N (poissonMeasure (2 * (t - r))) P :=
    hasLaw_canonicalCountSub_dynkin ω start hrt
  have hg : AEStronglyMeasurable (fun n : ℕ => (n : ℝ)) (P.map N) := by
    rw [hN.map_eq]
    exact (measurable_of_countable _).aestronglyMeasurable
  change Integrable (fun z => (N z : ℝ)) P
  apply (integrable_map_measure hg hN.aemeasurable).1
  rw [hN.map_eq]
  exact integrable_natCast_poissonMeasure_two_mul (t - r)

/-- The expected canonical interval count is exactly twice elapsed real time. -/
private lemma integral_canonicalCountSub_dynkin
    (ω : Environment) (start : Lattice) {r t : ℝ≥0} (hrt : r ≤ t) :
    (∫ z : RateTwoClockSpace × (ℕ → Choice),
      ((count canonicalGap t z.1 - count canonicalGap r z.1 : ℕ) : ℝ)
      ∂dynkinQuenchedClockSkeletonLaw ω start) = 2 * ((t - r : ℝ≥0) : ℝ) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let N := fun z : RateTwoClockSpace × (ℕ → Choice) =>
    count canonicalGap t z.1 - count canonicalGap r z.1
  have hN : HasLaw N (poissonMeasure (2 * (t - r))) P :=
    hasLaw_canonicalCountSub_dynkin ω start hrt
  have hg : AEStronglyMeasurable (fun n : ℕ => (n : ℝ)) (P.map N) := by
    rw [hN.map_eq]
    exact (measurable_of_countable _).aestronglyMeasurable
  change (∫ z, (N z : ℝ) ∂P) = _
  calc
    _ = ∫ n : ℕ, (n : ℝ) ∂P.map N :=
      (integral_map hN.aemeasurable hg).symm
    _ = ∫ n : ℕ, (n : ℝ) ∂poissonMeasure (2 * (t - r)) := by rw [hN.map_eq]
    _ = _ := integral_natCast_poissonMeasure_two_mul (t - r)

/-- On good fibres the first-arrival count lag is the canonical interval count. -/
private lemma completedJumpArrivalLag_firstArrivalAfter_ae
    (ω : Environment) (start : Lattice) (r t : ℝ≥0) :
    (fun z => (completedJumpArrivalLag (firstArrivalAfter (r : ℝ))
      (firstArrivalAfter (t : ℝ)) z : ℝ)) =ᵐ[dynkinQuenchedClockSkeletonLaw ω start]
    (fun z => ((count canonicalGap t z.1 - count canonicalGap r z.1 : ℕ) : ℝ)) := by
  filter_upwards [ae_goodRateTwoGaps_dynkin ω start] with z hg
  unfold completedJumpArrivalLag
  rw [firstArrivalAfter_eq_canonicalCount_add_one z hg r,
    firstArrivalAfter_eq_canonicalCount_add_one z hg t]
  change (((count canonicalGap t z.1 + 1) - (count canonicalGap r z.1 + 1) : ℕ) : ℝ) = _
  congr 1
  omega

/-- **Real-time first-arrival modulus.**  Stationarity of the actual canonical
rate-two count identifies the expected index lag with `2 * (t-r)`.  This is a
bound for the completed-arrival process at its two genuine stopping times,
not for the continuous corrected process with its unfinished-jump residues. -/
theorem integral_normSq_completedArrivalStoppedProcess_sub_le_two_energyCap_mul
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r t : ℝ≥0} (hrt : r ≤ t) :
    (∫ z, Complex.normSq (completedArrivalStoppedProcess i F ω start t z -
        completedArrivalStoppedProcess i F ω start r z)
      ∂independentQuenchedLaw ω start) ≤
      completedJumpEnergyCap i F ω start * (2 * ((t - r : ℝ≥0) : ℝ)) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let σ := firstArrivalAfter (r : ℝ)
  let τ := firstArrivalAfter (t : ℝ)
  have hσ : IsStoppingTime completedJumpFiltration σ :=
    isStoppingTime_firstArrivalAfter r.coe_nonneg
  have hτ : IsStoppingTime completedJumpFiltration τ :=
    isStoppingTime_firstArrivalAfter t.coe_nonneg
  have hστ : σ ≤ τ := firstArrivalAfter_mono (by exact_mod_cast hrt)
  have hlageq := completedJumpArrivalLag_firstArrivalAfter_ae ω start r t
  have hlagInt : Integrable (fun z => (completedJumpArrivalLag σ τ z : ℝ)) P := by
    apply (integrable_canonicalCountSub_dynkin ω start hrt).congr
    exact hlageq.symm
  have hbound := integral_normSq_completedJumpTerminalIncrement_le_energyCap_integral_lag
    i F ω start hσ hτ hστ (firstArrivalAfter_ne_top_ae ω start t)
    (summable_tail_firstArrivalAfter ω start r)
    (summable_tail_firstArrivalAfter ω start t) hlagInt
  have hlmean : (∫ z, (completedJumpArrivalLag σ τ z : ℝ) ∂P) =
      2 * ((t - r : ℝ≥0) : ℝ) := by
    calc
      _ = ∫ z : RateTwoClockSpace × (ℕ → Choice),
          ((count canonicalGap t z.1 - count canonicalGap r z.1 : ℕ) : ℝ) ∂P :=
        integral_congr_ae hlageq
      _ = _ := integral_canonicalCountSub_dynkin ω start hrt
  rw [hlmean] at hbound
  change (∫ z, Complex.normSq (completedJumpTerminalRawProcess i F ω start τ z -
    completedJumpTerminalRawProcess i F ω start σ z) ∂P) ≤ _ at hbound
  rw [independentQuenchedLaw_eq_dynkin]
  exact hbound

/-- Faithfully amplitude-normalized stopped tail estimate.  Division of the
path by a positive `a` divides its squared increment by `a²`; no normalization
is absorbed into the energy cap. -/
theorem measureReal_normalized_completedJumpTerminalIncrement_le_energyCap_mul
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hσ : IsStoppingTime completedJumpFiltration σ)
    (hτ : IsStoppingTime completedJumpFiltration τ) (hστ : σ ≤ τ)
    (hτfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htailσ : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < σ z})
    (htailτ : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z})
    {k : ℕ} (hlag : ∀ z, (τ z).untopA ≤ (σ z).untopA + k)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | ε ≤ ‖completedJumpTerminalRawProcess i F ω start τ z -
        completedJumpTerminalRawProcess i F ω start σ z‖ ^ 2 / a ^ 2} ≤
      completedJumpEnergyCap i F ω start * (k : ℝ) / (ε * a ^ 2) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let D := completedJumpTerminalRawProcess i F ω start τ -
    completedJumpTerminalRawProcess i F ω start σ
  let c := ε * a ^ 2
  let Y := fun z => Complex.normSq (D z) / c
  let A := {z | ε ≤ ‖D z‖ ^ 2 / a ^ 2}
  have hc : 0 < c := mul_pos hε (sq_pos_of_pos ha)
  have hσfin : ∀ᵐ z ∂P, σ z ≠ ⊤ :=
    hτfin.mono fun z hz => ne_top_of_le_ne_top hz (hστ z)
  have hMσ : MemLp (completedJumpTerminalRawProcess i F ω start σ) 2 P :=
    memLp_completedJumpTerminalRawProcess i F ω start hσ hσfin htailσ
  have hMτ : MemLp (completedJumpTerminalRawProcess i F ω start τ) 2 P :=
    memLp_completedJumpTerminalRawProcess i F ω start hτ hτfin htailτ
  have hD : MemLp D 2 P := hMτ.sub hMσ
  have hDsq : Integrable (fun z => Complex.normSq (D z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hD.integrable_norm_pow (by norm_num)
  have hY : Integrable Y P := by
    have h := hDsq.const_mul c⁻¹
    simpa only [Y, div_eq_mul_inv, mul_comm] using h
  have hYnonneg : 0 ≤ᵐ[P] Y := by
    filter_upwards with z
    exact div_nonneg (Complex.normSq_nonneg _) hc.le
  have hA : A = {z | 1 ≤ Y z} := by
    ext z
    dsimp only [A, Y, c, D]
    simp only [Set.mem_ofPred_eq, Pi.sub_apply]
    rw [Complex.normSq_eq_norm_sq, le_div_iff₀ (sq_pos_of_pos ha),
      le_div_iff₀ hc, one_mul]
  have hmeasure : P A ≤ ENNReal.ofReal (∫ z, Y z ∂P) := by
    rw [hA]
    exact hY.measure_le_integral hYnonneg (fun z hz => hz)
  have hYint_nonneg : 0 ≤ ∫ z, Y z ∂P := by
    apply integral_nonneg
    intro z
    exact div_nonneg (Complex.normSq_nonneg _) hc.le
  have hreal : P.real A ≤ ∫ z, Y z ∂P := by
    rw [measureReal_def]
    have h := (ENNReal.toReal_le_toReal (measure_ne_top P A)
      ENNReal.ofReal_ne_top).2 hmeasure
    simpa only [ENNReal.toReal_ofReal hYint_nonneg] using h
  have hbound : (∫ z, Complex.normSq (D z) ∂P) ≤
      completedJumpEnergyCap i F ω start * (k : ℝ) := by
    exact integral_normSq_completedJumpTerminalIncrement_le_energyCap_mul
      i F ω start hσ hτ hστ hτfin htailσ htailτ hlag
  change P.real A ≤ completedJumpEnergyCap i F ω start * (k : ℝ) / c
  calc
    P.real A ≤ ∫ z, Y z ∂P := hreal
    _ = (∫ z, Complex.normSq (D z) ∂P) / c := by
      simp only [Y, div_eq_mul_inv]
      rw [integral_mul_const]
    _ ≤ completedJumpEnergyCap i F ω start * (k : ℝ) / c :=
      div_le_div_of_nonneg_right hbound hc.le

/-- Normalized real-time first-arrival modulus.  The exact Poisson mean of
the count lag gives the elapsed-time numerator; there is no deterministic
count-lag premise in this specialization. -/
theorem measureReal_normalized_completedArrivalStoppedProcess_sub_le_two_energyCap_mul
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r t : ℝ≥0} (hrt : r ≤ t) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    (independentQuenchedLaw ω start).real
      {z | ε ≤ ‖completedArrivalStoppedProcess i F ω start t z -
        completedArrivalStoppedProcess i F ω start r z‖ ^ 2 / a ^ 2} ≤
      completedJumpEnergyCap i F ω start * (2 * ((t - r : ℝ≥0) : ℝ)) /
        (ε * a ^ 2) := by
  rw [independentQuenchedLaw_eq_dynkin]
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let D := completedArrivalStoppedProcess i F ω start t -
    completedArrivalStoppedProcess i F ω start r
  let c := ε * a ^ 2
  let Y := fun z => Complex.normSq (D z) / c
  let A := {z | ε ≤ ‖D z‖ ^ 2 / a ^ 2}
  have hc : 0 < c := mul_pos hε (sq_pos_of_pos ha)
  have hMr : MemLp (completedArrivalStoppedProcess i F ω start r) 2 P :=
    memLp_completedJumpRawProcess_firstArrivalAfter_two i F ω start r
  have hMt : MemLp (completedArrivalStoppedProcess i F ω start t) 2 P :=
    memLp_completedJumpRawProcess_firstArrivalAfter_two i F ω start t
  have hD : MemLp D 2 P := hMt.sub hMr
  have hDsq : Integrable (fun z => Complex.normSq (D z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hD.integrable_norm_pow (by norm_num)
  have hY : Integrable Y P := by
    have h := hDsq.const_mul c⁻¹
    simpa only [Y, div_eq_mul_inv, mul_comm] using h
  have hYnonneg : 0 ≤ᵐ[P] Y := by
    filter_upwards with z
    exact div_nonneg (Complex.normSq_nonneg _) hc.le
  have hA : A = {z | 1 ≤ Y z} := by
    ext z
    dsimp only [A, Y, c, D]
    simp only [Set.mem_ofPred_eq, Pi.sub_apply]
    rw [Complex.normSq_eq_norm_sq, le_div_iff₀ (sq_pos_of_pos ha),
      le_div_iff₀ hc, one_mul]
  have hmeasure : P A ≤ ENNReal.ofReal (∫ z, Y z ∂P) := by
    rw [hA]
    exact hY.measure_le_integral hYnonneg (fun z hz => hz)
  have hYint_nonneg : 0 ≤ ∫ z, Y z ∂P := by
    apply integral_nonneg
    intro z
    exact div_nonneg (Complex.normSq_nonneg _) hc.le
  have hreal : P.real A ≤ ∫ z, Y z ∂P := by
    rw [measureReal_def]
    have h := (ENNReal.toReal_le_toReal (measure_ne_top P A)
      ENNReal.ofReal_ne_top).2 hmeasure
    simpa only [ENNReal.toReal_ofReal hYint_nonneg] using h
  have hbound : (∫ z, Complex.normSq (D z) ∂P) ≤
      completedJumpEnergyCap i F ω start * (2 * ((t - r : ℝ≥0) : ℝ)) := by
    have h := integral_normSq_completedArrivalStoppedProcess_sub_le_two_energyCap_mul
      i F ω start hrt
    rw [independentQuenchedLaw_eq_dynkin] at h
    exact h
  change P.real A ≤ completedJumpEnergyCap i F ω start *
    (2 * ((t - r : ℝ≥0) : ℝ)) / c
  calc
    P.real A ≤ ∫ z, Y z ∂P := hreal
    _ = (∫ z, Complex.normSq (D z) ∂P) / c := by
      simp only [Y, div_eq_mul_inv]
      rw [integral_mul_const]
    _ ≤ completedJumpEnergyCap i F ω start * (2 * ((t - r : ℝ≥0) : ℝ)) / c :=
      div_le_div_of_nonneg_right hbound hc.le

end

end SquareIce.FullPlaneWalk.CompletedArrival.StoppedModulus
