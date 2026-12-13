import SquareIce.Probability.Martingale.CompletedJumpSecondMoment

/-!
# Finite predictable brackets of the completed-jump process

This module iterates the exact one-jump second-moment update.  The result is
an arbitrary finite-block conditional second-moment identity on the actual
product clock/skeleton space.  Its bracket terms retain the literal
history-dependent outgoing-choice kernel and the centred rate-two holding-time
variance.  No independence of increments, fixed-real-time bracket, time
integral, normalized limit, or FCLT is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk

/-- Conditional finite-block second-moment iteration for a complex process.
The index convention is the completed-jump convention: `B a` is revealed by
the step from `M (a+1)` to `M (a+2)`, and the past at that step is `ℱ (a+1)`. -/
theorem condExp_normSq_add_eq_initial_add_sum_condExp
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    (M : ℕ → Ω → ℂ) (B : ℕ → Ω → ℝ)
    (hM_int : ∀ n, Integrable (fun z => Complex.normSq (M n z)) μ)
    (hB_int : ∀ n, Integrable (B n) μ)
    (hM_meas : ∀ a, StronglyMeasurable[ℱ (a + 1)]
      (fun z => Complex.normSq (M (a + 1) z)))
    (hstep : ∀ a, μ[fun z => Complex.normSq (M (a + 2) z) | ℱ (a + 1)] =ᵐ[μ]
      fun z => Complex.normSq (M (a + 1) z) + B a z)
    (a n : ℕ) :
    μ[fun z => Complex.normSq (M (a + n + 1) z) | ℱ (a + 1)] =ᵐ[μ]
      fun z => Complex.normSq (M (a + 1) z) +
        ∑ k ∈ Finset.range n, μ[B (a + k) | ℱ (a + 1)] z := by
  induction n generalizing a with
  | zero =>
      have hself := condExp_of_stronglyMeasurable (ℱ.le (a + 1)) (hM_meas a)
        (hM_int (a + 1))
      filter_upwards with z
      simpa only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, add_zero] using
        congrFun hself z
  | succ n ih =>
      have houter : ℱ (a + 1) ≤ ℱ (a + n + 1) :=
        ℱ.mono (by omega)
      have htower := condExp_condExp_of_le (μ := μ)
        (f := fun z => Complex.normSq (M (a + n + 2) z)) houter (ℱ.le (a + n + 1))
      have hcongr := condExp_congr_ae (μ := μ) (m := ℱ (a + 1)) (hstep (a + n))
      have hadd := condExp_add (μ := μ) (hM_int (a + n + 1)) (hB_int (a + n))
        (ℱ (a + 1))
      filter_upwards [htower, hcongr, hadd, ih a] with z hz_tower hz_congr hz_add hz_ih
      simp only [Pi.add_apply] at hz_add ⊢
      rw [show a + (n + 1) + 1 = a + n + 2 by omega, Finset.sum_range_succ]
      change μ[μ[fun z => Complex.normSq (M (a + n + 2) z) | ℱ (a + n + 1)] |
        ℱ (a + 1)] z = _ at hz_tower
      change μ[μ[fun z => Complex.normSq (M (a + n + 2) z) | ℱ (a + n + 1)] |
        ℱ (a + 1)] z = _ at hz_congr
      rw [← hz_tower, hz_congr]
      change μ[(fun z => Complex.normSq (M (a + n + 1) z)) + B (a + n) |
        ℱ (a + 1)] z = _
      rw [hz_add, hz_ih]
      ring


/-- Square integrability in elementary `Integrable` form for the completed
process, obtained from its proved quenched `L²` bound. -/
lemma integrable_normSq_completedJumpRawProcess (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    Integrable (fun z => Complex.normSq (completedJumpRawProcess i F ω start n z))
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hmeas : StronglyMeasurable (completedJumpRawProcess i F ω start n) :=
    (adapted_completedJumpRawProcess i F ω start n).mono (completedJumpFiltration.le n)
  have h := (memLp_two_iff_integrable_sq_norm
    (μ := dynkinQuenchedClockSkeletonLaw ω start) hmeas.aestronglyMeasurable).1
    (memLp_completedJumpRawProcess i F ω start n)
  simpa only [Complex.normSq_eq_norm_sq] using h

/-- The literal prefix-indexed bracket density is integrable.  This is not
proved from an assumed uniform second-moment bound: it is transported from
the exact conditional expectation of the next innovation's second moment. -/
lemma integrable_completedJumpNextSecondMoment_prefix
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (a : ℕ) :
    Integrable (fun z => completedJumpNextSecondMoment i F ω start
      (completedJumpPrefix a z)) (dynkinQuenchedClockSkeletonLaw ω start) := by
  exact integrable_condExp.congr
    (condExp_normSq_rawContinuousDynkinInnovation_succ i F ω start a)

/-- The accumulated predictable second-moment terms for the future block
`[a+1,a+n+1]`.  The initial value `M (a+1)` is already measurable at the
conditioning time, and the sum therefore runs over `a,a+1,...,a+n-1`. -/
def completedJumpFutureBracket (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (a n : ℕ)
    (z : (ℕ → ℝ) × (ℕ → Choice)) : ℝ :=
  ∑ k ∈ Finset.range n, completedJumpNextSecondMoment i F ω start
    (completedJumpPrefix (a + k) z)

lemma completedJumpFutureBracket_nonneg (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (a n : ℕ)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    0 ≤ completedJumpFutureBracket i F ω start a n z := by
  unfold completedJumpFutureBracket
  exact Finset.sum_nonneg fun k _hk =>
    completedJumpNextSecondMoment_nonneg i F ω start (completedJumpPrefix (a + k) z)

lemma integrable_completedJumpFutureBracket (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (a n : ℕ) :
    Integrable (completedJumpFutureBracket i F ω start a n)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  unfold completedJumpFutureBracket
  exact integrable_finsetSum _ fun k _hk =>
    integrable_completedJumpNextSecondMoment_prefix i F ω start (a + k)

/-- **Arbitrary finite-block conditional second moment of the actual
completed-jump process.**  The past is the root's `completedJumpFiltration`
at `a+1`, hence literally `piLE a` for both clocks and choices.  The right
side contains the full future history-dependent bracket terms; no product
law or independence of the different increments is introduced. -/
theorem condExp_normSq_completedJumpRawProcess_add
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (a n : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[
      fun z => Complex.normSq (completedJumpRawProcess i F ω start (a + n + 1) z) |
        completedJumpFiltration (a + 1)] =ᵐ[dynkinQuenchedClockSkeletonLaw ω start]
      fun z => Complex.normSq (completedJumpRawProcess i F ω start (a + 1) z) +
        ∑ k ∈ Finset.range n,
          (dynkinQuenchedClockSkeletonLaw ω start)[
            fun z => completedJumpNextSecondMoment i F ω start
              (completedJumpPrefix (a + k) z) |
            completedJumpFiltration (a + 1)] z := by
  apply condExp_normSq_add_eq_initial_add_sum_condExp completedJumpFiltration
    (completedJumpRawProcess i F ω start)
    (fun a z => completedJumpNextSecondMoment i F ω start (completedJumpPrefix a z))
  · exact integrable_normSq_completedJumpRawProcess i F ω start
  · exact integrable_completedJumpNextSecondMoment_prefix i F ω start
  · intro a
    exact Complex.continuous_normSq.comp_stronglyMeasurable
      (adapted_completedJumpRawProcess i F ω start (a + 1))
  · exact condExp_normSq_completedJumpRawProcess_succ i F ω start


/-- **Compensated-square form of the finite-block identity.**  The entire
future bracket sum, not merely its expectation, is subtracted inside the
conditional expectation.  Its conditional law is then exactly the square at
the already observed initial completed arrival. -/
theorem condExp_normSq_sub_completedJumpFutureBracket
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (a n : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[
      fun z => Complex.normSq (completedJumpRawProcess i F ω start (a + n + 1) z) -
        completedJumpFutureBracket i F ω start a n z |
        completedJumpFiltration (a + 1)] =ᵐ[dynkinQuenchedClockSkeletonLaw ω start]
      fun z => Complex.normSq (completedJumpRawProcess i F ω start (a + 1) z) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let Q := fun z => Complex.normSq (completedJumpRawProcess i F ω start (a + n + 1) z)
  let V := completedJumpFutureBracket i F ω start a n
  have hbracket : V = ∑ k ∈ Finset.range n,
      (fun z => completedJumpNextSecondMoment i F ω start
        (completedJumpPrefix (a + k) z)) := by
    dsimp only [V]
    unfold completedJumpFutureBracket
    rw [Finset.sum_fn]
  have hsum : P[V | completedJumpFiltration (a + 1)] =ᵐ[P]
      ∑ k ∈ Finset.range n, P[
        fun z => completedJumpNextSecondMoment i F ω start
          (completedJumpPrefix (a + k) z) | completedJumpFiltration (a + 1)] := by
    rw [hbracket]
    exact condExp_finsetSum (fun k _hk =>
      integrable_completedJumpNextSecondMoment_prefix i F ω start (a + k)) _
  have hsub := condExp_sub (μ := P)
    (integrable_normSq_completedJumpRawProcess i F ω start (a + n + 1))
    (integrable_completedJumpFutureBracket i F ω start a n)
    (completedJumpFiltration (a + 1))
  have hmain := condExp_normSq_completedJumpRawProcess_add i F ω start a n
  change P[Q - V | completedJumpFiltration (a + 1)] =ᵐ[P]
    fun z => Complex.normSq (completedJumpRawProcess i F ω start (a + 1) z)
  filter_upwards [hsub, hsum, hmain] with z hz_sub hz_sum hz_main
  rw [hz_sub]
  change P[Q | completedJumpFiltration (a + 1)] z -
    P[V | completedJumpFiltration (a + 1)] z = _
  rw [hz_main]
  have hz_sum' : P[V | completedJumpFiltration (a + 1)] z =
      ∑ k ∈ Finset.range n, P[
        fun z => completedJumpNextSecondMoment i F ω start
          (completedJumpPrefix (a + k) z) | completedJumpFiltration (a + 1)] z := by
    simpa only [Finset.sum_apply] using hz_sum
  rw [hz_sum']
  ring


/-- Exact integrated finite-block second moment.  This is a statement about
completed arrivals, not a claim that a sum over arrival indices is a Lebesgue
time integral. -/
theorem integral_normSq_completedJumpRawProcess_add_eq_initial_add_bracket
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (a n : ℕ) :
    (∫ z, Complex.normSq (completedJumpRawProcess i F ω start (a + n + 1) z)
      ∂dynkinQuenchedClockSkeletonLaw ω start) =
    (∫ z, Complex.normSq (completedJumpRawProcess i F ω start (a + 1) z)
      ∂dynkinQuenchedClockSkeletonLaw ω start) +
    ∫ z, completedJumpFutureBracket i F ω start a n z
      ∂dynkinQuenchedClockSkeletonLaw ω start := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hcond := condExp_normSq_sub_completedJumpFutureBracket i F ω start a n
  have hcomp : (∫ z, (Complex.normSq (completedJumpRawProcess i F ω start (a + n + 1) z) -
      completedJumpFutureBracket i F ω start a n z) ∂P) =
      ∫ z, Complex.normSq (completedJumpRawProcess i F ω start (a + 1) z) ∂P := by
    calc
      _ = ∫ z, P[fun z =>
          Complex.normSq (completedJumpRawProcess i F ω start (a + n + 1) z) -
            completedJumpFutureBracket i F ω start a n z |
          completedJumpFiltration (a + 1)] z ∂P :=
        (integral_condExp (completedJumpFiltration.le (a + 1))).symm
      _ = _ := integral_congr_ae hcond
  have hsplit := integral_sub
    (integrable_normSq_completedJumpRawProcess i F ω start (a + n + 1))
    (integrable_completedJumpFutureBracket i F ω start a n)
  dsimp only [P] at hcomp hsplit ⊢
  rw [hsplit] at hcomp
  linarith

end

end SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
