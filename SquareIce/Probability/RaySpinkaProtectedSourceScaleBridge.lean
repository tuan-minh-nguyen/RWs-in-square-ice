import SquareIce.Probability.RaySpinkaProtectedHistoryLimit
import SquareIce.Probability.RaySpinkaProtectedNativeInputsClient
import SquareIce.Probability.RaySpinkaGuardedAnnulusLoss

set_option warningAsError true
set_option autoImplicit false

/-!
# The source scale on stopped protected histories

Ray--Spinka's `S_i` is the largest dyadic exponent enclosed by the primed
domain, with failure represented by `-1`.  On domains satisfying the explicit
unit-box guard, `sourceScale` uses exactly the natural-number encoding
`S_i + 1`; its zero fallback also treats smaller surviving domains
conservatively.  This file proves the exact relation to the existing stopped
loss and transports the guarded two-annulus estimate to the literal
`ProtectedHistoryInput.conditionalDecrement` shape.  Surviving domains which
do not contain the unit box are not silently assigned an exponent enclosure.

The same identities are proved for the published paired source recursion and
its actual prefix filtration.  No two-attempt probability, success event,
common-law statement, whole-box disagreement bound, or convergence assertion
is supplied here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess.ScaleBridge

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.NativeInputs
open SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client
open SquareIce.RaySpinka.PairedAdaptiveRecursion
open SquareIce.RaySpinka.SourceSimpleRecursion

noncomputable section

variable {Ω : Type*}

/-- On a domain containing the unit box, the encoded source scale is exactly
its enclosed exponent plus one. -/
lemma sourceScale_some_of_unit {v : Lattice} {D : Finset Lattice}
    (hD : vertexBox v (2 ^ 0) ⊆ D) :
    sourceScale v (some D) = enclosedDyadicExponent D v + 1 := by
  classical
  have hD' : vertexBox v 1 ⊆ D := by simpa using hD
  simp [sourceScale, hD']

/-- An exponent-sized box enclosure supplies the unit-box guard. -/
lemma unitBox_of_scaleBox {v : Lattice} {D : Finset Lattice} {s : ℕ}
    (hD : vertexBox v (2 ^ s) ⊆ D) : vertexBox v (2 ^ 0) ⊆ D := by
  exact (vertexBox_subset_vertexBox v
    (Nat.pow_le_pow_right (by omega) (Nat.zero_le s))).trans hD

/-- The source scale is the stated exponent plus one when its enclosure is
actually certified. -/
lemma sourceScale_some_eq_add_one_of_scaleBox {v : Lattice} {D : Finset Lattice}
    {s : ℕ} (hs : enclosedDyadicExponent D v = s)
    (hD : vertexBox v (2 ^ s) ⊆ D) :
    sourceScale v (some D) = s + 1 := by
  rw [sourceScale_some_of_unit (unitBox_of_scaleBox hD), hs]

/-- Every valid stopped transition is nonincreasing for the encoded source
scale, including both failure constructors and the absorbing state. -/
lemma sourceScale_mono_of_stoppedStep {h h' : Lattice → ℤ} {v : Lattice}
    {old new newPrime : Option (Finset Lattice)}
    (T : Equation47M5.StoppedStepSpec h h' v old new newPrime) :
    sourceScale v newPrime ≤ sourceScale v old := by
  cases T with
  | noFirst old hno => simp [sourceScale]
  | noSecond old E hnested first hno => simp [sourceScale]
  | next old E D' hnested hprime first second =>
      exact sourceScale_mono_of_subset (hprime.trans hnested)
  | stopped => exact le_rfl

/-- On a stopped transition, the drop of `sourceScale` is exactly the existing
stopped dyadic loss.  The second guard is essential: a surviving new domain
without a unit box has source scale zero, and is not assigned a positive
exponent enclosure. -/
lemma sourceScale_sub_eq_stoppedDyadicLoss_of_stoppedStep
    {h h' : Lattice → ℤ} {v : Lattice}
    {old new newPrime : Option (Finset Lattice)}
    (T : Equation47M5.StoppedStepSpec h h' v old new newPrime)
    (hold : ∀ D, old = some D → vertexBox v (2 ^ 0) ⊆ D)
    (hnew : ∀ D, newPrime = some D → vertexBox v (2 ^ 0) ⊆ D) :
    sourceScale v old - sourceScale v newPrime =
      Equation47M5.stoppedDyadicLoss (v := v) old newPrime := by
  cases T with
  | noFirst D hno =>
      rw [sourceScale_some_of_unit (hold D rfl)]
      simp [sourceScale, Equation47M5.stoppedDyadicLoss]
  | noSecond D E hnested first hno =>
      rw [sourceScale_some_of_unit (hold D rfl)]
      simp [sourceScale, Equation47M5.stoppedDyadicLoss]
  | next D E D' hnested hprime first second =>
      rw [sourceScale_some_of_unit (hold D rfl),
        sourceScale_some_of_unit (hnew D' rfl)]
      simp only [Equation47M5.stoppedDyadicLoss, dyadicRadiusDecrement]
      omega
  | stopped => simp [sourceScale, Equation47M5.stoppedDyadicLoss]

/-- Process form of the exact source-loss/stopped-loss identity. -/
lemma sourceLoss_eq_stoppedDyadicLoss_of_stoppedStep
    {v : Lattice} {prime unprimed : ℕ → Ω → Option (Finset Lattice)}
    {h h' : ℕ → Ω → Lattice → ℤ} {i : ℕ} {ω : Ω}
    (T : Equation47M5.StoppedStepSpec (h i ω) (h' i ω) v
      (prime i ω) (unprimed i ω) (prime (i + 1) ω))
    (hold : ∀ D, prime i ω = some D → vertexBox v (2 ^ 0) ⊆ D)
    (hnew : ∀ D, prime (i + 1) ω = some D → vertexBox v (2 ^ 0) ⊆ D) :
    sourceLoss v prime i ω =
      Equation47M5.stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) := by
  exact sourceScale_sub_eq_stoppedDyadicLoss_of_stoppedStep T hold hnew

/-- The guarded live-annulus inputs imply the literal conditional decrement
field used by `ProtectedHistoryInput`, with its union-bound constant `2 * C`.
No unguarded, zero-radius annulus estimate is used. -/
theorem condExpKernel_sourceLoss_le_of_guarded_annulus
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : Lattice}
    {prime unprimed : ℕ → Ω → Option (Finset Lattice)}
    {h h' : ℕ → Ω → Lattice → ℤ} {s : ℕ → Ω → ℕ} {C c : ℝ}
    (T : ∀ i ω, Equation47M5.StoppedStepSpec (h i ω) (h' i ω) v
      (prime i ω) (unprimed i ω) (prime (i + 1) ω))
    (hs : ∀ i ω D, prime i ω = some D → enclosedDyadicExponent D v = s i ω)
    (hbox : ∀ i ω D, prime i ω = some D → vertexBox v (2 ^ s i ω) ⊆ D)
    (hfirst : ∀ i t : ℕ, ∀ᵐ ω ∂(μ.trim (ℱ.le i)),
      (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
        {ω' | prime i ω' ≠ none ∧ 2 * t ≤ s i ω' ∧
          ¬ Equation47M5.DyadicSixLoop (h i ω') v (s i ω' - t) (s i ω')} ≤
        C * Real.exp (-c * t))
    (hsecond : ∀ i t : ℕ, ∀ᵐ ω ∂(μ.trim (ℱ.le i)),
      (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
        {ω' | prime i ω' ≠ none ∧ 2 * t ≤ s i ω' ∧
          ¬ Equation47M5.DyadicSixLoop (h' i ω') v
            (s i ω' - 2 * t) (s i ω' - t)} ≤ C * Real.exp (-c * t)) :
    ∀ i, ∀ᵐ ω ∂(μ.trim (ℱ.le i)), ∀ u : ℕ,
      (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
        {ω' | 2 * u + 1 ≤ sourceLoss v prime i ω'} ≤
          (2 * C) * Real.exp (-c * u) := by
  intro i
  rw [ae_all_iff]
  intro u
  filter_upwards [hfirst i u, hsecond i u] with ω hωfirst hωsecond
  have hbound := Equation47M5.measureReal_stopped_large_loss_le_two_mul_exp_guarded
    (Q := condExpKernel (mΩ := mΩ) μ (ℱ i) ω)
    (T i) (hs i) (hbox i) hωfirst hωsecond
  rw [show {ω' | 2 * u + 1 ≤ sourceLoss v prime i ω'} =
      {ω' | 2 * u + 1 ≤ Equation47M5.stoppedDyadicLoss (v := v)
        (prime i ω') (prime (i + 1) ω')} by
    ext ω'
    change (2 * u + 1 ≤ sourceLoss v prime i ω') ↔
      (2 * u + 1 ≤ Equation47M5.stoppedDyadicLoss (v := v)
        (prime i ω') (prime (i + 1) ω'))
    rw [sourceLoss_eq_stoppedDyadicLoss_of_stoppedStep (T i ω')
      (fun D hD => unitBox_of_scaleBox (hbox i ω' D hD))
      (fun D hD => unitBox_of_scaleBox (hbox (i + 1) ω' D hD))]]
  exact hbound

/-- One recursion equation for the published paired stopped iterate. -/
lemma pairedProtectedIterate_succ {v : Lattice} (start : Ω → OrderedCurrentPair v)
    (i : ℕ) (ω : Ω) :
    pairedProtectedIterate start (i + 1) ω =
      (pairedProtectedIterate start i ω).bind pairedSourceSimpleNext? := by
  rfl

/-- Two surviving consecutive paired states have nested actual high-current
root domains. -/
lemma pairedProtected_domain_subset_of_survivors {v : Lattice}
    {start : Ω → OrderedCurrentPair v} {i : ℕ} {ω : Ω}
    {p q : OrderedCurrentPair v}
    (hp : pairedProtectedIterate start i ω = some p)
    (hq : pairedProtectedIterate start (i + 1) ω = some q) :
    q.high.root.certificate.enclosed ⊆ p.high.root.certificate.enclosed := by
  rw [pairedProtectedIterate_succ, hp] at hq
  have hnext : pairedSourceSimpleNext? p = some q := by simpa using hq
  exact sourceSimpleNext?_enclosed_subset (pairedSourceSimpleNext?_spec hnext).1

/-- The encoded scale of the actual paired stopped recursion is monotone.
Failure is permanent; no replacement domain or postulated nesting is used. -/
theorem pairedProtectedSourceScale_mono {v : Lattice}
    (start : Ω → OrderedCurrentPair v) (i : ℕ) (ω : Ω) :
    sourceScale v (pairedProtectedPrime start (i + 1) ω) ≤
      sourceScale v (pairedProtectedPrime start i ω) := by
  cases hp : pairedProtectedIterate start i ω with
  | none =>
      have hq : pairedProtectedIterate start (i + 1) ω = none := by
        rw [pairedProtectedIterate_succ, hp]
        rfl
      simp [pairedProtectedPrime, hp, hq]
  | some p =>
      cases hq : pairedProtectedIterate start (i + 1) ω with
      | none => simp [pairedProtectedPrime, hp, hq, sourceScale]
      | some q =>
          have hsub := pairedProtected_domain_subset_of_survivors hp hq
          simp only [pairedProtectedPrime, hp, hq, Option.map_some]
          exact sourceScale_mono_of_subset hsub

/-- The published paired protected scale is precisely the unshifted exponent;
the source scale adds the one which encodes the `-1` failure sentinel. -/
theorem pairedProtectedSourceScale_eq {v : Lattice}
    {start : Ω → OrderedCurrentPair v} {i : ℕ} {ω : Ω} {D : Finset Lattice}
    (hD : pairedProtectedPrime start i ω = some D)
    (hunit : vertexBox v (2 ^ 0) ⊆ D) :
    sourceScale v (pairedProtectedPrime start i ω) =
      pairedProtectedScale start i ω + 1 := by
  rw [hD, sourceScale_some_of_unit hunit, pairedProtectedScale_spec hD]

/-- For the actual paired stopped recursion, source loss and stopped loss are
equal whenever the old and new surviving domains contain the unit box. -/
theorem pairedProtectedSourceLoss_eq_stoppedDyadicLoss {v : Lattice}
    {start : Ω → OrderedCurrentPair v} {i : ℕ} {ω : Ω}
    (hold : ∀ D, pairedProtectedPrime start i ω = some D →
      vertexBox v (2 ^ 0) ⊆ D)
    (hnew : ∀ D, pairedProtectedPrime start (i + 1) ω = some D →
      vertexBox v (2 ^ 0) ⊆ D) :
    sourceLoss v (pairedProtectedPrime start) i ω =
      Equation47M5.stoppedDyadicLoss (v := v)
        (pairedProtectedPrime start i ω) (pairedProtectedPrime start (i + 1) ω) := by
  cases hp : pairedProtectedIterate start i ω with
  | none =>
      have hq : pairedProtectedIterate start (i + 1) ω = none := by
        rw [pairedProtectedIterate_succ, hp]
        rfl
      simp [sourceLoss, pairedProtectedPrime, hp, hq, sourceScale,
        Equation47M5.stoppedDyadicLoss]
  | some p =>
      cases hq : pairedProtectedIterate start (i + 1) ω with
      | none =>
          have hD : pairedProtectedPrime start i ω = some p.high.root.certificate.enclosed := by
            simp [pairedProtectedPrime, hp]
          rw [sourceLoss]
          simp only [pairedProtectedPrime, hp, hq, Option.map_some, Option.map_none,
            sourceScale_some_of_unit (hold _ hD)]
          simp [sourceScale, Equation47M5.stoppedDyadicLoss]
      | some q =>
          have hsub := pairedProtected_domain_subset_of_survivors hp hq
          have hD : pairedProtectedPrime start i ω = some p.high.root.certificate.enclosed := by
            simp [pairedProtectedPrime, hp]
          have hE : pairedProtectedPrime start (i + 1) ω = some q.high.root.certificate.enclosed := by
            simp [pairedProtectedPrime, hq]
          rw [sourceLoss]
          simp only [pairedProtectedPrime, hp, hq, Option.map_some,
            sourceScale_some_of_unit (hold _ hD), sourceScale_some_of_unit (hnew _ hE),
            Equation47M5.stoppedDyadicLoss, dyadicRadiusDecrement]
          omega

/-- Source loss is adapted to the genuine paired prefix filtration whenever
surviving domains satisfy the unit-box guard.  The proof transports the already
constructed stopped-loss adaptedness through the exact identity above. -/
theorem stronglyAdapted_pairedProtectedSourceLoss_on_prefix {v : Lattice}
    (start : Ω → OrderedCurrentPair v)
    (hunit : ∀ i ω D, pairedProtectedPrime start i ω = some D →
      vertexBox v (2 ^ 0) ⊆ D) :
    ∀ i, StronglyMeasurable[pairedHistoryFiltration start (i + 1)]
      (fun ω => (sourceLoss v (pairedProtectedPrime start) i ω : ℝ)) := by
  intro i
  have hstopped := stronglyAdapted_pairedProtectedLoss_on_prefix (v := v) start i
  have heq : (fun ω => (sourceLoss v (pairedProtectedPrime start) i ω : ℝ)) =
      (fun ω => (Equation47M5.stoppedDyadicLoss (v := v)
        (pairedProtectedPrime start i ω) (pairedProtectedPrime start (i + 1) ω) : ℝ)) := by
    funext ω
    exact congrArg (fun n : ℕ => (n : ℝ))
      (pairedProtectedSourceLoss_eq_stoppedDyadicLoss (hunit i ω) (hunit (i + 1) ω))
  rw [heq]
  exact hstopped

end

end SquareIce.RaySpinka.ProtectedIteration.SourceProcess.ScaleBridge
