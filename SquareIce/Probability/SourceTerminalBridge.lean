import SquareIce.RaySpinka.Iteration.ProtectedLaterKernel
import SquareIce.RaySpinka.Exploration.AdaptiveDeepHistory

set_option warningAsError true
set_option autoImplicit false

/-!
# Actual stopped-source terminal histories in the later protected kernel

This module realizes the retained coordinate of `LaterKernel` by an arbitrary
finite `AdaptiveDeepHistory.History`. Its optional domains are read from the
literal `sourceSimpleStoppedIterate`, not chosen as witnesses. The fresh law
is specialized only to the coincident-current branch
`oldPrime = current = terminalCurrent.γ`; on this branch the arbitrary-depth
source theorem identifies it with the terminal normalized uniform interior.

The retained predicate used below is the explicit zero-success exploration
predicate. It is not asserted to be the still-missing asymmetric paired
protected history. The new stage-two success, however, is the native common
zero return already used by `LaterKernel`.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.SourceTerminalBridge

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.ProcessInputs
open SquareIce.RaySpinka.ProtectedIteration.InitialTwoAttempt
open SquareIce.RaySpinka.ProtectedIteration.LaterRecursion
open SquareIce.RaySpinka.ProtectedIteration.LaterKernel
open SquareIce.RaySpinka.Cor43SourceGeometry
open SquareIce.RaySpinka.HistoryTwoStepSuccess
open SquareIce.RaySpinka.SecondLargeDomain
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.ProtectedIteration.NativeReturn
open SquareIce.RaySpinka.Cor43GenuineProbability
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.UnconditionedStoppedReturn
open SquareIce.RaySpinka.ExactProposition41GlobalMass
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.PairedAdaptiveRecursion
open SquareIce.RaySpinka.AdaptiveDeepHistory
open LoopGeometry

noncomputable section

local instance sourceTerminalPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance sourceTerminalDiscreteMeasurableSpace (α : Type*) :
    MeasurableSpace α := ⊤

local instance sourceTerminalDiscreteMeasurableSingletonClass (α : Type*) :
    MeasurableSingletonClass α := ⟨fun _ => MeasurableSet.of_discrete⟩

/-- The actual optional primed-domain process carried by a deep source
history. A failed source step remains `none`; no default domain is used. -/
def stoppedSourcePrime {v : ℤ × ℤ} {c : InteriorCurrent v}
    (H : History c) : ℕ → H.fibre → Option (Finset (ℤ × ℤ)) :=
  fun i h => (sourceSimpleStoppedIterate i (History.startCurrent h)).map
    (fun s => s.root.certificate.enclosed)

/-- The exploration-only retained predicate. The terminal common-zero
success constructed later is deliberately not back-propagated into this
prefix. -/
def explorationFailure {v : ℤ × ℤ} {c : InteriorCurrent v}
    (H : History c) : ℕ → H.fibre → Prop := fun _ _ => False

private lemma stoppedIterate_prefix_some {v : ℤ × ℤ}
    {s : ShiftedCurrent v} {n j : ℕ} {t : ShiftedCurrent v}
    (hj : j ≤ n) (hn : sourceSimpleStoppedIterate n s = some t) :
    ∃ u : ShiftedCurrent v, sourceSimpleStoppedIterate j s = some u := by
  induction n generalizing s j t with
  | zero =>
      have hj0 : j = 0 := by omega
      subst j
      exact ⟨s, rfl⟩
  | succ n ih =>
      cases hi : sourceSimpleStoppedIterate n s with
      | none => simp [sourceSimpleStoppedIterate, hi] at hn
      | some u =>
          by_cases hjn : j ≤ n
          · exact ih (s := s) (j := j) (t := u) hjn hi
          · have hjeq : j = n + 1 := by omega
            subst j
            exact ⟨t, hn⟩

private lemma stoppedIterate_enclosed_subset_of_prefix {v : ℤ × ℤ}
    {s : ShiftedCurrent v} {n j : ℕ} {t u : ShiftedCurrent v}
    (hj : j ≤ n) (hn : sourceSimpleStoppedIterate n s = some t)
    (hu : sourceSimpleStoppedIterate j s = some u) :
    t.root.certificate.enclosed ⊆ u.root.certificate.enclosed := by
  induction n generalizing s j t u with
  | zero =>
      have hj0 : j = 0 := by omega
      subst j
      simp only [sourceSimpleStoppedIterate, Option.some.injEq] at hn hu
      cases hn
      cases hu
      exact Finset.Subset.refl _
  | succ n ih =>
      cases hi : sourceSimpleStoppedIterate n s with
      | none => simp [sourceSimpleStoppedIterate, hi] at hn
      | some w =>
          by_cases hjn : j ≤ n
          · have hnext : sourceSimpleNext? w = some t := by
              simpa only [sourceSimpleStoppedIterate, hi, Option.bind_some] using hn
            have hwu : w.root.certificate.enclosed ⊆ u.root.certificate.enclosed :=
              ih (s := s) (j := j) (t := w) (u := u) hjn hi hu
            exact (sourceSimpleNext?_enclosed_subset hnext).trans hwu
          · have hjeq : j = n + 1 := by omega
            subst j
            have htu : t = u := Option.some.inj (hn.symm.trans hu)
            cases htu
            exact Finset.Subset.refl _

/-- A coincident-current `DomainData` presents the actual terminal source as
both the retained old-prime domain and the next current domain. The new
prime and all scale obligations remain explicit; no successor is invented. -/
@[reducible] def coincidentDomainData {v : ℤ × ℤ} (c : InteriorCurrent v)
    (K a s : ℕ) (newPrime : LoopGeometry v)
    (loss : BoundedLossGeometry v a s c.γ.enclosed newPrime.enclosed c.γ.enclosed)
    (oldExponent : enclosedDyadicExponent c.γ.enclosed v = s)
    (largeTest : K ≤ 2 ^ (s - a)) (one_le_a : 1 ≤ a) (a_le_s : a ≤ s) :
    DomainData v K a s where
  oldPrime := c.γ
  newPrime := newPrime
  current := c.γ
  loss := loss
  oldExponent := oldExponent
  largeTest := largeTest
  one_le_a := one_le_a
  a_le_s := a_le_s

/-- Specialization of `coincidentDomainData` to the terminal reference current
of an actual deep history. -/
@[reducible] def terminalDomainData {v : ℤ × ℤ} {c : InteriorCurrent v} (H : History c)
    (K a s : ℕ) (newPrime : LoopGeometry v)
    (loss : BoundedLossGeometry v a s H.terminalCurrent.γ.enclosed
      newPrime.enclosed H.terminalCurrent.γ.enclosed)
    (oldExponent : enclosedDyadicExponent H.terminalCurrent.γ.enclosed v = s)
    (largeTest : K ≤ 2 ^ (s - a)) (one_le_a : 1 ≤ a) (a_le_s : a ≤ s) :
    DomainData v K a s :=
  coincidentDomainData H.terminalCurrent K a s newPrime loss oldExponent largeTest
    one_le_a a_le_s

/-- Every actual deep-history sample survives to its terminal source and its
literal stopped domain at the terminal time is the old-prime domain of the
coincident-current data. -/
theorem stoppedSourcePrime_terminal {v : ℤ × ℤ} {K a s : ℕ}
    {c : InteriorCurrent v} (H : History c) (newPrime : LoopGeometry v)
    (loss : BoundedLossGeometry v a s H.terminalCurrent.γ.enclosed
      newPrime.enclosed H.terminalCurrent.γ.enclosed)
    (oldExponent : enclosedDyadicExponent H.terminalCurrent.γ.enclosed v = s)
    (largeTest : K ≤ 2 ^ (s - a)) (one_le_a : 1 ≤ a) (a_le_s : a ≤ s)
    (h : H.fibre) :
    stoppedSourcePrime H H.length h =
      some (coincidentDomainData H.terminalCurrent K a s newPrime loss oldExponent
        largeTest one_le_a a_le_s).oldPrime.enclosed := by
  obtain ⟨t, ht, hview⟩ := H.exists_sourceSimpleStoppedIterate_view h
    (s := History.startCurrent h) rfl
  rw [stoppedSourcePrime, ht, Option.map_some]
  have he := congrArg CurrentView.enclosed hview
  exact congrArg (fun D : Finset (ℤ × ℤ) => some D) he

/-- The actual stopped-source domains satisfy `laterDomainBridge` for every
choice of success predicate, in particular for `explorationFailure`. -/
theorem stoppedSource_laterDomainBridge {v : ℤ × ℤ} {K a s : ℕ}
    {c : InteriorCurrent v} (H : History c) (newPrime : LoopGeometry v)
    (loss : BoundedLossGeometry v a s H.terminalCurrent.γ.enclosed
      newPrime.enclosed H.terminalCurrent.γ.enclosed)
    (oldExponent : enclosedDyadicExponent H.terminalCurrent.γ.enclosed v = s)
    (largeTest : K ≤ 2 ^ (s - a)) (one_le_a : 1 ≤ a) (a_le_s : a ≤ s)
    (oldSuccess : ℕ → H.fibre → Prop) (C₀ r : ℕ) :
    laterDomainBridge (coincidentDomainData H.terminalCurrent K a s newPrime loss
      oldExponent largeTest one_le_a a_le_s) (stoppedSourcePrime H) oldSuccess C₀ r
      H.length := by
  intro h _hh
  exact stoppedSourcePrime_terminal H newPrime loss oldExponent largeTest
    one_le_a a_le_s h

/-- On the exploration-only predicate, every sample of the actual deep-history
fibre is a gated retained non-success prefix whenever the terminal
`DomainData` observation gate holds. Earlier source domains are proved to
contain the terminal domain; survival is not assumed separately. -/
theorem explorationFailure_mem_protectedNonSuccessEvent {v : ℤ × ℤ} {K a s : ℕ}
    {c : InteriorCurrent v} (H : History c) (newPrime : LoopGeometry v)
    (loss : BoundedLossGeometry v a s H.terminalCurrent.γ.enclosed
      newPrime.enclosed H.terminalCurrent.γ.enclosed)
    (oldExponent : enclosedDyadicExponent H.terminalCurrent.γ.enclosed v = s)
    (largeTest : K ≤ 2 ^ (s - a)) (one_le_a : 1 ≤ a) (a_le_s : a ≤ s)
    (r : ℕ)
    (hgate : observationConstant (coincidentDomainData H.terminalCurrent K a s
      newPrime loss oldExponent largeTest one_le_a a_le_s) * r ≤ 2 ^ s)
    (h : H.fibre) :
    h ∈ protectedNonSuccessEvent v (stoppedSourcePrime H) (explorationFailure H)
      (observationConstant (coincidentDomainData H.terminalCurrent K a s newPrime loss
        oldExponent largeTest one_le_a a_le_s)) r H.length := by
  obtain ⟨t, ht, hview⟩ := H.exists_sourceSimpleStoppedIterate_view h
    (s := History.startCurrent h) rfl
  have hterminal : t.root.certificate.enclosed =
      (coincidentDomainData H.terminalCurrent K a s newPrime loss oldExponent
        largeTest one_le_a a_le_s).oldPrime.enclosed := by
    exact congrArg CurrentView.enclosed hview
  rw [ProcessInputs.mem_protectedNonSuccessEvent_iff]
  constructor
  · intro j hj
    exact fun hs => hs
  · intro j hj
    obtain ⟨u, hu⟩ := stoppedIterate_prefix_some hj ht
    have hsub := stoppedIterate_enclosed_subset_of_prefix hj ht hu
    rw [stoppedSourcePrime, hu, Option.map_some, dyadicScaleGate_some]
    refine ⟨s, hgate, ?_⟩
    have hold : (coincidentDomainData H.terminalCurrent K a s newPrime loss
        oldExponent largeTest one_le_a a_le_s).oldPrime.enclosed ⊆
        u.root.certificate.enclosed := by
      rw [← hterminal]
      exact hsub
    exact (oldPrime_contains_prescaleBox (coincidentDomainData H.terminalCurrent
      K a s newPrime loss oldExponent largeTest one_le_a a_le_s)).trans hold

/-- The arbitrary-depth source terminal law is exactly the fresh normalized
uniform interior used on the coincident-current branch, with the terminal
current's own finite enumeration and nonemptiness witnesses. -/
theorem terminalInterior_law_eq_coincident_fresh {v : ℤ × ℤ}
    {c : InteriorCurrent v} (H : History c) :
    (History.law H).map (History.terminalInterior (H := H)) =
      @interiorUniformLaw v H.terminalCurrent.γ H.terminalCurrent.a 0
        H.terminalCurrent.fintype H.terminalCurrent.nonempty := by
  rw [History.law_map_terminalInterior]
  rfl

/-- Uniform normalized interiors do not depend on a second enumeration of the
same finite type. This is the comparison needed when a downstream theorem
uses instance binders instead of the current's stored instances. -/
theorem uniformInterior_eq_interiorUniformLaw {v : ℤ × ℤ} (c : InteriorCurrent v)
    [Fintype (InteriorExtension c.γ c.a 0)] [Nonempty (InteriorExtension c.γ c.a 0)] :
    History.uniformInterior c = interiorUniformLaw c.γ c.a 0 := by
  apply PMF.ext
  intro x
  simp only [History.uniformInterior, interiorUniformLaw, PMF.uniformOfFintype_apply]
  rw [@Fintype.card_congr _ _ c.fintype inferInstance (Equiv.refl _)]

/-- **Coincident-current continuation of an actual retained source history.**

The retained law is `History.law H` on a genuine deep-history fibre, and the
old domains are the literal stopped-source domains. Under the terminal gate,
every retained sample belongs to the exploration-only non-success prefix.
The new domains satisfy the exact `newPrime ⊆ current ⊆ oldPrime` chain. The
joint stop event has positive lower bound obtained only from the named fresh
exact-source inputs. Every point of that event yields the native common-zero
return certificate at absolute stage `H.length + 2`.

This does not construct the asymmetric history-varying current on a strict
`current ≠ oldPrime` branch, nor does it identify the exploration-only prefix
with the full paired protected non-success history. -/
theorem exists_actualSourceCoincidentContinuation {v : ℤ × ℤ} {K a s : ℕ}
    {c : InteriorCurrent v} (H : History c) (newPrime : LoopGeometry v)
    (loss : BoundedLossGeometry v a s H.terminalCurrent.γ.enclosed
      newPrime.enclosed H.terminalCurrent.γ.enclosed)
    (oldExponent : enclosedDyadicExponent H.terminalCurrent.γ.enclosed v = s)
    (largeTest : K ≤ 2 ^ (s - a)) (one_le_a : 1 ≤ a) (a_le_s : a ≤ s)
    [Fintype (InteriorExtension H.terminalCurrent.γ H.terminalCurrent.a 0)]
    [Nonempty (InteriorExtension H.terminalCurrent.γ H.terminalCurrent.a 0)]
    (ha : H.terminalCurrent.a.1 ∈ H.terminalCurrent.γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    (stop : InteriorExtension (terminalDomainData H K a s newPrime loss oldExponent
      largeTest one_le_a a_le_s).current H.terminalCurrent.a 0 → ℕ)
    (P : InteriorExactProposition41Input (terminalDomainData H K a s newPrime loss
      oldExponent largeTest one_le_a a_le_s).current H.terminalCurrent.a h0 stop)
    (SourceBound : DomainDataOutsideCountLeAnnulusIntersection
      (terminalDomainData H K a s newPrime loss oldExponent largeTest one_le_a a_le_s)
      H.terminalCurrent.a h0 stop)
    {aInner kInner : ℕ} (hk : 200 ≤ K) (haInner : 1 ≤ aInner)
    (hkInner : 200 ≤ kInner)
    (hscale : 2 ^ (s - a) = 2 ^ aInner * kInner)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * aInner)
    (hgeom : ∀ C j, j ≤ loopCountBound (terminalDomainData H K a s newPrime loss
      oldExponent largeTest one_le_a a_le_s) C →
      Nonempty (SurvivingExtension (terminalDomainData H K a s newPrime loss
        oldExponent largeTest one_le_a a_le_s).current H.terminalCurrent.a 0 h0
        (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry (terminalDomainData H K a s newPrime loss oldExponent
        largeTest one_le_a a_le_s).current H.terminalCurrent.a ha 0 h0
        (2 * zeroHeightReturnIndex j))
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ)
    (hdom : ∀ h : InteriorExtension (terminalDomainData H K a s newPrime loss
      oldExponent largeTest one_le_a a_le_s).current H.terminalCurrent.a 0,
      ∀ z ∈ H.terminalCurrent.γ.enclosed, |low z| ≤ |extendedHeight
        (terminalDomainData H K a s newPrime loss oldExponent largeTest one_le_a
          a_le_s).current h z|)
    (r : ℕ)
    (hgate : observationConstant (terminalDomainData H K a s newPrime loss oldExponent
      largeTest one_le_a a_le_s) * r ≤ 2 ^ s) :
    ∃ C : ℕ,
      let G := terminalDomainData H K a s newPrime loss oldExponent largeTest one_le_a a_le_s
      0 < 1 / (4 * Real.sqrt (loopCountBound G C + 2)) ∧
      1 / (4 * Real.sqrt (loopCountBound G C + 2)) < 1 ∧
      (∀ q : H.fibre × InteriorExtension G.current H.terminalCurrent.a 0,
        laterPrime G H.terminalCurrent.a h0 (stoppedSourcePrime H) (returnDepth G C)
          H.length H.length q = some G.oldPrime.enclosed ∧
        laterPrime G H.terminalCurrent.a h0 (stoppedSourcePrime H) (returnDepth G C)
          H.length (H.length + 1) q = some G.newPrime.enclosed ∧
        G.newPrime.enclosed ⊆ G.current.enclosed ∧
        G.current.enclosed ⊆ G.oldPrime.enclosed) ∧
      let ν := interiorUniformLaw G.current H.terminalCurrent.a 0
      let μ := (retainedIndependentLaw (History.law H) ν).toMeasure
      let A := {q : H.fibre × InteriorExtension G.current H.terminalCurrent.a 0 |
        protectedTau (laterSuccess G H.terminalCurrent.a h0 (explorationFailure H)
          beforeHeight middleHeight low (returnDepth G C) H.length)
          (H.length + 2) q ≤ H.length + 2}
      (History.law H).map (History.terminalInterior (H := H)) = ν ∧
      1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤ μ.real A ∧
      ∀ q : H.fibre × InteriorExtension G.current H.terminalCurrent.a 0, q ∈ A →
        ∃ δ : EssentialLoopDatum (extendedHeight G.current q.2) v,
          laterPrime G H.terminalCurrent.a h0 (stoppedSourcePrime H) (returnDepth G C)
            H.length (H.length + 2) q = some δ.certificate.enclosed ∧
          CommonZeroHeightLoop (essentialZeroAdaptiveState δ)
            (extendedHeight G.current q.2) low := by
  let _ := History.fibreFintype H
  obtain ⟨C, hpos, hb1, hbound⟩ := exists_twoAttempt_probability_lower_of_exactSource
    (terminalDomainData H K a s newPrime loss oldExponent largeTest one_le_a a_le_s)
    H.terminalCurrent.a ha h0 stop P SourceBound hk haInner hkInner hscale hlarge hgeom
    beforeHeight middleHeight low hdom
  let G := terminalDomainData H K a s newPrime loss oldExponent largeTest one_le_a a_le_s
  let ν := interiorUniformLaw G.current H.terminalCurrent.a 0
  let μ := (retainedIndependentLaw (History.law H) ν).toMeasure
  let A := {q : H.fibre × InteriorExtension G.current H.terminalCurrent.a 0 |
    protectedTau (laterSuccess G H.terminalCurrent.a h0 (explorationFailure H)
      beforeHeight middleHeight low (returnDepth G C) H.length)
      (H.length + 2) q ≤ H.length + 2}
  have hOld (h : H.fibre) :
      h ∈ protectedNonSuccessEvent v (stoppedSourcePrime H) (explorationFailure H)
        (observationConstant G) r H.length := by
    exact explorationFailure_mem_protectedNonSuccessEvent H newPrime loss oldExponent
      largeTest one_le_a a_le_s r hgate h
  refine ⟨C, hpos, hb1, ?_, ?_⟩
  · intro q
    exact later_nestedDomains_of_bridge G H.terminalCurrent.a h0
      (stoppedSource_laterDomainBridge H newPrime loss oldExponent largeTest one_le_a
        a_le_s (explorationFailure H) (observationConstant G) r) (hOld q.1)
  · have hfresh : 1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
        ν.toMeasure.real {x : InteriorExtension G.current H.terminalCurrent.a 0 |
          protectedTau (twoAttemptSuccess G H.terminalCurrent.a h0 beforeHeight
            middleHeight low (returnDepth G C)) 2 x ≤ 2} := by
      rw [← SecondLargeDomain.probability_eq_toMeasure_real _ MeasurableSet.of_discrete]
      exact hbound
    have hA : A = Set.univ ×ˢ {x : InteriorExtension G.current H.terminalCurrent.a 0 |
        protectedTau (twoAttemptSuccess G H.terminalCurrent.a h0 beforeHeight
          middleHeight low (returnDepth G C)) 2 x ≤ 2} := by
      ext ⟨h, x⟩
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq]
      have hsec := laterStop_section_of_old G H.terminalCurrent.a h0
        (oldPrime := stoppedSourcePrime H) (oldSuccess := explorationFailure H)
        (beforeHeight := beforeHeight) (middleHeight := middleHeight) (low := low)
        (beforeDepth := returnDepth G C) (C₀ := observationConstant G) (r := r)
        (n := H.length) (hOld h)
      change x ∈ Prod.mk h ⁻¹' A ↔ _
      rw [hsec]
      rfl
    have hprod : μ = (History.law H).toMeasure.prod ν.toMeasure := by
      dsimp only [μ]
      exact retainedIndependentLaw_toMeasure (History.law H) ν
    have hmeasure : μ.real A =
        ν.toMeasure.real {x : InteriorExtension G.current H.terminalCurrent.a 0 |
          protectedTau (twoAttemptSuccess G H.terminalCurrent.a h0 beforeHeight
            middleHeight low (returnDepth G C)) 2 x ≤ 2} := by
      rw [hA, hprod]
      change (((History.law H).toMeasure.prod ν.toMeasure)
        (Set.univ ×ˢ {x : InteriorExtension G.current H.terminalCurrent.a 0 |
          protectedTau (twoAttemptSuccess G H.terminalCurrent.a h0 beforeHeight
            middleHeight low (returnDepth G C)) 2 x ≤ 2})).toReal = _
      rw [Measure.prod_prod]
      simp only [measure_univ, one_mul]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · change (History.law H).map (History.terminalInterior (H := H)) = ν
      rw [History.law_map_terminalInterior]
      exact uniformInterior_eq_interiorUniformLaw H.terminalCurrent
    · change 1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤ μ.real A
      rw [hmeasure]
      exact hfresh
    · intro q hq
      change q ∈ A at hq
      let k := protectedTau (laterSuccess G H.terminalCurrent.a h0
        (explorationFailure H) beforeHeight middleHeight low (returnDepth G C) H.length)
        (H.length + 2) q
      have hspec : k ≤ H.length + 2 ∧
          laterSuccess G H.terminalCurrent.a h0 (explorationFailure H) beforeHeight
            middleHeight low (returnDepth G C) H.length k q := by
        exact firstWithin_spec_of_le hq
      obtain ⟨hk, hs⟩ := hspec
      have hnk : H.length < k := by
        by_contra hn
        have hkn : k ≤ H.length := by omega
        have hno := (ProcessInputs.mem_protectedNonSuccessEvent_iff.mp (hOld q.1)).1 k hkn
        rw [laterSuccess_of_le G H.terminalCurrent.a h0 (explorationFailure H)
          beforeHeight middleHeight low (returnDepth G C) H.length k hkn q] at hs
        exact hno hs
      have hkmid : k ≠ H.length + 1 := by
        intro heq
        rw [heq, laterSuccess_middle] at hs
        exact twoAttemptMiddleState_not_commonZero G middleHeight low hs
      have hk2 : k = H.length + 2 := by omega
      rw [hk2] at hs
      exact laterSecond_success_spec G H.terminalCurrent.a h0 hs

end
end SquareIce.RaySpinka.ProtectedIteration.SourceTerminalBridge
