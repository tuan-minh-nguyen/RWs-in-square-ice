import SquareIce.Probability.RaySpinkaProtectedLaterRecursion

set_option warningAsError true
set_option autoImplicit false

/-!
# A fresh current-interior kernel after a retained protected history

The initial two-attempt block cannot be iterated on its original output type.
This module retains an arbitrary finite history and adds an independent fresh
interior.  The main probability lemma computes the conditional law of the
pair given its retained coordinate, with no positivity assumption on a target
history.  It is used below for the shifted protected stopping estimate.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.LaterKernel

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.ProcessInputs
open SquareIce.RaySpinka.ProtectedIteration.InitialTwoAttempt
open SquareIce.RaySpinka.ProtectedIteration.LaterRecursion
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

noncomputable section

local instance laterKernelPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Product law with the retained history as its first coordinate.  The fresh
law may be the uniform interior of a new current domain, not of the original
initial block. -/
noncomputable def retainedIndependentLaw {H Ω : Type*}
    (ρ : PMF H) (ν : PMF Ω) : PMF (H × Ω) :=
  historySecondStepLaw ρ (fun _ => ν)

@[simp] theorem retainedIndependentLaw_apply {H Ω : Type*}
    (ρ : PMF H) (ν : PMF Ω) (h : H) (x : Ω) :
    retainedIndependentLaw ρ ν (h, x) = ρ h * ν x := by
  exact historySecondStepLaw_apply ρ (fun _ => ν) h x

@[simp] theorem retainedIndependentLaw_map_fst {H Ω : Type*}
    (ρ : PMF H) (ν : PMF Ω) :
    (retainedIndependentLaw ρ ν).map Prod.fst = ρ := by
  exact historySecondStepLaw_map_fst ρ (fun _ => ν)

@[simp] theorem retainedIndependentLaw_map_snd {H Ω : Type*}
    (ρ : PMF H) (ν : PMF Ω) :
    (retainedIndependentLaw ρ ν).map Prod.snd = ν := by
  simpa only [retainedIndependentLaw, PMF.bind_const] using
    historySecondStepLaw_map_snd ρ (fun _ => ν)

/-- The PMF product has the usual measure product on finite discrete spaces. -/
theorem retainedIndependentLaw_toMeasure
    {H Ω : Type*} [Fintype H] [Fintype Ω]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ρ : PMF H) (ν : PMF Ω) :
    (retainedIndependentLaw ρ ν).toMeasure = ρ.toMeasure.prod ν.toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨h, x⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    retainedIndependentLaw_apply]

private theorem ae_historySecondStepLaw_fst_ne_zero
    {H Ω : Type*} [Fintype H] [Fintype Ω]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ρ : PMF H) (ν : H → PMF Ω) :
    ∀ᵐ q ∂(historySecondStepLaw ρ ν).toMeasure, ρ q.1 ≠ 0 := by
  rw [ae_iff_of_countable]
  rintro ⟨h, x⟩ hq hzero
  apply hq
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    historySecondStepLaw_apply, hzero, zero_mul]

/-- The conditional law of the second step, with its distribution allowed
to depend on the retained history. -/
theorem ae_condExpKernel_historySecondStepLaw
    {H Ω : Type*} [Fintype H] [Fintype Ω] [Nonempty H] [Nonempty Ω]
    [MeasurableSpace H] [MeasurableSingletonClass H] [StandardBorelSpace H]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [StandardBorelSpace Ω]
    (ρ : PMF H) (ν : H → PMF Ω) (A : Set (H × Ω)) :
    ∀ᵐ q ∂(historySecondStepLaw ρ ν).toMeasure,
      (condExpKernel (historySecondStepLaw ρ ν).toMeasure
        (MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace H)) q).real A =
        (ν q.1).toMeasure.real (Prod.mk q.1 ⁻¹' A) := by
  classical
  let μ := (historySecondStepLaw ρ ν).toMeasure
  have hmapfst : Measure.map Prod.fst μ = ρ.toMeasure := by
    rw [show μ = (historySecondStepLaw ρ ν).toMeasure from rfl,
      PMF.toMeasure_map Prod.fst _ measurable_fst, historySecondStepLaw_map_fst]
  have hcond := condDistrib_apply_ae_eq_condExpKernel_map
    (μ := μ) (X := id) (Y := Prod.fst)
    measurable_id measurable_fst (MeasurableSet.of_discrete (s := A))
  filter_upwards [hcond, ae_historySecondStepLaw_fst_ne_zero ρ ν] with q hq hρ
  have hmapne : Measure.map Prod.fst μ {q.1} ≠ 0 := by
    rw [hmapfst, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact hρ
  have hd := condDistrib_apply_of_ne_zero
    (μ := μ) (X := Prod.fst) (Y := id) measurable_id q.1 hmapne A
  let f : H × Ω → H × (H × Ω) := fun p => (p.1, p)
  let B := f ⁻¹' ({q.1} ×ˢ A)
  have hsection (h : H) :
      Prod.mk h ⁻¹' B = if h = q.1 then Prod.mk h ⁻¹' A else ∅ := by
    ext x
    by_cases he : h = q.1 <;> simp [B, f, he]
  have hmass : μ.map f ({q.1} ×ˢ A) =
      ρ q.1 * (ν q.1).toMeasure (Prod.mk q.1 ⁻¹' A) := by
    rw [Measure.map_apply (show Measurable f from measurable_fst.prodMk measurable_id)
      MeasurableSet.of_discrete]
    change (ρ.bind fun h => (ν h).map (Prod.mk h)).toMeasure B = _
    rw [PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete]
    simp_rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _)
      (MeasurableSet.of_discrete (s := B)), hsection]
    rw [tsum_eq_single q.1]
    · simp
    · intro h hh
      simp [hh]
  have hvalue : (condDistrib id Prod.fst μ q.1) A =
      (ν q.1).toMeasure (Prod.mk q.1 ⁻¹' A) := by
    rw [hd]
    change (Measure.map Prod.fst μ {q.1})⁻¹ * μ.map f ({q.1} ×ˢ A) = _
    rw [hmass, hmapfst,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.inv_mul_cancel_left hρ (PMF.apply_lt_top ρ q.1).ne
  rw [ProbabilityTheory.Kernel.map_id] at hq
  exact congrArg ENNReal.toReal (hq.symm.trans hvalue)

/-- A common lower bound on continuation probabilities holds conditionally
on the failed retained histories of positive mass. -/
theorem condExpKernel_historySecondStepLaw_ge_on
    {H Ω : Type*} [Fintype H] [Fintype Ω] [Nonempty H] [Nonempty Ω]
    [MeasurableSpace H] [MeasurableSingletonClass H] [StandardBorelSpace H]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [StandardBorelSpace Ω]
    (ρ : PMF H) (ν : H → PMF Ω) (failed : Set H) (A : Set (H × Ω)) {b : ℝ}
    (hν : ∀ h ∈ failed, ρ h ≠ 0 → b ≤ (ν h).toMeasure.real (Prod.mk h ⁻¹' A)) :
    ∀ᵐ q ∂((historySecondStepLaw ρ ν).toMeasure.restrict (Prod.fst ⁻¹' failed)),
      b ≤ (condExpKernel (historySecondStepLaw ρ ν).toMeasure
        (MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace H)) q).real A := by
  filter_upwards [ae_restrict_of_ae (ae_condExpKernel_historySecondStepLaw ρ ν A),
    ae_restrict_of_ae (ae_historySecondStepLaw_fst_ne_zero ρ ν),
    ae_restrict_mem (μ := (historySecondStepLaw ρ ν).toMeasure)
      (MeasurableSet.of_discrete (s := Prod.fst ⁻¹' failed))] with q hq hρ hf
  rw [hq]
  exact hν q.1 hf hρ

/-- Conditional distribution of a retained-history/independent-fresh product.
On a positively charged history `h`, conditioning on that history gives the
fresh law on every section `A_h`.  Histories outside the support do not enter
the almost-everywhere assertion. -/
theorem ae_condExpKernel_retainedIndependentLaw
    {H Ω : Type*} [Fintype H] [Fintype Ω] [Nonempty H] [Nonempty Ω]
    [MeasurableSpace H] [MeasurableSingletonClass H] [StandardBorelSpace H]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [StandardBorelSpace Ω]
    (ρ : PMF H) (ν : PMF Ω) (A : Set (H × Ω)) :
    ∀ᵐ q ∂(retainedIndependentLaw ρ ν).toMeasure,
      (condExpKernel (retainedIndependentLaw ρ ν).toMeasure
        (MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace H)) q).real A =
        ν.toMeasure.real (Prod.mk q.1 ⁻¹' A) := by
  exact ae_condExpKernel_historySecondStepLaw ρ (fun _ => ν) A

/-- A two-attempt predicate whose first two states are unsuccessful stops by
stage two exactly when its second-attempt state is successful. -/
theorem protectedTau_two_le_iff_of_not_zero_one {Ω : Type*}
    (p : ℕ → Ω → Prop) (ω : Ω) (h0 : ¬ p 0 ω) (h1 : ¬ p 1 ω) :
    protectedTau p 2 ω ≤ 2 ↔ p 2 ω := by
  classical
  constructor
  · intro ht
    obtain ⟨hk, hp⟩ := firstWithin_spec_of_le ht
    change p (protectedTau p 2 ω) ω at hp
    have hc : protectedTau p 2 ω = 0 ∨ protectedTau p 2 ω = 1 ∨
        protectedTau p 2 ω = 2 := by omega
    rcases hc with h | h | h
    · rw [h] at hp
      exact (h0 hp).elim
    · rw [h] at hp
      exact (h1 hp).elim
    · rwa [h] at hp
  · intro hp
    exact (firstWithin_le_of_witness (m := 2) (j := 2) (by omega) hp).trans (by omega)

variable {v : ℤ × ℤ} {K a s : ℕ}
variable (G : DomainData v K a s)
variable (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)

/-- The next current-domain process after `n` retained stages.  Through `n`
it is literally the old domain process.  At `n+1` it uses the new bounded-loss
intermediate domain and at `n+2` the fresh native exact-zero-return domain. -/
def laterPrime {H : Type*} (oldPrime : ℕ → H → Option (Finset (ℤ × ℤ)))
    (beforeDepth n : ℕ) : ℕ → H × InteriorExtension G.current a0 0 →
      Option (Finset (ℤ × ℤ)) :=
  fun i q =>
    if i ≤ n then oldPrime i q.1
    else if i = n + 1 then twoAttemptPrime G a0 h0 beforeDepth 1 q.2
    else if i = n + 2 then twoAttemptPrime G a0 h0 beforeDepth 2 q.2
    else none

/-- The corresponding success process retains the old success/failure through
`n`, then uses the new two-attempt middle and native common-zero states. -/
def laterSuccess {H : Type*} (oldSuccess : ℕ → H → Prop)
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ) (beforeDepth n : ℕ) :
    ℕ → H × InteriorExtension G.current a0 0 → Prop :=
  fun i q =>
    if i ≤ n then oldSuccess i q.1
    else if i = n + 1 then
      twoAttemptSuccess G a0 h0 beforeHeight middleHeight low beforeDepth 1 q.2
    else if i = n + 2 then
      twoAttemptSuccess G a0 h0 beforeHeight middleHeight low beforeDepth 2 q.2
    else False

@[simp] theorem laterPrime_of_le {H : Type*}
    (oldPrime : ℕ → H → Option (Finset (ℤ × ℤ))) (beforeDepth n i : ℕ)
    (hi : i ≤ n) (q : H × InteriorExtension G.current a0 0) :
    laterPrime G a0 h0 oldPrime beforeDepth n i q = oldPrime i q.1 := by
  simp [laterPrime, hi]

@[simp] theorem laterSuccess_of_le {H : Type*} (oldSuccess : ℕ → H → Prop)
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ) (beforeDepth n i : ℕ)
    (hi : i ≤ n) (q : H × InteriorExtension G.current a0 0) :
    laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low beforeDepth n i q =
      oldSuccess i q.1 := by
  simp [laterSuccess, hi]

@[simp] theorem laterPrime_middle {H : Type*}
    (oldPrime : ℕ → H → Option (Finset (ℤ × ℤ))) (beforeDepth n : ℕ)
    (q : H × InteriorExtension G.current a0 0) :
    laterPrime G a0 h0 oldPrime beforeDepth n (n + 1) q =
      some G.newPrime.enclosed := by
  simp [laterPrime, twoAttemptPrime]

@[simp] theorem laterSuccess_middle {H : Type*} (oldSuccess : ℕ → H → Prop)
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ) (beforeDepth n : ℕ)
    (q : H × InteriorExtension G.current a0 0) :
    laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low beforeDepth n
      (n + 1) q =
      twoAttemptSuccess G a0 h0 beforeHeight middleHeight low beforeDepth 1 q.2 := by
  simp [laterSuccess]

@[simp] theorem laterPrime_second {H : Type*}
    (oldPrime : ℕ → H → Option (Finset (ℤ × ℤ))) (beforeDepth n : ℕ)
    (q : H × InteriorExtension G.current a0 0) :
    laterPrime G a0 h0 oldPrime beforeDepth n (n + 2) q =
      nativeReturnPrime G.current a0 h0 beforeDepth
        (protectedTau (NativeExactZeroReturnAt (testBox G) G.current a0 h0 beforeDepth)
          beforeDepth q.2) q.2 := by
  simp [laterPrime, twoAttemptPrime]

@[simp] theorem laterSuccess_second {H : Type*} (oldSuccess : ℕ → H → Prop)
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ) (beforeDepth n : ℕ)
    (q : H × InteriorExtension G.current a0 0) :
    laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low beforeDepth n
      (n + 2) q =
      twoAttemptSuccess G a0 h0 beforeHeight middleHeight low beforeDepth 2 q.2 := by
  simp [laterSuccess]

/-- The prefix event of the spliced process through its retained boundary is
precisely the old failed prefix with an arbitrary fresh interior. -/
theorem laterNonSuccessEvent {H : Type*}
    (oldPrime : ℕ → H → Option (Finset (ℤ × ℤ))) (oldSuccess : ℕ → H → Prop)
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ) (beforeDepth C₀ r n : ℕ) :
    protectedNonSuccessEvent v (laterPrime G a0 h0 oldPrime beforeDepth n)
      (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low beforeDepth n)
      C₀ r n =
      (protectedNonSuccessEvent v oldPrime oldSuccess C₀ r n) ×ˢ
        (Set.univ : Set (InteriorExtension G.current a0 0)) := by
  ext ⟨h, x⟩
  simp only [Set.mem_prod, Set.mem_univ, and_true]
  rw [ProcessInputs.mem_protectedNonSuccessEvent_iff,
    ProcessInputs.mem_protectedNonSuccessEvent_iff]
  constructor
  · rintro ⟨hns, hgate⟩
    refine ⟨?_, ?_⟩
    · intro j hj
      have hs := hns j hj
      rw [laterSuccess_of_le G a0 h0 oldSuccess beforeHeight middleHeight low
        beforeDepth n j hj] at hs
      exact hs
    · intro j hj
      have hg := hgate j hj
      rw [laterPrime_of_le G a0 h0 oldPrime beforeDepth n j hj] at hg
      exact hg
  · rintro ⟨hns, hgate⟩
    refine ⟨?_, ?_⟩
    · intro j hj
      have hs := hns j hj
      rw [laterSuccess_of_le G a0 h0 oldSuccess beforeHeight middleHeight low
        beforeDepth n j hj]
      exact hs
    · intro j hj
      have hg := hgate j hj
      rw [laterPrime_of_le G a0 h0 oldPrime beforeDepth n j hj]
      exact hg

/-- Membership direction used when applying the shifted-stop factorization. -/
theorem mem_laterNonSuccessEvent_of_old {H : Type*}
    {oldPrime : ℕ → H → Option (Finset (ℤ × ℤ))} {oldSuccess : ℕ → H → Prop}
    {beforeHeight middleHeight low : ℤ × ℤ → ℤ} {beforeDepth C₀ r n : ℕ}
    {h : H} {x : InteriorExtension G.current a0 0}
    (hh : h ∈ protectedNonSuccessEvent v oldPrime oldSuccess C₀ r n) :
    (h, x) ∈ protectedNonSuccessEvent v (laterPrime G a0 h0 oldPrime beforeDepth n)
      (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low beforeDepth n)
      C₀ r n := by
  rw [laterNonSuccessEvent]
  exact ⟨hh, Set.mem_univ x⟩

/-- On an old failed prefix, the absolute stop at `n+2` is exactly the fresh
two-attempt stop.  This is the point where the literal `B(n+m)` factorization
and the shifted success process are used. -/
theorem laterStop_section_of_old {H : Type*}
    {oldPrime : ℕ → H → Option (Finset (ℤ × ℤ))} {oldSuccess : ℕ → H → Prop}
    {beforeHeight middleHeight low : ℤ × ℤ → ℤ} {beforeDepth C₀ r n : ℕ}
    {h : H} (hh : h ∈ protectedNonSuccessEvent v oldPrime oldSuccess C₀ r n) :
    Prod.mk h ⁻¹' {q : H × InteriorExtension G.current a0 0 |
      protectedTau (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low
        beforeDepth n) (n + 2) q ≤ n + 2} =
      {x : InteriorExtension G.current a0 0 |
        protectedTau (twoAttemptSuccess G a0 h0 beforeHeight middleHeight low beforeDepth)
          2 x ≤ 2} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hshift := protectedTau_add_le_iff_shifted_of_nonSuccess
    (v := v) (prime := laterPrime G a0 h0 oldPrime beforeDepth n)
    (success := laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low beforeDepth n)
    (C₀ := C₀) (r := r) (n := n) (m := 2) (ω := (h, x))
    (mem_laterNonSuccessEvent_of_old G a0 h0 hh)
  rw [hshift]
  have hfail := (ProcessInputs.mem_protectedNonSuccessEvent_iff.mp hh).1 n (le_refl n)
  have hs0 : ¬ shiftedSuccess
      (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low beforeDepth n)
      n 0 (h, x) := by
    simp only [shiftedSuccess_apply, Nat.add_zero,
      laterSuccess_of_le (G := G) (a0 := a0) (h0 := h0)
      (oldSuccess := oldSuccess) (beforeHeight := beforeHeight)
      (middleHeight := middleHeight) (low := low) (beforeDepth := beforeDepth)
      (n := n) (i := n) (hi := le_refl n)]
    exact hfail
  have hs1 : ¬ shiftedSuccess
      (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low beforeDepth n)
      n 1 (h, x) := by
    simp only [shiftedSuccess_apply, laterSuccess_middle]
    exact twoAttemptMiddleState_not_commonZero G middleHeight low
  rw [protectedTau_two_le_iff_of_not_zero_one _ _ hs0 hs1]
  have hf0 : ¬ twoAttemptSuccess G a0 h0 beforeHeight middleHeight low beforeDepth 0 x :=
    twoAttemptBeforeState_not_commonZero G beforeHeight low
  have hf1 : ¬ twoAttemptSuccess G a0 h0 beforeHeight middleHeight low beforeDepth 1 x :=
    twoAttemptMiddleState_not_commonZero G middleHeight low
  rw [protectedTau_two_le_iff_of_not_zero_one _ _ hf0 hf1]
  simp only [shiftedSuccess_apply, laterSuccess_second]

/-- The retained prefix is observed through stage `n`; all fresh information
is revealed afterwards. -/
def retainedFiltration {H Ω : Type*} [MeasurableSpace H] [MeasurableSpace Ω] (n : ℕ) :
    Filtration ℕ (⊤ : MeasurableSpace (H × Ω)) where
  seq i := if i ≤ n then MeasurableSpace.comap Prod.fst inferInstance else ⊤
  mono' i j hij := by
    by_cases hj : j ≤ n
    · have hi : i ≤ n := hij.trans hj
      simp [hi, hj]
    · simp [hj]
  le' i := by simp

@[simp] theorem retainedFiltration_at {H Ω : Type*} [MeasurableSpace H]
    [MeasurableSpace Ω] (n : ℕ) :
    retainedFiltration (H := H) (Ω := Ω) n n =
      MeasurableSpace.comap Prod.fst inferInstance := by
  simp [retainedFiltration]


/-- The new second-attempt success exposes its actual native domain and its
literal common-zero splice; success is not a survival flag. -/
theorem laterSecond_success_spec {H : Type*}
    {oldPrime : ℕ → H → Option (Finset (ℤ × ℤ))} {oldSuccess : ℕ → H → Prop}
    {beforeHeight middleHeight low : ℤ × ℤ → ℤ} {beforeDepth n : ℕ}
    {q : H × InteriorExtension G.current a0 0}
    (hq : laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low beforeDepth n
      (n + 2) q) :
    ∃ δ : EssentialLoopDatum (extendedHeight G.current q.2) v,
      laterPrime G a0 h0 oldPrime beforeDepth n (n + 2) q =
        some δ.certificate.enclosed ∧
      CommonZeroHeightLoop (essentialZeroAdaptiveState δ)
        (extendedHeight G.current q.2) low := by
  rw [laterSuccess_second] at hq
  obtain ⟨δ, hprime, hcommon⟩ := hq
  refine ⟨δ, ?_, hcommon⟩
  simpa only [laterPrime_second, twoAttemptPrime] using hprime

/-- Geometric identification needed to use the probabilistic block as a genuine
continuation of the retained source history.  On the old failed prefix, its
last optional domain is the `oldPrime` of the new bounded-loss triple. -/
def laterDomainBridge {H : Type*}
    (oldPrime : ℕ → H → Option (Finset (ℤ × ℤ))) (oldSuccess : ℕ → H → Prop)
    (C₀ r n : ℕ) : Prop :=
  ∀ h, h ∈ protectedNonSuccessEvent v oldPrime oldSuccess C₀ r n →
    oldPrime n h = some G.oldPrime.enclosed

/-- With the named domain bridge, the spliced old and middle domains are
literal source domains, with the exact nested chain from `DomainData`. -/
theorem later_nestedDomains_of_bridge {H : Type*}
    {oldPrime : ℕ → H → Option (Finset (ℤ × ℤ))} {oldSuccess : ℕ → H → Prop}
    {beforeDepth C₀ r n : ℕ}
    (hbridge : laterDomainBridge G oldPrime oldSuccess C₀ r n)
    {q : H × InteriorExtension G.current a0 0}
    (hq : q.1 ∈ protectedNonSuccessEvent v oldPrime oldSuccess C₀ r n) :
    laterPrime G a0 h0 oldPrime beforeDepth n n q = some G.oldPrime.enclosed ∧
    laterPrime G a0 h0 oldPrime beforeDepth n (n + 1) q = some G.newPrime.enclosed ∧
    G.newPrime.enclosed ⊆ G.current.enclosed ∧
    G.current.enclosed ⊆ G.oldPrime.enclosed := by
  refine ⟨?_, laterPrime_middle G a0 h0 oldPrime beforeDepth n q,
    G.loss.2.1, G.loss.2.2.1⟩
  rw [laterPrime_of_le G a0 h0 oldPrime beforeDepth n n (le_refl n)]
  exact hbridge q.1 hq

/-- The exact `B(n+m)` decomposition, specialized to the new spliced process. -/
theorem laterNonSuccessEvent_shift {H : Type*}
    (oldPrime : ℕ → H → Option (Finset (ℤ × ℤ))) (oldSuccess : ℕ → H → Prop)
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ) (beforeDepth C₀ r n m : ℕ) :
    protectedNonSuccessEvent v (laterPrime G a0 h0 oldPrime beforeDepth n)
      (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low beforeDepth n)
      C₀ r (n + m) =
    protectedNonSuccessEvent v (laterPrime G a0 h0 oldPrime beforeDepth n)
      (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low beforeDepth n)
      C₀ r n ∩
    protectedNonSuccessEvent v
      (shiftedPrime (laterPrime G a0 h0 oldPrime beforeDepth n) n)
      (shiftedSuccess
        (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low beforeDepth n) n)
      C₀ r m := by
  exact protectedNonSuccessEvent_shift v _ _ C₀ r n m

local instance laterKernelFiniteMeasurableSpace (α : Type*) [Fintype α] :
    MeasurableSpace α := ⊤

local instance laterKernelFiniteMeasurableSingletonClass (α : Type*) [Fintype α] :
    MeasurableSingletonClass α := ⟨fun _ => MeasurableSet.of_discrete⟩

/-- **Later positive stopping estimate.**  A genuine retained law `ρ` is kept
as the first coordinate and a fresh uniform current interior is sampled on a
new `DomainData`.  The second-attempt bound uses the same named exact-source
inputs as the accepted initial theorem, now evaluated on this new current.
There is no premise that the old failed prefix has positive mass, no fresh
stop/`twoAttempt` premise, and no reuse of the initial stage-two output type. -/
theorem exists_later_hstop_of_exactSource
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    {Hist : Type*} [Fintype Hist] [Nonempty Hist]
    (ρ : PMF Hist)
    (oldPrime : ℕ → Hist → Option (Finset (ℤ × ℤ))) (oldSuccess : ℕ → Hist → Prop)
    (ha : a0.1 ∈ G.current.circuit)
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : InteriorExactProposition41Input G.current a0 h0 stop)
    (SourceBound : DomainDataOutsideCountLeAnnulusIntersection G a0 h0 stop)
    {aInner kInner : ℕ} (hk : 200 ≤ K) (haInner : 1 ≤ aInner)
    (hkInner : 200 ≤ kInner)
    (hscale : 2 ^ (s - a) = 2 ^ aInner * kInner)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * aInner)
    (hgeom : ∀ C j, j ≤ loopCountBound G C →
      Nonempty (SurvivingExtension G.current a0 0 h0
        (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry G.current a0 ha 0 h0 (2 * zeroHeightReturnIndex j))
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ)
    (hdom : ∀ h : InteriorExtension G.current a0 0,
      ∀ z ∈ G.current.enclosed, |low z| ≤ |extendedHeight G.current h z|)
    (C₀ r n : ℕ) :
    ∃ C : ℕ, 0 < 1 / (4 * Real.sqrt (loopCountBound G C + 2)) ∧
      1 / (4 * Real.sqrt (loopCountBound G C + 2)) < 1 ∧
      let ν := interiorUniformLaw G.current a0 0
      let μ := (retainedIndependentLaw ρ ν).toMeasure
      let A := {q : Hist × InteriorExtension G.current a0 0 |
        protectedTau (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low
          (returnDepth G C) n) (n + 2) q ≤ n + 2}
      let B := protectedNonSuccessEvent v (laterPrime G a0 h0 oldPrime (returnDepth G C) n)
        (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low (returnDepth G C) n)
        C₀ r n
      ∀ᵐ q ∂(μ.restrict B),
        1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
          (condExpKernel μ (retainedFiltration n n) q).real A := by
  obtain ⟨C, hpos, hb1, hbound⟩ := exists_twoAttempt_probability_lower_of_exactSource
    G a0 ha h0 stop P SourceBound hk haInner hkInner hscale hlarge hgeom
    beforeHeight middleHeight low hdom
  refine ⟨C, hpos, hb1, ?_⟩
  dsimp only
  let ν := interiorUniformLaw G.current a0 0
  let μ := (retainedIndependentLaw ρ ν).toMeasure
  let A := {q : Hist × InteriorExtension G.current a0 0 |
    protectedTau (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low
      (returnDepth G C) n) (n + 2) q ≤ n + 2}
  let B := protectedNonSuccessEvent v (laterPrime G a0 h0 oldPrime (returnDepth G C) n)
    (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low (returnDepth G C) n)
    C₀ r n
  have hfresh : 1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
      ν.toMeasure.real {x : InteriorExtension G.current a0 0 |
        protectedTau (twoAttemptSuccess G a0 h0 beforeHeight middleHeight low
          (returnDepth G C)) 2 x ≤ 2} := by
    rw [← SecondLargeDomain.probability_eq_toMeasure_real _ MeasurableSet.of_discrete]
    exact hbound
  let failed := protectedNonSuccessEvent v oldPrime oldSuccess C₀ r n
  have hB : B = Prod.fst ⁻¹' failed := by
    change protectedNonSuccessEvent v (laterPrime G a0 h0 oldPrime (returnDepth G C) n)
      (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low (returnDepth G C) n)
      C₀ r n = _
    rw [laterNonSuccessEvent]
    ext q
    simp [failed]
  change ∀ᵐ q ∂(μ.restrict B),
    1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
      (condExpKernel μ (retainedFiltration n n) q).real A
  rw [hB, retainedFiltration_at]
  refine condExpKernel_historySecondStepLaw_ge_on ρ (fun _ => ν) failed A ?_
  intro h hh _
  have hsection := laterStop_section_of_old G a0 h0
    (oldPrime := oldPrime) (oldSuccess := oldSuccess)
    (beforeHeight := beforeHeight) (middleHeight := middleHeight) (low := low)
    (beforeDepth := returnDepth G C) (C₀ := C₀) (r := r) (n := n) hh
  change Prod.mk h ⁻¹' A = _ at hsection
  rw [hsection]
  exact hfresh

/-- Literal protected-process `twoAttempt` quantifier shape at `n = 2*j`.
In particular this supplies a positive conditional stopping estimate for every
`j ≥ 1` after a retained failed prefix satisfying the named domain bridge, and
also returns the exact old/middle/current nesting certificate. -/
theorem exists_later_twoAttempt_shape_of_exactSource
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    {Hist : Type*} [Fintype Hist] [Nonempty Hist]
    (ρ : PMF Hist)
    (oldPrime : ℕ → Hist → Option (Finset (ℤ × ℤ))) (oldSuccess : ℕ → Hist → Prop)
    (ha : a0.1 ∈ G.current.circuit)
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : InteriorExactProposition41Input G.current a0 h0 stop)
    (SourceBound : DomainDataOutsideCountLeAnnulusIntersection G a0 h0 stop)
    {aInner kInner : ℕ} (hk : 200 ≤ K) (haInner : 1 ≤ aInner)
    (hkInner : 200 ≤ kInner)
    (hscale : 2 ^ (s - a) = 2 ^ aInner * kInner)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * aInner)
    (hgeom : ∀ C j, j ≤ loopCountBound G C →
      Nonempty (SurvivingExtension G.current a0 0 h0
        (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry G.current a0 ha 0 h0 (2 * zeroHeightReturnIndex j))
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ)
    (hdom : ∀ h : InteriorExtension G.current a0 0,
      ∀ z ∈ G.current.enclosed, |low z| ≤ |extendedHeight G.current h z|)
    (C₀ r j : ℕ)
    (hbridge : laterDomainBridge G oldPrime oldSuccess C₀ r (2 * j)) :
    ∃ C : ℕ, 0 < 1 / (4 * Real.sqrt (loopCountBound G C + 2)) ∧
      1 / (4 * Real.sqrt (loopCountBound G C + 2)) < 1 ∧
      (∀ q : Hist × InteriorExtension G.current a0 0,
        q.1 ∈ protectedNonSuccessEvent v oldPrime oldSuccess C₀ r (2 * j) →
        laterPrime G a0 h0 oldPrime (returnDepth G C) (2 * j) (2 * j) q =
          some G.oldPrime.enclosed ∧
        laterPrime G a0 h0 oldPrime (returnDepth G C) (2 * j) (2 * j + 1) q =
          some G.newPrime.enclosed ∧
        G.newPrime.enclosed ⊆ G.current.enclosed ∧
        G.current.enclosed ⊆ G.oldPrime.enclosed) ∧
      let ν := interiorUniformLaw G.current a0 0
      let μ := (retainedIndependentLaw ρ ν).toMeasure
      let A := {q : Hist × InteriorExtension G.current a0 0 |
        protectedTau (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low
          (returnDepth G C) (2 * j)) (2 * (j + 1)) q ≤ 2 * (j + 1)}
      let B := protectedNonSuccessEvent v (laterPrime G a0 h0 oldPrime (returnDepth G C) (2 * j))
        (laterSuccess G a0 h0 oldSuccess beforeHeight middleHeight low (returnDepth G C) (2 * j))
        C₀ r (2 * j)
      ∀ᵐ q ∂(μ.restrict B),
        1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
          (condExpKernel μ (retainedFiltration (2 * j) (2 * j)) q).real A := by
  obtain ⟨C, hpos, hb1, hstop⟩ := exists_later_hstop_of_exactSource
    G a0 h0 ρ oldPrime oldSuccess ha stop P SourceBound hk haInner hkInner hscale hlarge
    hgeom beforeHeight middleHeight low hdom C₀ r (2 * j)
  refine ⟨C, hpos, hb1, ?_, ?_⟩
  · intro q hq
    exact later_nestedDomains_of_bridge G a0 h0 hbridge hq
  · simpa only [Nat.mul_add, Nat.mul_one] using hstop

end
end SquareIce.RaySpinka.ProtectedIteration.LaterKernel
