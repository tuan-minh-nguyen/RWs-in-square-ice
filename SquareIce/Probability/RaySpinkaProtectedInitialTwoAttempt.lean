import SquareIce.Probability.RaySpinkaProtectedNativeReturn
import SquareIce.Probability.RaySpinkaExactProposition41GlobalMass

set_option warningAsError true

/-!
# An initial protected two-attempt estimate on an actual source history

The old and intermediate states of `DomainData` are retained as explicit
unsuccessful states. The second attempt samples the complete unconditioned
current-interior law. Its success is a common-zero loop on the native domain
at the first exact-zero return. Thus exploration depth inside the second
attempt is not confused with the protected iteration index.

The probability input is the literal Proposition 4.1 stopped-law record and
its one-scale comparison. The accepted global one-half count mass and fair
return estimates then give a positive initial-history two-attempt bound. No
later-iteration, final scale-gate, or full protected-process claim is made.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.InitialTwoAttempt

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.NativeReturn
open SquareIce.RaySpinka.ExactProposition41GlobalMass
open SquareIce.RaySpinka.Cor43SourceGeometry
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.HistoryTwoStepSuccess
open SquareIce.RaySpinka.Cor43GenuineProbability
open SquareIce.RaySpinka.UnconditionedStoppedReturn
open SquareIce.RaySpinka.Proposition41StoppedApplicability

noncomputable section

local instance initialTwoAttemptPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance initialTwoAttemptMeasurableSpace (α : Type*) [Fintype α] :
    MeasurableSpace α := ⊤

local instance initialTwoAttemptMeasurableSingletonClass (α : Type*) [Fintype α] :
    MeasurableSingletonClass α := ⟨fun _ => MeasurableSet.of_discrete⟩

variable {v : ℤ × ℤ} {K a s : ℕ}

/-- The retained old domain, before either new attempt, has not succeeded. -/
def twoAttemptBeforeState (G : DomainData v K a s) : AdaptiveLoopState v where
  unprimed := G.oldPrime.enclosed
  prime := some G.oldPrime.enclosed
  prime_subset := by
    intro D hD
    cases Option.some.inj hD
    exact Finset.Subset.refl _
  succeeded := false

/-- The actual bounded-loss intermediate state is also not a success state. -/
def twoAttemptMiddleState (G : DomainData v K a s) : AdaptiveLoopState v where
  unprimed := G.current.enclosed
  prime := some G.newPrime.enclosed
  prime_subset := by
    intro D hD
    cases Option.some.inj hD
    exact G.loss.2.1
  succeeded := false

/-- The optional protected domains for the initial two-attempt block. At the
second attempt the domain is read at the first native exact-zero return; a
missing return therefore gives `none`, never a default successful domain. -/
def twoAttemptPrime (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (n : ℕ) : ℕ → InteriorExtension G.current a0 0 → Option (Finset (ℤ × ℤ))
  | 0, _ => some G.oldPrime.enclosed
  | 1, _ => some G.newPrime.enclosed
  | 2, h => nativeReturnPrime G.current a0 h0 n
      (protectedTau (NativeExactZeroReturnAt (testBox G) G.current a0 h0 n) n h) h
  | _ + 3, _ => none

/-- Success at stage zero or one is the literal common-zero predicate on the
retained unsuccessful state, and hence cannot occur. At stage two it is a
common-zero loop on the same native return domain used by `twoAttemptPrime`. -/
def twoAttemptSuccess (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ) (n : ℕ) :
    ℕ → InteriorExtension G.current a0 0 → Prop
  | 0, _ => CommonZeroHeightLoop (twoAttemptBeforeState G) beforeHeight low
  | 1, _ => CommonZeroHeightLoop (twoAttemptMiddleState G) middleHeight low
  | 2, h => ∃ δ : EssentialLoopDatum (extendedHeight G.current h) v,
      twoAttemptPrime G a0 h0 n 2 h = some δ.certificate.enclosed ∧
      CommonZeroHeightLoop (essentialZeroAdaptiveState δ) (extendedHeight G.current h) low
  | _ + 3, _ => False

/-- The retained states have exactly the source's bounded-loss geometry. -/
theorem twoAttempt_controlledLoopsGeometry (G : DomainData v K a s) :
    ControlledLoopsGeometry a s (twoAttemptBeforeState G) (twoAttemptMiddleState G) := by
  exact ⟨G.oldPrime.enclosed, G.newPrime.enclosed, G.current.enclosed,
    rfl, G.oldExponent, rfl, rfl, G.loss⟩

@[simp] theorem twoAttemptBeforeState_not_commonZero (G : DomainData v K a s)
    (beforeHeight low : ℤ × ℤ → ℤ) :
    ¬ CommonZeroHeightLoop (twoAttemptBeforeState G) beforeHeight low := by
  intro hs
  have hflag := commonZeroHeightLoop_succeeded hs
  simp [twoAttemptBeforeState] at hflag

@[simp] theorem twoAttemptMiddleState_not_commonZero (G : DomainData v K a s)
    (middleHeight low : ℤ × ℤ → ℤ) :
    ¬ CommonZeroHeightLoop (twoAttemptMiddleState G) middleHeight low := by
  intro hs
  have hflag := commonZeroHeightLoop_succeeded hs
  simp [twoAttemptMiddleState] at hflag

/-- The source prescale enclosure is precisely the initial protected gate. -/
theorem twoAttempt_initialGate (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (n r : ℕ) (h : InteriorExtension G.current a0 0)
    (hgate : observationConstant G * r ≤ 2 ^ s) :
    DyadicScaleGate v (observationConstant G) r (twoAttemptPrime G a0 h0 n 0 h) := by
  exact ⟨s, hgate, oldPrime_contains_prescaleBox G⟩

/-- The first failed-history event is the whole fresh second-attempt fibre:
there is no initial success and the actual old domain passes the initial gate. -/
theorem twoAttempt_nonSuccess_zero_eq_univ (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ) (n r : ℕ)
    (hgate : observationConstant G * r ≤ 2 ^ s) :
    protectedNonSuccessEvent v (twoAttemptPrime G a0 h0 n)
      (twoAttemptSuccess G a0 h0 beforeHeight middleHeight low n)
      (observationConstant G) r 0 = Set.univ := by
  ext h
  simp only [Set.mem_univ, iff_true]
  rw [ProcessInputs.mem_protectedNonSuccessEvent_iff]
  constructor
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    simp [twoAttemptSuccess]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    exact twoAttempt_initialGate G a0 h0 n r h hgate

/-- An exact-zero source return gives second-attempt common-zero success on
its actual native return domain. -/
theorem twoAttempt_success_of_exactZero (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ) (n : ℕ)
    {h : InteriorExtension G.current a0 0}
    (hh : HasExactZeroFirstInsideOnInterior (testBox G) G.current a0 h0 n h)
    (hdom : ∀ z ∈ G.current.enclosed, |low z| ≤ |extendedHeight G.current h z|) :
    twoAttemptSuccess G a0 h0 beforeHeight middleHeight low n 2 h := by
  have htau : protectedTau (NativeExactZeroReturnAt (testBox G) G.current a0 h0 n) n h ≤ n :=
    protectedTau_le_of_hasExactZeroFirstInsideOnInterior hh
  have hreturn : NativeExactZeroReturnAt (testBox G) G.current a0 h0 n
      (protectedTau (NativeExactZeroReturnAt (testBox G) G.current a0 h0 n) n h) h :=
    (firstWithin_spec_of_le htau).2
  obtain ⟨δ, hprime, hcommon⟩ :=
    exists_commonZeroHeightLoop_of_nativeExactZeroReturnAt hreturn hdom
  simpa [twoAttemptSuccess, twoAttemptPrime] using ⟨δ, hprime, hcommon⟩

/-- Consequently the protected iteration stop occurs by the second attempt. -/
theorem twoAttempt_protectedTau_le_two_of_exactZero (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ) (n : ℕ)
    {h : InteriorExtension G.current a0 0}
    (hh : HasExactZeroFirstInsideOnInterior (testBox G) G.current a0 h0 n h)
    (hdom : ∀ z ∈ G.current.enclosed, |low z| ≤ |extendedHeight G.current h z|) :
    protectedTau (twoAttemptSuccess G a0 h0 beforeHeight middleHeight low n) 2 h ≤ 2 := by
  exact firstWithin_le_of_witness (m := 2) (j := 2) (by omega)
    (twoAttempt_success_of_exactZero G a0 h0 beforeHeight middleHeight low n hh hdom)

/-- Bottom-history conditional probability is the unconditional probability of
the same measurable event. -/
theorem ae_condExpKernel_bot_real {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (μ : @Measure Ω mΩ) [IsProbabilityMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, (condExpKernel (mΩ := mΩ) μ ⊥ ω).real A = μ.real A := by
  filter_upwards [condExpKernel_ae_eq_condExp (μ := μ) (m := ⊥) bot_le hA] with ω hω
  rw [hω]
  change (μ⟦A | ⊥⟧) ω = μ.real A
  rw [condExp_bot]
  simp [integral_indicator hA, Measure.real]

/-- The return-rate expression is uniformly below one. -/
theorem initialTwoAttemptRate_lt_one (b : ℕ) :
    1 / (4 * Real.sqrt (b + 2)) < 1 := by
  have htwo : 1 < Real.sqrt 2 := by
    have h := Real.sqrt_lt_sqrt (show 0 ≤ (1 : ℝ) by norm_num)
      (show (1 : ℝ) < 2 by norm_num)
    simpa using h
  have hmono : Real.sqrt 2 ≤ Real.sqrt (b + 2) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast (Nat.le_add_left 2 b)
  apply (div_lt_one (by positivity)).mpr
  nlinarith

/-- A single outside-count coefficient gives the two-attempt lower bound
on every current domain with the stated tail constants and geometry. The
rate depends on that coefficient and the fixed annulus width `a`. -/
theorem twoAttempt_probability_lower_of_exactSource_at_cap
    (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : InteriorExactProposition41Input G.current a0 h0 stop)
    (H : DomainDataOutsideCountLeAnnulusIntersection G a0 h0 stop)
    {aInner kInner B : ℕ} (hk : 200 ≤ K) (haInner : 1 ≤ aInner)
    (hkInner : 200 ≤ kInner)
    (hscale : 2 ^ (s - a) = 2 ^ aInner * kInner)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * aInner)
    (hB : 2 ≤ B) (hBC : P.outsideC ≤ B)
    (hlog : Real.log 4 ≤ P.outsidec * B * Real.log 2)
    (hgeom : ∀ j, j ≤ loopCountBound G B →
      Nonempty (SurvivingExtension G.current a0 0 h0
        (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry G.current a0 ha 0 h0 (2 * zeroHeightReturnIndex j))
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ)
    (hdom : ∀ h : InteriorExtension G.current a0 0,
      ∀ z ∈ G.current.enclosed, |low z| ≤ |extendedHeight G.current h z|) :
    1 / (4 * Real.sqrt (loopCountBound G B + 2)) ≤
        Coupling.probability (interiorUniformLaw G.current a0 0)
          {h | protectedTau (twoAttemptSuccess G a0 h0 beforeHeight middleHeight low
            (returnDepth G B)) 2 h ≤ 2} := by
  have hbound := sourceDomain_returnDepth_exactZero_of_exactSource_at_cap
    G a0 ha h0 stop P H hk haInner hkInner hscale hlarge hB hBC hlog hgeom
  refine hbound.trans (Coupling.probability_mono ?_)
  intro h hh
  exact twoAttempt_protectedTau_le_two_of_exactZero
    G a0 h0 beforeHeight middleHeight low (returnDepth G B) hh (hdom h)

/-- The same lower bound for every test scale above the threshold set by the
inner annulus. The outside-count coefficient and inner annulus width can be
chosen before the current domain is revealed. -/
theorem twoAttempt_probability_lower_of_exactSource_of_largeTest
    (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : InteriorExactProposition41Input G.current a0 h0 stop)
    (H : DomainDataOutsideCountLeAnnulusIntersection G a0 h0 stop)
    {d B : ℕ} (hd : 1 ≤ d) (hK : 2 ^ (d + 8) ≤ K)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * d)
    (hB : 2 ≤ B) (hBC : P.outsideC ≤ B)
    (hlog : Real.log 4 ≤ P.outsidec * B * Real.log 2)
    (hgeom : ∀ j, j ≤ loopCountBound G B →
      Nonempty (SurvivingExtension G.current a0 0 h0
        (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry G.current a0 ha 0 h0 (2 * zeroHeightReturnIndex j))
    (beforeHeight middleHeight low : ℤ × ℤ → ℤ)
    (hdom : ∀ h : InteriorExtension G.current a0 0,
      ∀ z ∈ G.current.enclosed, |low z| ≤ |extendedHeight G.current h z|) :
    1 / (4 * Real.sqrt (((B * (a + 1) : ℕ) : ℝ) + 2)) ≤
      Coupling.probability (interiorUniformLaw G.current a0 0)
        {h | protectedTau (twoAttemptSuccess G a0 h0 beforeHeight middleHeight low
          (returnDepth G B)) 2 h ≤ 2} := by
  have hpow : (2 : ℕ) ^ 8 ≤ 2 ^ (d + 8) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hk : 200 ≤ K := (by decide : 200 ≤ 2 ^ 8).trans (hpow.trans hK)
  obtain ⟨_, hkInner, hscale⟩ := exists_sourceInnerScale (hK.trans G.largeTest)
  simpa only [loopCountBound] using twoAttempt_probability_lower_of_exactSource_at_cap
    G a0 ha h0 stop P H hk hd hkInner hscale hlarge hB hBC hlog hgeom
    beforeHeight middleHeight low hdom

/-- Literal exact-Proposition-4.1 input gives a positive second-attempt stop
bound on one actual retained source history. -/
theorem exists_twoAttempt_probability_lower_of_exactSource
    (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : InteriorExactProposition41Input G.current a0 h0 stop)
    (H : DomainDataOutsideCountLeAnnulusIntersection G a0 h0 stop)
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
      ∀ z ∈ G.current.enclosed, |low z| ≤ |extendedHeight G.current h z|) :
    ∃ C : ℕ, 0 < 1 / (4 * Real.sqrt (loopCountBound G C + 2)) ∧
      1 / (4 * Real.sqrt (loopCountBound G C + 2)) < 1 ∧
      1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
        Coupling.probability (interiorUniformLaw G.current a0 0)
          {h | protectedTau (twoAttemptSuccess G a0 h0 beforeHeight middleHeight low
            (returnDepth G C)) 2 h ≤ 2} := by
  obtain ⟨B, hB, hBC, hlog⟩ := exists_sourceOutsideCountCap _ _ P.outsidec_pos
  exact ⟨B, by positivity, initialTwoAttemptRate_lt_one _,
    twoAttempt_probability_lower_of_exactSource_at_cap
      G a0 ha h0 stop P H hk haInner hkInner hscale hlarge hB hBC hlog
      (hgeom B) beforeHeight middleHeight low hdom⟩

/-- The filtration for one initial block: no random information at time zero,
and the complete finite second-attempt output at every positive time. -/
def initialTwoAttemptFiltration {Ω : Type*} :
    Filtration ℕ (⊤ : MeasurableSpace Ω) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' i j hij := by
    by_cases hi : i = 0
    · subst i
      simp
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' n := by simp

@[simp] theorem initialTwoAttemptFiltration_zero {Ω : Type*} :
    initialTwoAttemptFiltration (Ω := Ω) 0 = ⊥ := rfl

/-- The initial `hstop` statement itself: conditioning on the complete failed
prefix and on the bottom history sigma-algebra does not change the fresh
second-attempt posterior. -/
theorem exists_initial_hstop_of_exactSource
    (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : InteriorExactProposition41Input G.current a0 h0 stop)
    (H : DomainDataOutsideCountLeAnnulusIntersection G a0 h0 stop)
    {aInner kInner r : ℕ} (hk : 200 ≤ K) (haInner : 1 ≤ aInner)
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
    (hgate : observationConstant G * r ≤ 2 ^ s) :
    ∃ C : ℕ, 0 < 1 / (4 * Real.sqrt (loopCountBound G C + 2)) ∧
      1 / (4 * Real.sqrt (loopCountBound G C + 2)) < 1 ∧
      let μ := (interiorUniformLaw G.current a0 0).toMeasure
      let A := {h | protectedTau (twoAttemptSuccess G a0 h0 beforeHeight middleHeight low
        (returnDepth G C)) 2 h ≤ 2}
      let B := protectedNonSuccessEvent v (twoAttemptPrime G a0 h0 (returnDepth G C))
        (twoAttemptSuccess G a0 h0 beforeHeight middleHeight low (returnDepth G C))
        (observationConstant G) r 0
      ∀ᵐ h ∂(μ.restrict B),
        1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
          (condExpKernel μ (initialTwoAttemptFiltration
            (Ω := InteriorExtension G.current a0 0) 0) h).real A := by
  obtain ⟨C, hpos, hb1, hbound⟩ := exists_twoAttempt_probability_lower_of_exactSource
    G a0 ha h0 stop P H hk haInner hkInner hscale hlarge hgeom
    beforeHeight middleHeight low hdom
  refine ⟨C, hpos, hb1, ?_⟩
  dsimp only
  let μ := (interiorUniformLaw G.current a0 0).toMeasure
  let A := {h | protectedTau (twoAttemptSuccess G a0 h0 beforeHeight middleHeight low
    (returnDepth G C)) 2 h ≤ 2}
  let B := protectedNonSuccessEvent v (twoAttemptPrime G a0 h0 (returnDepth G C))
    (twoAttemptSuccess G a0 h0 beforeHeight middleHeight low (returnDepth G C))
    (observationConstant G) r 0
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hmeasure : 1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤ μ.real A := by
    rw [← SecondLargeDomain.probability_eq_toMeasure_real _ hA]
    exact hbound
  have hB : B = Set.univ := twoAttempt_nonSuccess_zero_eq_univ
    G a0 h0 beforeHeight middleHeight low (returnDepth G C) r hgate
  change ∀ᵐ h ∂(μ.restrict B), 1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
    (condExpKernel μ (initialTwoAttemptFiltration (Ω := InteriorExtension G.current a0 0) 0) h).real A
  rw [hB, Measure.restrict_univ]
  have hbot : ∀ᵐ h ∂μ, 1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
      (condExpKernel μ ⊥ h).real A := by
    filter_upwards [ae_condExpKernel_bot_real μ hA] with h hh
    rw [hh]
    exact hmeasure
  rw [initialTwoAttemptFiltration_zero]
  exact hbot

end
end SquareIce.RaySpinka.ProtectedIteration.InitialTwoAttempt
