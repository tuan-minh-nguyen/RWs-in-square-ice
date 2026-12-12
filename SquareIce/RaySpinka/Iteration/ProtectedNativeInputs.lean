import SquareIce.RaySpinka.Iteration.ProtectedProcessInputs
import SquareIce.RaySpinka.Exploration.PairedAdaptiveRecursion

set_option warningAsError true

/-!
# Native protected-process inputs

This module constructs three inputs on the actual Ray--Spinka objects: exact
stopped-loss adaptedness from discrete optional-domain adaptedness, proper
colourings from the common-zero height splice, and global-height preservation
along the genuine paired source-simple stopped recursion.  No loop-count or
conditional probability estimate is asserted here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.NativeInputs

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.PairedAdaptiveRecursion
open SquareIce.RaySpinka.NativeColoringCoupling

noncomputable section

/-- The exact real stopped loss is adapted whenever the two optional finite
source domains are adapted to the discrete measurable space.  Writing the
measurable space explicitly avoids inventing a global `Option` instance. -/
theorem stronglyMeasurable_stoppedDyadicLoss_of_discrete
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {v : ℤ × ℤ} {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))} (i : ℕ)
    (hold : @Measurable Ω (Option (Finset (ℤ × ℤ))) (ℱ (i + 1)) ⊤ (prime i))
    (hnew : @Measurable Ω (Option (Finset (ℤ × ℤ))) (ℱ (i + 1)) ⊤
      (prime (i + 1))) :
    StronglyMeasurable[ℱ (i + 1)] (fun ω =>
      (Equation47M5.stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) : ℝ)) := by
  let _ : MeasurableSpace (Option (Finset (ℤ × ℤ))) := ⊤
  let _ : DiscreteMeasurableSpace (Option (Finset (ℤ × ℤ))) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hp : @Measurable Ω (Option (Finset (ℤ × ℤ)) × Option (Finset (ℤ × ℤ)))
      (ℱ (i + 1)) inferInstance (fun ω => (prime i ω, prime (i + 1) ω)) :=
    hold.prodMk hnew
  have hloss : Measurable (fun x : Option (Finset (ℤ × ℤ)) × Option (Finset (ℤ × ℤ)) =>
      (Equation47M5.stoppedDyadicLoss (v := v) x.1 x.2 : ℝ)) :=
    Measurable.of_discrete
  exact (hloss.comp hp).stronglyMeasurable

/-- All prefix loss variables are adapted from the same discrete domain
adaptedness hypotheses used by the native stopped construction. -/
theorem stronglyAdapted_stoppedDyadicLoss_of_discrete
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {v : ℤ × ℤ} {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    (hprime : ∀ i, @Measurable Ω (Option (Finset (ℤ × ℤ))) (ℱ i) ⊤ (prime i)) :
    ∀ i, StronglyMeasurable[ℱ (i + 1)] (fun ω =>
      (Equation47M5.stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) : ℝ)) := by
  intro i
  exact stronglyMeasurable_stoppedDyadicLoss_of_discrete i
    ((hprime i).mono (ℱ.mono (Nat.le_succ i)) le_rfl) (hprime (i + 1))

/-- The dyadic gate at any revealed stage is a prefix event for the same
filtration. -/
theorem measurableSet_dyadicScaleGate_of_discrete
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {v : ℤ × ℤ} {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {C₀ r : ℕ} {n j : ℕ} (hjn : j ≤ n)
    (hprime : @Measurable Ω (Option (Finset (ℤ × ℤ))) (ℱ j) ⊤ (prime j)) :
    MeasurableSet[ℱ n] {ω | DyadicScaleGate v C₀ r (prime j ω)} := by
  let _ : MeasurableSpace (Option (Finset (ℤ × ℤ))) := ⊤
  let _ : DiscreteMeasurableSpace (Option (Finset (ℤ × ℤ))) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hm : @MeasurableSet Ω (ℱ j) {ω | DyadicScaleGate v C₀ r (prime j ω)} := by
    change MeasurableSet[ℱ j] (prime j ⁻¹' {D | DyadicScaleGate v C₀ r D})
    exact hprime MeasurableSet.of_discrete
  exact (ℱ.mono hjn) _ hm

/-- A height modulo three as a genuine proper full-plane colouring. -/
noncomputable def properColoringOfHeight (h : ℤ × ℤ → ℤ) (hh : IsHeight h) :
    M7.ProperColoring :=
  ⟨fun z => (h z : ZMod 3), height_isProperColoring h hh⟩

@[simp] theorem properColoringOfHeight_apply (h : ℤ × ℤ → ℤ) (hh : IsHeight h)
    (z : ℤ × ℤ) :
    (properColoringOfHeight h hh).1 z = (h z : ZMod 3) := rfl

/-- Turn two genuine heights into a pair of proper colourings. -/
noncomputable def properColoringPairOfHeights
    (heights : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))
    (hh : IsHeight heights.1 ∧ IsHeight heights.2) :
    M7.ProperColoring × M7.ProperColoring :=
  (properColoringOfHeight heights.1 hh.1, properColoringOfHeight heights.2 hh.2)

/-- Proper-colouring output of the literal common-zero height splice. -/
noncomputable def commonZeroProperColoringPair
    {v : ℤ × ℤ} {new : AdaptiveLoopState v} {h h' : ℤ × ℤ → ℤ}
    (hs : CommonZeroHeightLoop new h h') (hh : IsHeight h) (hh' : IsHeight h') :
    M7.ProperColoring × M7.ProperColoring :=
  properColoringPairOfHeights (commonZeroHeightPair new h h')
    (isHeight_commonZeroHeightPair hs hh hh')

/-- The constructed colours are definitionally the reductions of the two
spliced heights required by the protected finite-power client. -/
theorem commonZeroProperColoringPair_spec
    {v : ℤ × ℤ} {new : AdaptiveLoopState v} {h h' : ℤ × ℤ → ℤ}
    (hs : CommonZeroHeightLoop new h h') (hh : IsHeight h) (hh' : IsHeight h')
    (z : ℤ × ℤ) :
    (commonZeroProperColoringPair hs hh hh').1.1 z =
        ((commonZeroHeightPair new h h').1 z : ZMod 3) ∧
      (commonZeroProperColoringPair hs hh hh').2.1 z =
        ((commonZeroHeightPair new h h').2 z : ZMod 3) :=
  ⟨rfl, rfl⟩

/-- Proper colours preserve the common-zero splice agreement on its complete
selected enclosure. -/
theorem commonZeroProperColoringPair_agree
    {v : ℤ × ℤ} {new : AdaptiveLoopState v} {h h' : ℤ × ℤ → ℤ}
    (hs : CommonZeroHeightLoop new h h') (hh : IsHeight h) (hh' : IsHeight h')
    {z : ℤ × ℤ} (hz : z ∈ new.unprimed) :
    (commonZeroProperColoringPair hs hh hh').1.1 z =
      (commonZeroProperColoringPair hs hh hh').2.1 z := by
  exact commonZeroHeightPair_color_agree_of_mem hs hz

/-- Vertical normalization at a source-simple successor preserves the global
unit-step height law. -/
theorem isHeight_of_sourceSimpleNext_eq
    {v : ℤ × ℤ} {s t : ShiftedCurrent v}
    (hnext : sourceSimpleNext? s = some t) (hh : IsHeight s.currentHeight) :
    IsHeight t.currentHeight := by
  obtain ⟨γ, hγ, rfl⟩ := (sourceSimpleNext?_eq_some_iff s t).mp hnext
  intro z
  simpa only [shiftedCurrentOfSelection_apply, sub_sub_sub_cancel_right] using hh z

/-- A paired successor preserves both global height laws. -/
theorem isHeight_of_pairedSourceSimpleNext_eq
    {v : ℤ × ℤ} {p q : OrderedCurrentPair v}
    (hnext : pairedSourceSimpleNext? p = some q)
    (hhigh : IsHeight p.high.currentHeight) (hlow : IsHeight p.low.currentHeight) :
    IsHeight q.high.currentHeight ∧ IsHeight q.low.currentHeight := by
  have hs := pairedSourceSimpleNext?_spec hnext
  exact ⟨isHeight_of_sourceSimpleNext_eq hs.1 hhigh,
    isHeight_of_sourceSimpleNext_eq hs.2.1 hlow⟩

/-- Every surviving state of the actual paired stopped iteration is a global
unit-step height whenever the two initial currents are. -/
theorem isHeight_of_pairedSourceSimpleStoppedIterate_eq
    {v : ℤ × ℤ} {n : ℕ} {p q : OrderedCurrentPair v}
    (hq : pairedSourceSimpleStoppedIterate n p = some q)
    (hhigh : IsHeight p.high.currentHeight) (hlow : IsHeight p.low.currentHeight) :
    IsHeight q.high.currentHeight ∧ IsHeight q.low.currentHeight := by
  induction n generalizing p q with
  | zero =>
      simp only [pairedSourceSimpleStoppedIterate, Option.some.injEq] at hq
      cases hq
      exact ⟨hhigh, hlow⟩
  | succ n ih =>
      cases hn : pairedSourceSimpleStoppedIterate n p with
      | none => simp [pairedSourceSimpleStoppedIterate, hn] at hq
      | some r =>
          have hstep : pairedSourceSimpleNext? r = some q := by
            simpa only [pairedSourceSimpleStoppedIterate, hn, Option.bind_some] using hq
          have hr := ih hn hhigh hlow
          exact isHeight_of_pairedSourceSimpleNext_eq hstep hr.1 hr.2


/-- The actual paired stopped iterate whose optional common domain can be used
as a protected domain once its raw stopped-step certificates are supplied. -/
noncomputable def pairedProtectedIterate {Ω : Type*} {v : ℤ × ℤ}
    (start : Ω → OrderedCurrentPair v) (i : ℕ) (ω : Ω) :
    Option (OrderedCurrentPair v) :=
  pairedSourceSimpleStoppedIterate i (start ω)

/-- The optional common current domain, with recursion failure retained as
`none`; no fallback domain is installed. -/
noncomputable def pairedProtectedPrime {Ω : Type*} {v : ℤ × ℤ}
    (start : Ω → OrderedCurrentPair v) (i : ℕ) (ω : Ω) :
    Option (Finset (ℤ × ℤ)) :=
  (pairedProtectedIterate start i ω).map fun q => q.high.root.certificate.enclosed

/-- The native optional scale.  Its value after failure is irrelevant to `hs`
and `hbox`, but no geometric success is inferred from that default. -/
noncomputable def pairedProtectedScale {Ω : Type*} {v : ℤ × ℤ}
    (start : Ω → OrderedCurrentPair v) (i : ℕ) (ω : Ω) : ℕ :=
  ((pairedProtectedIterate start i ω).map fun q =>
    enclosedDyadicExponent q.high.root.certificate.enclosed v).getD 0

@[simp] theorem pairedProtectedIterate_zero {Ω : Type*} {v : ℤ × ℤ}
    (start : Ω → OrderedCurrentPair v) (ω : Ω) :
    pairedProtectedIterate start 0 ω = some (start ω) := rfl

@[simp] theorem pairedProtectedPrime_zero {Ω : Type*} {v : ℤ × ℤ}
    (start : Ω → OrderedCurrentPair v) (ω : Ω) :
    pairedProtectedPrime start 0 ω = some (start ω).high.root.certificate.enclosed := rfl

/-- The actual initial root supplies the protected initial-domain input from
its literal dyadic-box enclosure. -/
theorem pairedProtectedInitial_enclosure {Ω : Type*} {v : ℤ × ℤ}
    (start : Ω → OrderedCurrentPair v) {q₀ L : ℕ} (ω : Ω)
    (hbox : vertexBox v (2 ^ (q₀ + L)) ⊆ (start ω).high.root.certificate.enclosed) :
    ∃ D, pairedProtectedPrime start 0 ω = some D ∧ vertexBox v (2 ^ (q₀ + L)) ⊆ D := by
  exact ⟨(start ω).high.root.certificate.enclosed, pairedProtectedPrime_zero start ω, hbox⟩

/-- Adaptedness of the actual paired iterate gives adaptedness of its optional
native domain, without any additional choice principle or surrogate process. -/
theorem measurable_pairedProtectedPrime_of_discrete {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ} (start : Ω → OrderedCurrentPair v) (i : ℕ)
    (hiter : @Measurable Ω (Option (OrderedCurrentPair v)) (ℱ i) ⊤
      (pairedProtectedIterate start i)) :
    @Measurable Ω (Option (Finset (ℤ × ℤ))) (ℱ i) ⊤
      (pairedProtectedPrime start i) := by
  let _ : MeasurableSpace (Option (OrderedCurrentPair v)) := ⊤
  let _ : DiscreteMeasurableSpace (Option (OrderedCurrentPair v)) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let _ : MeasurableSpace (Option (Finset (ℤ × ℤ))) := ⊤
  let _ : DiscreteMeasurableSpace (Option (Finset (ℤ × ℤ))) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  exact Measurable.of_discrete.comp hiter

/-- The scale is exactly the enclosed dyadic exponent on every surviving
paired source domain. -/
theorem pairedProtectedScale_spec {Ω : Type*} {v : ℤ × ℤ}
    {start : Ω → OrderedCurrentPair v} {i : ℕ} {ω : Ω}
    {D : Finset (ℤ × ℤ)} (hD : pairedProtectedPrime start i ω = some D) :
    enclosedDyadicExponent D v = pairedProtectedScale start i ω := by
  cases hp : pairedProtectedIterate start i ω with
  | none => simp [pairedProtectedPrime, hp] at hD
  | some q =>
      simp [pairedProtectedPrime, pairedProtectedScale, hp] at hD ⊢
      cases hD
      rfl

/-- The remaining unit-domain premise is explicit: abstract `target_mem` alone
is not strengthened to containment of the radius-one box. -/
theorem pairedProtectedScale_box {Ω : Type*} {v : ℤ × ℤ}
    {start : Ω → OrderedCurrentPair v} {i : ℕ} {ω : Ω}
    {D : Finset (ℤ × ℤ)} (hD : pairedProtectedPrime start i ω = some D)
    (hunit : vertexBox v (2 ^ 0) ⊆ D) :
    vertexBox v (2 ^ pairedProtectedScale start i ω) ⊆ D := by
  rw [← pairedProtectedScale_spec hD]
  exact vertexBox_enclosedDyadicExponent hunit

end

end SquareIce.RaySpinka.ProtectedIteration.NativeInputs
