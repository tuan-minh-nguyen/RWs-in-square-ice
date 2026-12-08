import SquareIce.Probability.RaySpinkaSourceScale
import SquareIce.Probability.RaySpinkaObservationDisagreement
import SquareIce.Probability.RaySpinkaProtectedPowerArithmetic
import Mathlib.Data.ZMod.Basic

set_option warningAsError true

/-! Development candidate. Extend the cited fixed-target process to
one whole-box disagreement event on its final output pair. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real
namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.ProcessInputs
open SquareIce.RaySpinka.WholeInteriorLimit

noncomputable section
variable {Ω : Type*}

/-- The entire finite observation set is protected by one successful
common circuit. The final fields need not be proper outside their
original domains: padding is immaterial to this implication. -/
theorem finalPair_agrees_of_protectedStop_at
    {v : Lattice} {prime : ℕ → Ω → Option (Finset Lattice)}
    {success : ℕ → Ω → Prop} {C₀ r m : ℕ}
    {colors : Ω → (Lattice → ZMod 3) × (Lattice → ZMod 3)}
    {I : Finset Lattice} (hI : I ⊆ vertexBox v r)
    (hC₀ : 1 ≤ C₀)
    {ω : Ω} (hcommon : ∀ i D, success i ω → prime i ω = some D →
      ∀ z ∈ D, (colors ω).1 z = (colors ω).2 z)
    (hstop : ω ∈ protectedStopEvent v prime success C₀ r m) :
    colors ω ∉ interiorDisagreement I := by
  obtain ⟨i, _hi, hs, hscale⟩ := mem_protectedStopEvent_iff.mp hstop
  have hg := hscale i (le_refl i)
  cases hD : prime i ω with
  | none =>
      rw [hD] at hg
      simp [DyadicScaleGate] at hg
  | some D =>
      rw [hD] at hg
      obtain ⟨q, hq, hbox⟩ := hg
      have hr : r ≤ 2 ^ q := by
        calc
          r = 1 * r := by omega
          _ ≤ C₀ * r := Nat.mul_le_mul_right r hC₀
          _ ≤ 2 ^ q := hq
      intro hbad
      obtain ⟨z, hz, hne⟩ := mem_interiorDisagreement_iff.mp hbad
      exact hne (hcommon i D hs.1 hD z
        ((vertexBox_subset_vertexBox v hr).trans hbox (hI hz)))

/-- A global common-agreement condition protects every successful sample. -/
theorem finalPair_agrees_of_protectedStop
    {v : Lattice} {prime : ℕ → Ω → Option (Finset Lattice)}
    {success : ℕ → Ω → Prop} {C₀ r m : ℕ}
    {colors : Ω → (Lattice → ZMod 3) × (Lattice → ZMod 3)}
    {I : Finset Lattice} (hI : I ⊆ vertexBox v r)
    (hC₀ : 1 ≤ C₀)
    (hcommon : ∀ i ω D, success i ω → prime i ω = some D →
      ∀ z ∈ D, (colors ω).1 z = (colors ω).2 z)
    {ω : Ω} (hstop : ω ∈ protectedStopEvent v prime success C₀ r m) :
    colors ω ∉ interiorDisagreement I :=
  finalPair_agrees_of_protectedStop_at hI hC₀ (fun i D => hcommon i ω D) hstop

/-- We combine the scale-loss estimate from time zero and the two-step
success estimate from the end of the initial exploration. We require
common-interior agreement almost surely, as for a finite sampling law
whose successful outputs agree on its support. -/
theorem measureReal_finalDisagreement_le_power_after_initial_steps_of_ae_agreement
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : Lattice}
    {prime : ℕ → Ω → Option (Finset Lattice)}
    {success : ℕ → Ω → Prop}
    {colors : Ω → (Lattice → ZMod 3) × (Lattice → ZMod 3)}
    {I : Finset Lattice} {C₀ r q L rObs t : ℕ}
    {C c theta b epsilon ell K : ℝ} {initialSteps : ℕ}
    (hI : I ⊆ vertexBox v r)
    (hcommon : ∀ᵐ ω ∂μ, ∀ i D, success i ω → prime i ω = some D →
      ∀ z ∈ D, (colors ω).1 z = (colors ω).2 z)
    (hmono : ∀ i ω, sourceScale v (prime (i+1) ω) ≤ sourceScale v (prime i ω))
    (hinit : ∀ ω, ∃ D, prime 0 ω = some D ∧ vertexBox v (2 ^ (q+L)) ⊆ D)
    (hq : C₀ * r ≤ 2 ^ q) (hellLoss : ell ≤ (L : ℝ))
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i+1)]
      (fun ω => (sourceLoss v prime i ω : ℝ)))
    (hC : 1 ≤ C) (hc : 0 < c) (hθ : 0 < theta) (hθc : theta < c/4)
    (hsource : ∀ i, ∀ᵐ ω ∂(μ.trim (ℱ.le i)), ∀ u : ℕ,
      (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
        {ω' | 2*u+1 ≤ sourceLoss v prime i ω'} ≤ C * Real.exp (-c*u))
    (hsuccessMeasurable : ∀ n j, j ≤ n → MeasurableSet[ℱ n] {ω | success j ω})
    (hgateMeasurable : ∀ n j, j ≤ n →
      MeasurableSet[ℱ n] {ω | DyadicScaleGate v C₀ r (prime j ω)})
    (hstop : ∀ j, ∀ᵐ ω ∂(μ.restrict
        (protectedNonSuccessEvent v prime success C₀ r (initialSteps + 2*j))),
      b ≤ (condExpKernel (mΩ := mΩ) μ (ℱ (initialSteps + 2*j)) ω).real
        {ω' | protectedTau success (initialSteps + 2*(j+1)) ω' ≤ initialSteps + 2*(j+1)})
    (hC₀ : 1 ≤ C₀) (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (hb0 : 0 < b) (hb1 : b < 1) (hepsilon : 0 < epsilon)
    (hepsM : epsilon * Real.log (1+(2*C*Real.exp c)*theta/(c/4-theta)) ≤ theta/2)
    (hell : 0 ≤ ell)
    (hscale : -Real.log ((rObs : ℝ)/t)/Real.log 2 ≤ ell+K) :
    let M : ℝ := 1 + (2 * C * Real.exp c) * theta / (c / 4 - theta)
    μ.real {ω | colors ω ∈ interiorDisagreement I} ≤
      (M ^ initialSteps * Real.exp ((theta / 2) * K) +
       Real.exp ((-Real.log (1 - b)) + ((-Real.log (1 - b)) * epsilon / 2) * K)) *
      ((rObs : ℝ)/t) ^ protectedPowerAlpha theta b epsilon := by
  dsimp only
  let M : ℝ := 1+(2*C*Real.exp c)*theta/(c/4-theta)
  have hM : 1 ≤ M := by
    dsimp [M]
    have hden : 0 < c/4-theta := by linarith
    have hC' : 0 ≤ C := by linarith
    have hn : 0 ≤ (2*C*Real.exp c)*theta/(c/4-theta) := by positivity
    linarith
  let B := protectedNonSuccessEvent v prime success C₀ r
  have hB : ∀ j, MeasurableSet[ℱ (initialSteps + 2 * j)] (B (initialSteps + 2 * j)) := by
    intro j
    exact measurableSet_protectedNonSuccessEvent
      (hsuccessMeasurable (initialSteps + 2 * j))
      (hgateMeasurable (initialSteps + 2 * j))
  have hcond : ∀ j, ∀ᵐ ω ∂(μ.restrict (B (initialSteps + 2 * j))),
      (condExpKernel (mΩ := mΩ) μ (ℱ (initialSteps + 2 * j)) ω).real
        (B (initialSteps + 2 * (j + 1))) ≤ 1 - b := by
    intro j
    exact protectedNonSuccess_condExpKernel_le_one_sub_of_tau_le
      ((ℱ.le _) _ (hB (j + 1))) (hstop j)
  have hq0 : 0 ≤ 1 - b := by linarith
  let m := protectedHorizon epsilon ell
  have hnon : μ.real (B (m + initialSteps)) ≤ (1 - b) ^ (m / 2) := by
    rw [Nat.add_comm m initialSteps]
    calc
      _ ≤ (1 - b) ^ (m / 2) * μ.real (B initialSteps) :=
        measureReal_le_pow_of_antitone_condExpKernel_after
          B hB (protectedNonSuccessEvent_antitone v) hcond hq0 m
      _ ≤ (1 - b) ^ (m / 2) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (measureReal_le_one (μ := μ) (s := B initialSteps))
            (pow_nonneg hq0 _)
  have hexit : μ.real (protectedScaleExitEvent v prime success C₀ r (m + initialSteps)) ≤
      Real.exp (-theta * ell) * M ^ (m + initialSteps) :=
    measureReal_scaleExit_le_of_cited_decrement hmono hinit hq hellLoss
      hΔ hC hc hθ hθc hsource
  have ht : 0 < t := by omega
  have hr : 0 < (rObs : ℝ) := by exact_mod_cast hrObs
  have hrho : 0 < (rObs : ℝ)/t := by positivity
  have hrho1 : (rObs : ℝ)/t ≤ 1 := by
    apply (div_le_one (by exact_mod_cast (show 0 < t by omega))).mpr
    exact_mod_cast hrt
  let agrees (ω : Ω) : Prop := ∀ i D, success i ω → prime i ω = some D →
    ∀ z ∈ D, (colors ω).1 z = (colors ω).2 z
  have hrestrict : {ω | colors ω ∈ interiorDisagreement I} =ᵐ[μ]
      {ω | colors ω ∈ interiorDisagreement I ∧ agrees ω} := by
    filter_upwards [hcommon] with ω hω
    have hagrees : agrees ω := hω
    change (colors ω ∈ interiorDisagreement I) =
      (colors ω ∈ interiorDisagreement I ∧ agrees ω)
    simp only [hagrees, and_true]
  rw [measureReal_congr hrestrict]
  apply measureReal_le_protectedPower_after_initial_steps
    (initialSteps := initialSteps)
    (scaleExit := protectedScaleExitEvent v prime success C₀ r (m + initialSteps))
    (nonSuccess := protectedNonSuccessEvent v prime success C₀ r (m + initialSteps))
    ?_ hexit hnon hrho hrho1 hθ hM hb0 hb1 hepsilon hepsM hell hscale
  intro ω hω
  apply mem_scaleExit_union_nonSuccess_of_not_protectedStop
  intro hs
  exact finalPair_agrees_of_protectedStop_at hI hC₀ hω.2 hs hω.1

/-- The same estimate under the pointwise common-agreement condition. -/
theorem measureReal_finalDisagreement_le_power_after_initial_steps
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : Lattice}
    {prime : ℕ → Ω → Option (Finset Lattice)}
    {success : ℕ → Ω → Prop}
    {colors : Ω → (Lattice → ZMod 3) × (Lattice → ZMod 3)}
    {I : Finset Lattice} {C₀ r q L rObs t : ℕ}
    {C c theta b epsilon ell K : ℝ} {initialSteps : ℕ}
    (hI : I ⊆ vertexBox v r)
    (hcommon : ∀ i ω D, success i ω → prime i ω = some D →
      ∀ z ∈ D, (colors ω).1 z = (colors ω).2 z)
    (hmono : ∀ i ω, sourceScale v (prime (i+1) ω) ≤ sourceScale v (prime i ω))
    (hinit : ∀ ω, ∃ D, prime 0 ω = some D ∧ vertexBox v (2 ^ (q+L)) ⊆ D)
    (hq : C₀ * r ≤ 2 ^ q) (hellLoss : ell ≤ (L : ℝ))
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i+1)]
      (fun ω => (sourceLoss v prime i ω : ℝ)))
    (hC : 1 ≤ C) (hc : 0 < c) (hθ : 0 < theta) (hθc : theta < c/4)
    (hsource : ∀ i, ∀ᵐ ω ∂(μ.trim (ℱ.le i)), ∀ u : ℕ,
      (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
        {ω' | 2*u+1 ≤ sourceLoss v prime i ω'} ≤ C * Real.exp (-c*u))
    (hsuccessMeasurable : ∀ n j, j ≤ n → MeasurableSet[ℱ n] {ω | success j ω})
    (hgateMeasurable : ∀ n j, j ≤ n →
      MeasurableSet[ℱ n] {ω | DyadicScaleGate v C₀ r (prime j ω)})
    (hstop : ∀ j, ∀ᵐ ω ∂(μ.restrict
        (protectedNonSuccessEvent v prime success C₀ r (initialSteps + 2*j))),
      b ≤ (condExpKernel (mΩ := mΩ) μ (ℱ (initialSteps + 2*j)) ω).real
        {ω' | protectedTau success (initialSteps + 2*(j+1)) ω' ≤ initialSteps + 2*(j+1)})
    (hC₀ : 1 ≤ C₀) (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (hb0 : 0 < b) (hb1 : b < 1) (hepsilon : 0 < epsilon)
    (hepsM : epsilon * Real.log (1+(2*C*Real.exp c)*theta/(c/4-theta)) ≤ theta/2)
    (hell : 0 ≤ ell)
    (hscale : -Real.log ((rObs : ℝ)/t)/Real.log 2 ≤ ell+K) :
    let M : ℝ := 1 + (2 * C * Real.exp c) * theta / (c / 4 - theta)
    μ.real {ω | colors ω ∈ interiorDisagreement I} ≤
      (M ^ initialSteps * Real.exp ((theta / 2) * K) +
       Real.exp ((-Real.log (1 - b)) + ((-Real.log (1 - b)) * epsilon / 2) * K)) *
      ((rObs : ℝ)/t) ^ protectedPowerAlpha theta b epsilon :=
  measureReal_finalDisagreement_le_power_after_initial_steps_of_ae_agreement hI
    (ae_of_all _ fun ω i D => hcommon i ω D) hmono hinit hq hellLoss hΔ hC hc hθ hθc hsource
    hsuccessMeasurable hgateMeasurable hstop hC₀ hrObs hrt hb0 hb1 hepsilon hepsM hell hscale

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
