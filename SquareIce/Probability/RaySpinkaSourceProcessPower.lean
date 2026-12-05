import SquareIce.Probability.RaySpinkaSourceProcessScale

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
theorem finalPair_agrees_of_protectedStop
    {v : Lattice} {prime : ℕ → Ω → Option (Finset Lattice)}
    {success : ℕ → Ω → Prop} {C₀ r m : ℕ}
    {colors : Ω → (Lattice → ZMod 3) × (Lattice → ZMod 3)}
    {I : Finset Lattice} (hI : I ⊆ vertexBox v r)
    (hC₀ : 1 ≤ C₀)
    (hcommon : ∀ i ω D, success i ω → prime i ω = some D →
      ∀ z ∈ D, (colors ω).1 z = (colors ω).2 z)
    {ω : Ω} (hstop : ω ∈ protectedStopEvent v prime success C₀ r m) :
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
      exact hne (hcommon i ω D hs.1 hD z
        ((vertexBox_subset_vertexBox v hr).trans hbox (hI hz)))

/-- Whole-region power using the source's two proved conditional
probability assertions (pp. 17--18). No desired whole-region estimate
is an input. The histories live on their original probability space. -/
theorem measureReal_finalDisagreement_le_power_of_cited_source
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : Lattice}
    {prime : ℕ → Ω → Option (Finset Lattice)}
    {success : ℕ → Ω → Prop}
    {colors : Ω → (Lattice → ZMod 3) × (Lattice → ZMod 3)}
    {I : Finset Lattice} {C₀ r q L rObs t : ℕ}
    {C c theta b epsilon ell K : ℝ}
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
        (protectedNonSuccessEvent v prime success C₀ r (2*j))),
      b ≤ (condExpKernel (mΩ := mΩ) μ (ℱ (2*j)) ω).real
        {ω' | protectedTau success (2*(j+1)) ω' ≤ 2*(j+1)})
    (hC₀ : 1 ≤ C₀) (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (hb0 : 0 < b) (hb1 : b < 1) (hepsilon : 0 < epsilon)
    (hepsM : epsilon * Real.log (1+(2*C*Real.exp c)*theta/(c/4-theta)) ≤ theta/2)
    (hell : 0 ≤ ell)
    (hscale : -Real.log ((rObs : ℝ)/t)/Real.log 2 ≤ ell+K) :
    μ.real {ω | colors ω ∈ interiorDisagreement I} ≤
      protectedPowerConstant theta b epsilon K *
      ((rObs : ℝ)/t) ^ protectedPowerAlpha theta b epsilon := by
  let M : ℝ := 1+(2*C*Real.exp c)*theta/(c/4-theta)
  have hM : 1 ≤ M := by
    dsimp [M]
    have hden : 0 < c/4-theta := by linarith
    have hC' : 0 ≤ C := by linarith
    have hn : 0 ≤ (2*C*Real.exp c)*theta/(c/4-theta) := by positivity
    linarith
  have hB : ∀ j, MeasurableSet[ℱ (2*j)]
      (protectedNonSuccessEvent v prime success C₀ r (2*j)) := by
    intro j
    exact measurableSet_protectedNonSuccessEvent
      (hsuccessMeasurable (2*j)) (hgateMeasurable (2*j))
  have hcond : ∀ j, ∀ᵐ ω ∂(μ.restrict
      (protectedNonSuccessEvent v prime success C₀ r (2*j))),
      (condExpKernel (mΩ := mΩ) μ (ℱ (2*j)) ω).real
        (protectedNonSuccessEvent v prime success C₀ r (2*(j+1))) ≤ 1-b := by
    intro j
    exact protectedNonSuccess_condExpKernel_le_one_sub_of_tau_le
      ((ℱ.le _) _ (hB (j+1))) (hstop j)
  have hnon : μ.real (protectedNonSuccessEvent v prime success C₀ r
      (protectedHorizon epsilon ell)) ≤
      (1-b) ^ ((protectedHorizon epsilon ell)/2) := by
    apply measureReal_protectedNonSuccess_le_pow_floor_div_two hB hcond
    linarith
  have hexit : μ.real (protectedScaleExitEvent v prime success C₀ r
      (protectedHorizon epsilon ell)) ≤
      Real.exp (-theta*ell)*M^(protectedHorizon epsilon ell) :=
    measureReal_scaleExit_le_of_cited_decrement hmono hinit hq hellLoss
      hΔ hC hc hθ hθc hsource
  have ht : 0 < t := by omega
  have hr : 0 < (rObs : ℝ) := by exact_mod_cast hrObs
  have hrho : 0 < (rObs : ℝ)/t := by positivity
  have hrho1 : (rObs : ℝ)/t ≤ 1 := by
    apply (div_le_one (by exact_mod_cast (show 0 < t by omega))).mpr
    exact_mod_cast hrt
  apply measureReal_le_protectedPower_of_two_tails
    (scaleExit := protectedScaleExitEvent v prime success C₀ r
      (protectedHorizon epsilon ell))
    (nonSuccess := protectedNonSuccessEvent v prime success C₀ r
      (protectedHorizon epsilon ell))
    ?_ hexit hnon hrho hrho1 hθ hM hb0 hb1 hepsilon hepsM hell hscale
  intro ω hω
  apply mem_scaleExit_union_nonSuccess_of_not_protectedStop
  intro hs
  exact finalPair_agrees_of_protectedStop hI hC₀ hcommon hs hω

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
