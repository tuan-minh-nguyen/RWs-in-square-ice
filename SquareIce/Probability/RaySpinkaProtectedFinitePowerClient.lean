import SquareIce.Probability.RaySpinkaProtectedFinitePower

set_option warningAsError true

/-!
# Native whole-arrow client of the protected finite power

The output event here is the one colour-disagreement event over every support
of every arrow in the observation box. The two remaining statistical inputs
are visible: a scale-exit estimate and historywise two-attempt conditional
failure estimates. The deterministic enclosure, event trichotomy, induction,
horizon optimization and conversion to a power are proved, not reassumed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.WholeRegionCovariance

noncomputable section

variable {Ω : Type*}

/-- Scale exit before, or at, either the horizon or the common-circuit stop. -/
def protectedScaleExitEvent (v : ℤ × ℤ)
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ)))
    (success : ℕ → Ω → Prop) (C₀ r m : ℕ) : Set Ω :=
  {ω | protectedZeta v prime C₀ r m ω ≤ m ∧
    protectedZeta v prime C₀ r m ω ≤ protectedTau success m ω}

/-- The three alternatives in the manuscript: protected success, scale exit,
or non-success with no scale exit. -/
lemma mem_scaleExit_union_nonSuccess_of_not_protectedStop {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r m : ℕ} {ω : Ω}
    (hstop : ω ∉ protectedStopEvent v prime success C₀ r m) :
    ω ∈ protectedScaleExitEvent v prime success C₀ r m ∪
      protectedNonSuccessEvent v prime success C₀ r m := by
  by_cases htau : protectedTau success m ω ≤ m
  · by_cases htz : protectedTau success m ω < protectedZeta v prime C₀ r m ω
    · exact (hstop ⟨htau, htz⟩).elim
    · left
      exact ⟨by omega, by omega⟩
  · by_cases hzeta : protectedZeta v prime C₀ r m ω ≤ m
    · left
      exact ⟨hzeta, by omega⟩
    · right
      exact ⟨by omega, by omega⟩

/-- The actual pair produced by the stopped exploration.  Failure values are
still well-defined because `colors` is defined at every finite index. -/
noncomputable def protectedColoringOutput
    (success : ℕ → Ω → Prop)
    (colors : ℕ → Ω → M7.ProperColoring × M7.ProperColoring)
    (m : ℕ) (ω : Ω) : M7.ProperColoring × M7.ProperColoring :=
  colors (protectedTau success m ω) ω

/-- Disagreement of the actual stopped pair on every supporting colour. -/
def protectedArrowSupportDisagreement
    (success : ℕ → Ω → Prop)
    (colors : ℕ → Ω → M7.ProperColoring × M7.ProperColoring)
    (v : ℤ × ℤ) (r m : ℕ) : Set Ω :=
  {ω | protectedColoringOutput success colors m ω ∈
    finiteColoringDisagreement ((arrowObservationBox v r).biUnion arrowColorSupport)}

/-- Transport the protected common-zero splice to actual proper-colouring
outputs and rule out the complete arrow-support disagreement event. -/
theorem not_protectedArrowSupportDisagreement_of_protectedStop {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r m : ℕ}
    {state : ℕ → Ω → AdaptiveLoopState v}
    {high low : ℕ → Ω → (ℤ × ℤ → ℤ)}
    {colors : ℕ → Ω → M7.ProperColoring × M7.ProperColoring}
    (hprime : ∀ i ω, (state i ω).prime = prime i ω)
    (hsuccess : ∀ i ω, success i ω →
      CommonZeroHeightLoop (state i ω) (high i ω) (low i ω))
    (hcolors : ∀ i ω z,
      (colors i ω).1.1 z =
        (((commonZeroHeightPair (state i ω) (high i ω) (low i ω)).1 z : ℤ) :
          ZMod 3) ∧
      (colors i ω).2.1 z =
        (((commonZeroHeightPair (state i ω) (high i ω) (low i ω)).2 z : ℤ) :
          ZMod 3))
    {ω : Ω}
    (hstop : ω ∈ protectedStopEvent v prime success C₀ (r + 1) m)
    (hC : 1 ≤ C₀) :
    ω ∉ protectedArrowSupportDisagreement success colors v r m := by
  obtain ⟨i, him, hi, hscale⟩ := mem_protectedStopEvent_iff.mp hstop
  have ht : protectedTau success m ω = i :=
    firstWithin_eq_of_first him hi.1 hi.2
  have hcommon := hsuccess i ω hi.1
  have hg := hscale i (le_refl i)
  rw [← hprime i ω] at hg
  obtain ⟨C, hCne, _houter, hstatePrime, hunprimed, _hs, _hzero⟩ := hcommon
  rw [hstatePrime] at hg
  obtain ⟨q, hq, hbox⟩ := hg
  have hr : r + 1 ≤ 2 ^ q := by
    calc
      r + 1 = 1 * (r + 1) := by omega
      _ ≤ C₀ * (r + 1) := Nat.mul_le_mul_right (r + 1) hC
      _ ≤ 2 ^ q := hq
  have hQ : vertexBox v (r + 1) ⊆ (state i ω).unprimed := by
    rw [hunprimed]
    exact (vertexBox_subset_vertexBox v hr).trans hbox
  have hcube : colorCube v (r + 1) ⊆ (state i ω).unprimed := by
    rw [← vertexBox_eq_colorCube]
    exact hQ
  intro hbad
  change protectedColoringOutput success colors m ω ∈
    finiteColoringDisagreement ((arrowObservationBox v r).biUnion arrowColorSupport) at hbad
  rw [protectedColoringOutput, ht] at hbad
  apply not_finiteColoringDisagreement_biUnion_of_eq_on_colorCube_succ
    (c := (colors i ω).1) (c' := (colors i ω).2) (z := v) (R := r) ?_ hbad
  intro z hz
  rw [(hcolors i ω z).1, (hcolors i ω z).2]
  exact commonZeroHeightPair_color_agree_of_mem (hsuccess i ω hi.1) (hcube hz)

/-- Reuse the accepted equation-(4.7) stopped-loss MGF engine unchanged. The
only additional deterministic input is the inclusion of the actual protected
scale-exit event into its loss threshold. -/
theorem measureReal_scaleExit_le_exp_mul_pow_of_condMGF
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r : ℕ}
    {Δ : ℕ → Ω → ℕ} {theta M epsilon ell : ℝ}
    (hsubset : protectedScaleExitEvent v prime success C₀ r
        (protectedHorizon epsilon ell) ⊆
      {ω | ell ≤ ∑ i ∈ Finset.range (protectedHorizon epsilon ell),
        (Δ i ω : ℝ)})
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i + 1)] (fun ω => (Δ i ω : ℝ)))
    (hcond : ∀ i, Equation47M5.HasCondMGFBound (ℱ i) (ℱ.le i)
      (fun ω => (Δ i ω : ℝ)) theta M μ)
    (htheta : 0 < theta) :
    μ.real (protectedScaleExitEvent v prime success C₀ r
      (protectedHorizon epsilon ell)) ≤
      Real.exp (-theta * ell) * M ^ (protectedHorizon epsilon ell) := by
  calc
    _ ≤ μ.real {ω | ell ≤ ∑ i ∈ Finset.range (protectedHorizon epsilon ell),
        (Δ i ω : ℝ)} := measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ Real.exp (-theta * ell) * M ^ (protectedHorizon epsilon ell) :=
      Equation47M5.measureReal_sum_loss_le_exp_mul_pow hΔ hcond ell htheta
        (protectedHorizon epsilon ell)

/-- Literal native whole-arrow finite-power client. The statistical inputs
remain the scale-exit estimate and historywise conditional two-attempt
failure estimate; no regional disagreement or power is assumed. -/
theorem measureReal_protectedArrowSupportDisagreement_le_power
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r : ℕ}
    {state : ℕ → Ω → AdaptiveLoopState v}
    {high low : ℕ → Ω → (ℤ × ℤ → ℤ)}
    {colors : ℕ → Ω → M7.ProperColoring × M7.ProperColoring}
    {rObs t : ℕ} {theta M b epsilon ell K : ℝ}
    (hprime : ∀ i ω, (state i ω).prime = prime i ω)
    (hsuccess : ∀ i ω, success i ω →
      CommonZeroHeightLoop (state i ω) (high i ω) (low i ω))
    (hcolors : ∀ i ω z,
      (colors i ω).1.1 z =
        (((commonZeroHeightPair (state i ω) (high i ω) (low i ω)).1 z : ℤ) :
          ZMod 3) ∧
      (colors i ω).2.1 z =
        (((commonZeroHeightPair (state i ω) (high i ω) (low i ω)).2 z : ℤ) :
          ZMod 3))
    (hB : ∀ j, MeasurableSet[ℱ (2 * j)]
      (protectedNonSuccessEvent v prime success C₀ (r + 1) (2 * j)))
    (hcond : ∀ j, ∀ᵐ ω ∂(μ.restrict
        (protectedNonSuccessEvent v prime success C₀ (r + 1) (2 * j))),
      (condExpKernel (mΩ := mΩ) μ (ℱ (2 * j)) ω).real
        (protectedNonSuccessEvent v prime success C₀ (r + 1) (2 * (j + 1))) ≤ 1 - b)
    (hscaleExit : μ.real (protectedScaleExitEvent v prime success C₀ (r + 1)
        (protectedHorizon epsilon ell)) ≤
      Real.exp (-theta * ell) * M ^ (protectedHorizon epsilon ell))
    (hC : 1 ≤ C₀) (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (htheta : 0 < theta) (hM : 1 ≤ M)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hepsilon : 0 < epsilon) (hepsM : epsilon * Real.log M ≤ theta / 2)
    (hell : 0 ≤ ell)
    (hscale : -Real.log ((rObs : ℝ) / t) / Real.log 2 ≤ ell + K) :
    μ.real (protectedArrowSupportDisagreement success colors v r
      (protectedHorizon epsilon ell)) ≤
      protectedPowerConstant theta b epsilon K *
        ((rObs : ℝ) / t) ^ (protectedPowerAlpha theta b epsilon) := by
  have hnon : μ.real (protectedNonSuccessEvent v prime success C₀ (r + 1)
      (protectedHorizon epsilon ell)) ≤
      (1 - b) ^ ((protectedHorizon epsilon ell) / 2) := by
    apply measureReal_protectedNonSuccess_le_pow_floor_div_two hB hcond
    linarith
  have ht : 0 < t := by omega
  have hrho : 0 < (rObs : ℝ) / t := by positivity
  have hrho1 : (rObs : ℝ) / t ≤ 1 := by
    apply (div_le_one (by exact_mod_cast ht)).mpr
    exact_mod_cast hrt
  apply measureReal_le_protectedPower_of_two_tails
    (A := protectedArrowSupportDisagreement success colors v r
      (protectedHorizon epsilon ell))
    (scaleExit := protectedScaleExitEvent v prime success C₀ (r + 1)
      (protectedHorizon epsilon ell))
    (nonSuccess := protectedNonSuccessEvent v prime success C₀ (r + 1)
      (protectedHorizon epsilon ell))
    (rho := (rObs : ℝ) / t) (theta := theta) (M := M) (b := b)
    (epsilon := epsilon) (ell := ell) (K := K)
    ?_ hscaleExit hnon hrho hrho1 htheta hM hb0 hb1 hepsilon hepsM hell hscale
  intro ω hω
  apply mem_scaleExit_union_nonSuccess_of_not_protectedStop
  intro hstop
  exact not_protectedArrowSupportDisagreement_of_protectedStop
    hprime hsuccess hcolors hstop hC hω

end
end SquareIce.RaySpinka.ProtectedIteration
