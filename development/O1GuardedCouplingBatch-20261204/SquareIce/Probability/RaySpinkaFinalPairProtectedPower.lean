import SquareIce.Probability.RaySpinkaProtectedFinitePowerClient

set_option warningAsError true

/-! Unelaborated candidate. The final pair of proper colorings is sampled
once. On a successful source iteration the pair agrees on that common
domain. No time-indexed global splices or per-vertex union bounds are needed. -/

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

theorem measureReal_finalArrowSupportDisagreement_le_protectedPower
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r : ℕ}
    {colors : Ω → M7.ProperColoring × M7.ProperColoring}
    {rObs t : ℕ} {theta M b epsilon ell K : ℝ}
    (hcommon : ∀ i ω D, success i ω → prime i ω = some D →
      ∀ z ∈ D, (colors ω).1.1 z = (colors ω).2.1 z)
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
    μ.real ({ω | colors ω ∈ finiteColoringDisagreement
      ((arrowObservationBox v r).biUnion arrowColorSupport)}) ≤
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
    (A := {ω | colors ω ∈ finiteColoringDisagreement
      ((arrowObservationBox v r).biUnion arrowColorSupport)})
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
  obtain ⟨i, _him, hi, hscale⟩ := mem_protectedStopEvent_iff.mp hstop
  have hg := hscale i (le_refl i)
  cases hD : prime i ω with
  | none =>
      rw [hD] at hg
      exact hg
  | some D =>
      rw [hD] at hg
      obtain ⟨q, hq, hbox⟩ := hg
      have hr : r + 1 ≤ 2 ^ q := by
        calc
          r + 1 = 1 * (r + 1) := by omega
          _ ≤ C₀ * (r + 1) := Nat.mul_le_mul_right (r + 1) hC
          _ ≤ 2 ^ q := hq
      have hcube : colorCube v (r + 1) ⊆ D := by
        rw [← vertexBox_eq_colorCube]
        exact (vertexBox_subset_vertexBox v hr).trans hbox
      apply not_finiteColoringDisagreement_biUnion_of_eq_on_colorCube_succ
        (c := (colors ω).1) (c' := (colors ω).2) (z := v) (R := r) ?_ hω
      intro z hz
      exact hcommon i ω D hi.1 hD z (hcube hz)


end
end SquareIce.RaySpinka.ProtectedIteration
