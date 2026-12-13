import SquareIce.RaySpinka.Iteration.ProtectedEventCore
import SquareIce.RaySpinka.Estimates.Cor43SourceGeometry
import SquareIce.RaySpinka.Iteration.ProtectedWholeBoxGeometry

set_option warningAsError true

/-!
# The protected `tau < zeta` event on actual optional domains

The fixed-horizon stopping times in this module return `m + 1` when the
requested event does not occur by `m`. Consequently the event
`protectedTau ≤ m ∧ protectedTau < protectedZeta` is exactly the manuscript's
fixed-horizon `tau ≤ m, tau < zeta`, with no value assigned to a missing loop.
The main geometric theorem inserts the selected common circuit into the actual
`CommonZeroHeightLoop` splice and gets the complete protected observation box.
-/

open scoped BigOperators ENNReal

namespace SquareIce.RaySpinka.ProtectedIteration

section

open SquareIce.RaySpinka SquareIce.RaySpinka.Cor43SourceGeometry

variable {v : ℤ × ℤ}

/-- At an existing return-index domain, the optional protected gate is exactly
the existential scale supplied by `ReturnDyadicGate`. -/
lemma dyadicScaleGate_returnDyadicGate {C₀ r : ℕ}
    {B : Finset (ℤ × ℤ)} {j : ℕ} {hist : EssentialHistory B}
    {D : Finset (ℤ × ℤ)}
    (hD : hist.domains[zeroHeightWalkLength j - 1]? = some D)
    (hgate : ReturnDyadicGate v C₀ r j hist) :
    DyadicScaleGate v C₀ r (hist.domains[zeroHeightWalkLength j - 1]?) := by
  rw [hD]
  exact hgate D hD

lemma returnDyadicGate_of_dyadicScaleGate {C₀ r : ℕ}
    {B : Finset (ℤ × ℤ)} {j : ℕ} {hist : EssentialHistory B}
    (hgate : DyadicScaleGate v C₀ r (hist.domains[zeroHeightWalkLength j - 1]?)) :
    ReturnDyadicGate v C₀ r j hist := by
  intro D hD
  rw [hD] at hgate
  exact hgate

end

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.WholeRegionCovariance

noncomputable section

local instance protectedStopGeometryDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {Ω : Type*}

/-- On the protected stop, the successful common-zero circuit encloses the
whole radius-`r` observation box. Crucially the gate is evaluated at that
same successful index. -/
theorem protectedStop_commonZero_enclosure {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r m : ℕ}
    {state : ℕ → Ω → AdaptiveLoopState v}
    {high low : ℕ → Ω → (ℤ × ℤ → ℤ)}
    (hprime : ∀ i ω, (state i ω).prime = prime i ω)
    (hsuccess : ∀ i ω, success i ω →
      CommonZeroHeightLoop (state i ω) (high i ω) (low i ω))
    {ω : Ω} (hstop : ω ∈ protectedStopEvent v prime success C₀ r m)
    (hC : 1 ≤ C₀) :
    ∃ i ≤ m, CommonZeroHeightLoop (state i ω) (high i ω) (low i ω) ∧
      vertexBox v r ⊆ (state i ω).unprimed := by
  obtain ⟨i, him, hi, hscale⟩ := mem_protectedStopEvent_iff.mp hstop
  have hcommon := hsuccess i ω hi.1
  have hg := hscale i (le_refl i)
  rw [← hprime i ω] at hg
  obtain ⟨C, hCne, _houter, hstatePrime, hunprimed, _hs, _hzero⟩ := hcommon
  rw [hstatePrime] at hg
  obtain ⟨q, hq, hbox⟩ := hg
  have hr : r ≤ 2 ^ q := by
    calc
      r = 1 * r := by omega
      _ ≤ C₀ * r := Nat.mul_le_mul_right r hC
      _ ≤ 2 ^ q := hq
  refine ⟨i, him, hsuccess i ω hi.1, ?_⟩
  rw [hunprimed]
  exact (vertexBox_subset_vertexBox v hr).trans hbox

/-- The selected circuit gives height and modular-colour agreement at every
point of its complete protected observation region. -/
theorem protectedStop_commonZero_observationAgreement {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r m : ℕ}
    {state : ℕ → Ω → AdaptiveLoopState v}
    {high low : ℕ → Ω → (ℤ × ℤ → ℤ)}
    (hprime : ∀ i ω, (state i ω).prime = prime i ω)
    (hsuccess : ∀ i ω, success i ω →
      CommonZeroHeightLoop (state i ω) (high i ω) (low i ω))
    {ω : Ω} (hstop : ω ∈ protectedStopEvent v prime success C₀ r m)
    (hC : 1 ≤ C₀) :
    ∃ i ≤ m, CommonZeroHeightLoop (state i ω) (high i ω) (low i ω) ∧
      vertexBox v r ⊆ (state i ω).unprimed ∧
      ∀ z ∈ vertexBox v r,
        (commonZeroHeightPair (state i ω) (high i ω) (low i ω)).1 z =
          (commonZeroHeightPair (state i ω) (high i ω) (low i ω)).2 z ∧
        (((commonZeroHeightPair (state i ω) (high i ω) (low i ω)).1 z : ℤ) :
            ZMod 3) =
          (((commonZeroHeightPair (state i ω) (high i ω) (low i ω)).2 z : ℤ) :
            ZMod 3) := by
  obtain ⟨i, him, hcommon, hbox⟩ :=
    protectedStop_commonZero_enclosure hprime hsuccess hstop hC
  refine ⟨i, him, hcommon, hbox, fun z hz => ?_⟩
  have hz' := hbox hz
  exact ⟨commonZeroHeightPair_agree_of_mem hcommon hz',
    commonZeroHeightPair_color_agree_of_mem hcommon hz'⟩

end
end SquareIce.RaySpinka.ProtectedIteration
