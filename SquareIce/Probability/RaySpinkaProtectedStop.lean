import SquareIce.Probability.RaySpinkaProtectedWholeBoxGeometry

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

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.WholeRegionCovariance

noncomputable section

local instance protectedStopPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {Ω : Type*}

/-- `i` is the first success, not an arbitrary later successful state. -/
def FirstSuccessAt (success : ℕ → Ω → Prop) (i : ℕ) (ω : Ω) : Prop :=
  success i ω ∧ ∀ j < i, ¬ success j ω

/-- First occurrence by the horizon, with the honest failure value `m + 1`. -/
noncomputable def firstWithin (p : ℕ → Ω → Prop) (m : ℕ) (ω : Ω) : ℕ :=
  if h : ∃ i, i ≤ m ∧ p i ω then Nat.find h else m + 1

lemma firstWithin_eq_of_first {p : ℕ → Ω → Prop} {m i : ℕ} {ω : Ω}
    (him : i ≤ m) (hi : p i ω) (hmin : ∀ j < i, ¬ p j ω) :
    firstWithin p m ω = i := by
  classical
  let hex : ∃ j, j ≤ m ∧ p j ω := ⟨i, him, hi⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ i := Nat.find_le ⟨him, hi⟩
  have hge : i ≤ Nat.find hex := by
    by_contra h
    have hlt : Nat.find hex < i := by omega
    exact hmin _ hlt hspec.2
  have heq : Nat.find hex = i := Nat.le_antisymm hle hge
  simp only [firstWithin, dif_pos hex]
  exact heq

lemma firstWithin_spec_of_le {p : ℕ → Ω → Prop} {m : ℕ} {ω : Ω}
    (h : firstWithin p m ω ≤ m) :
    firstWithin p m ω ≤ m ∧ p (firstWithin p m ω) ω := by
  classical
  by_cases hex : ∃ i, i ≤ m ∧ p i ω
  · simp only [firstWithin, dif_pos hex]
    exact Nat.find_spec hex
  · simp [firstWithin, hex] at h

lemma not_of_lt_firstWithin {p : ℕ → Ω → Prop} {m j : ℕ} {ω : Ω}
    (hj : j < firstWithin p m ω) : ¬ p j ω := by
  classical
  by_cases hex : ∃ i, i ≤ m ∧ p i ω
  · simp only [firstWithin, dif_pos hex] at hj
    have hm := (Nat.find_spec hex).1
    intro hp
    exact Nat.find_min hex hj ⟨by omega, hp⟩
  · simp only [firstWithin, dif_neg hex] at hj
    intro hp
    exact hex ⟨j, by omega, hp⟩

lemma firstWithin_le_of_witness {p : ℕ → Ω → Prop} {m j : ℕ} {ω : Ω}
    (hjm : j ≤ m) (hp : p j ω) : firstWithin p m ω ≤ j := by
  classical
  let hex : ∃ i, i ≤ m ∧ p i ω := ⟨j, hjm, hp⟩
  simp only [firstWithin, dif_pos hex]
  exact Nat.find_le ⟨hjm, hp⟩

/-- First successful common-circuit stop. -/
noncomputable def protectedTau
    (success : ℕ → Ω → Prop) (m : ℕ) (ω : Ω) : ℕ :=
  firstWithin success m ω

/-- First protected-scale exit at the same horizon. -/
noncomputable def protectedZeta (v : ℤ × ℤ)
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ))) (C₀ r m : ℕ) (ω : Ω) : ℕ :=
  firstWithin (fun j ω => ¬ DyadicScaleGate v C₀ r (prime j ω)) m ω

/-- Literal fixed-horizon protected stop `tau ≤ m` and `tau < zeta`. -/
def protectedStopEvent (v : ℤ × ℤ)
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ)))
    (success : ℕ → Ω → Prop) (C₀ r m : ℕ) : Set Ω :=
  {ω | protectedTau success m ω ≤ m ∧
    protectedTau success m ω < protectedZeta v prime C₀ r m ω}

/-- The prefix of the scale process which has not exited by `i`. -/
def ProtectedScalePrefix (v : ℤ × ℤ)
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ))) (C₀ r i : ℕ) (ω : Ω) : Prop :=
  ∀ j ≤ i, DyadicScaleGate v C₀ r (prime j ω)

/-- The stopping-time event is extensionally a first protected success. -/
lemma mem_protectedStopEvent_iff {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r m : ℕ} {ω : Ω} :
    ω ∈ protectedStopEvent v prime success C₀ r m ↔
      ∃ i ≤ m, FirstSuccessAt success i ω ∧
        ProtectedScalePrefix v prime C₀ r i ω := by
  constructor
  · rintro ⟨htm, htz⟩
    let i := protectedTau success m ω
    have hspec : i ≤ m ∧ success i ω := firstWithin_spec_of_le htm
    refine ⟨i, hspec.1, ⟨hspec.2, fun j hj => not_of_lt_firstWithin hj⟩, ?_⟩
    intro j hji
    by_contra hgate
    have hzle : protectedZeta v prime C₀ r m ω ≤ j := by
      apply firstWithin_le_of_witness (m := m) (j := j) (by omega)
      exact hgate
    omega
  · rintro ⟨i, him, ⟨hi, hmin⟩, hscale⟩
    have ht : protectedTau success m ω = i :=
      firstWithin_eq_of_first him hi hmin
    constructor
    · omega
    · rw [ht]
      by_contra hn
      have hzle : protectedZeta v prime C₀ r m ω ≤ i := by omega
      have hzspec : protectedZeta v prime C₀ r m ω ≤ m ∧
          ¬ DyadicScaleGate v C₀ r
            (prime (protectedZeta v prime C₀ r m ω) ω) :=
        firstWithin_spec_of_le (hzle.trans him)
      exact hzspec.2 (hscale _ hzle)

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
