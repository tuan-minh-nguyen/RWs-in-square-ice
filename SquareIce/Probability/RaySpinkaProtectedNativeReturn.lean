import SquareIce.Probability.RaySpinkaProtectedProcessInputs
import SquareIce.Probability.RaySpinkaUnconditionedStoppedReturn

set_option warningAsError true

/-!
# Native exact-zero returns and the protected raw stopping time

This module puts the genuine unconditioned stopped-return estimate into the
index-retaining form required by the protected two-attempt recursion. Success
at stage `i` is an actual first-inside zero-mod-six loop at that same index,
with exact integer height zero. It is not survival of the exploration. The
base measure is the complete `interiorUniformLaw`, not a surviving fibre.

The probability statement below is only the raw `protectedTau ≤ n` estimate
(and its non-success complement). It does not assert `protectedTau <
protectedZeta`, identify a full paired coupling, or construct a
`StoppedStepSpec`.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.NativeReturn

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.UnconditionedStoppedReturn
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.Cor43GenuineProbability
open SquareIce.RaySpinka.Cor43SourceGeometry

noncomputable section

local instance nativeReturnPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Index-retaining native return: the first inside zero-mod-six loop is the
actual loop at stage `i`, and its integer height is exactly zero. -/
def NativeExactZeroReturnAt {v : ℤ × ℤ} (B : Finset (ℤ × ℤ))
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (h0 : (0 : ℤ) % 2 = 0) (n i : ℕ)
    (h : InteriorExtension γ a 0) : Prop :=
  ∃ δ, Cor43.firstInsideZeroModSixIndex? B
      (genuineEssentialTrace n (interiorRoot γ a 0 h0 h)) = some i ∧
    (genuineEssentialTrace n (interiorRoot γ a 0 h0 h))[i]? = some δ ∧
      δ.height = 0

/-- The optional domain at stage `i` is read from the genuine trace. A
missing loop remains `none`; no default domain is installed. -/
noncomputable def nativeReturnPrime {v : ℤ × ℤ}
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (h0 : (0 : ℤ) % 2 = 0) (n i : ℕ)
    (h : InteriorExtension γ a 0) : Option (Finset (ℤ × ℤ)) :=
  ((genuineEssentialTrace n (interiorRoot γ a 0 h0 h))[i]?).map
    (fun δ : EssentialLoopDatum (extendedHeight γ h) v => δ.certificate.enclosed)

/-- The aggregate exact-zero event is precisely the existence of a native
return stage before the observation fuel. -/
theorem exists_nativeExactZeroReturnAt_of_hasExactZeroFirstInsideOnInterior
    {v : ℤ × ℤ} {B : Finset (ℤ × ℤ)} {γ : LoopGeometry v}
    {a : (γ.enclosed : Set (ℤ × ℤ))} {h0 : (0 : ℤ) % 2 = 0} {n : ℕ}
    {h : InteriorExtension γ a 0}
    (hh : HasExactZeroFirstInsideOnInterior B γ a h0 n h) :
    ∃ i, i < n ∧ NativeExactZeroReturnAt B γ a h0 n i h := by
  obtain ⟨i, δ, hindex, hget, hzero⟩ := hh
  refine ⟨i, ?_, δ, hindex, hget, hzero⟩
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hget
  have hlen := genuineEssentialTrace_length_le n (interiorRoot γ a 0 h0 h)
  omega

/-- At a genuine return the optional native domain is the selected exact-zero
loop's domain. -/
theorem nativeReturnPrime_eq_some_of_return {v : ℤ × ℤ} {B : Finset (ℤ × ℤ)}
    {γ : LoopGeometry v} {a : (γ.enclosed : Set (ℤ × ℤ))}
    {h0 : (0 : ℤ) % 2 = 0} {n i : ℕ} {h : InteriorExtension γ a 0}
    (hh : NativeExactZeroReturnAt B γ a h0 n i h) :
    ∃ δ : EssentialLoopDatum (extendedHeight γ h) v,
      nativeReturnPrime γ a h0 n i h = some δ.certificate.enclosed ∧
        δ.height = 0 := by
  obtain ⟨δ, hindex, hget, hzero⟩ := hh
  exact ⟨δ, by simp [nativeReturnPrime, hget], hzero⟩

/-- Under the source's absolute-height domination on the current root, a
native exact-zero return supplies the literal common-zero splice on its actual
selected domain. This is a geometric consequence of the return, not a
survival-as-success convention. -/
theorem exists_commonZeroHeightLoop_of_nativeExactZeroReturnAt
    {v : ℤ × ℤ} {B : Finset (ℤ × ℤ)} {γ : LoopGeometry v}
    {a : (γ.enclosed : Set (ℤ × ℤ))} {h0 : (0 : ℤ) % 2 = 0} {n i : ℕ}
    {h : InteriorExtension γ a 0} {low : ℤ × ℤ → ℤ}
    (hh : NativeExactZeroReturnAt B γ a h0 n i h)
    (hdom : ∀ z ∈ γ.enclosed, |low z| ≤ |extendedHeight γ h z|) :
    ∃ δ : EssentialLoopDatum (extendedHeight γ h) v,
      nativeReturnPrime γ a h0 n i h = some δ.certificate.enclosed ∧
      CommonZeroHeightLoop (essentialZeroAdaptiveState δ)
        (extendedHeight γ h) low := by
  obtain ⟨δ, hindex, hget, hzero⟩ := hh
  have hδmem : δ ∈ genuineEssentialTrace n (interiorRoot γ a 0 h0 h) := by
    obtain ⟨hi, hδeq⟩ := List.getElem?_eq_some_iff.mp hget
    exact List.mem_iff_getElem.mpr ⟨i, hi, hδeq⟩
  have hsub : δ.certificate.enclosed ⊆ γ.enclosed :=
    (genuineEssentialTrace_spec n (interiorRoot γ a 0 h0 h)).2.1 δ hδmem
  have hdomCircuit : ∀ z ∈ δ.certificate.circuit,
      |low z| ≤ |extendedHeight γ h z| := by
    intro z hz
    exact hdom z (hsub (δ.certificate.circuit_subset z hz))
  exact ⟨δ, by simp [nativeReturnPrime, hget],
    commonZeroHeightLoop_essentialZero_of_abs_le δ hzero hdomCircuit⟩

/-- The source exact-zero event forces the literal first-return stopping time
to occur by the observation horizon. -/
theorem protectedTau_le_of_hasExactZeroFirstInsideOnInterior
    {v : ℤ × ℤ} {B : Finset (ℤ × ℤ)} {γ : LoopGeometry v}
    {a : (γ.enclosed : Set (ℤ × ℤ))} {h0 : (0 : ℤ) % 2 = 0} {n : ℕ}
    {h : InteriorExtension γ a 0}
    (hh : HasExactZeroFirstInsideOnInterior B γ a h0 n h) :
    protectedTau (NativeExactZeroReturnAt B γ a h0 n) n h ≤ n := by
  obtain ⟨i, hin, hi⟩ := exists_nativeExactZeroReturnAt_of_hasExactZeroFirstInsideOnInterior hh
  exact (firstWithin_le_of_witness (m := n) (j := i) (by omega) hi).trans (by omega)

/-- Conversely, a raw stop by the horizon supplies the exact source return
witness at the first successful index. -/
theorem hasExactZeroFirstInsideOnInterior_of_protectedTau_le
    {v : ℤ × ℤ} {B : Finset (ℤ × ℤ)} {γ : LoopGeometry v}
    {a : (γ.enclosed : Set (ℤ × ℤ))} {h0 : (0 : ℤ) % 2 = 0} {n : ℕ}
    {h : InteriorExtension γ a 0}
    (hh : protectedTau (NativeExactZeroReturnAt B γ a h0 n) n h ≤ n) :
    HasExactZeroFirstInsideOnInterior B γ a h0 n h := by
  obtain ⟨_hle, δ, hindex, hget, hzero⟩ :=
    firstWithin_spec_of_le hh
  exact ⟨protectedTau (NativeExactZeroReturnAt B γ a h0 n) n h,
    δ, hindex, hget, hzero⟩

/-- Exact raw stopping-time semantics of the native return event. -/
theorem protectedTau_le_iff_hasExactZeroFirstInsideOnInterior
    {v : ℤ × ℤ} {B : Finset (ℤ × ℤ)} {γ : LoopGeometry v}
    {a : (γ.enclosed : Set (ℤ × ℤ))} {h0 : (0 : ℤ) % 2 = 0} {n : ℕ}
    (h : InteriorExtension γ a 0) :
    protectedTau (NativeExactZeroReturnAt B γ a h0 n) n h ≤ n ↔
      HasExactZeroFirstInsideOnInterior B γ a h0 n h :=
  ⟨hasExactZeroFirstInsideOnInterior_of_protectedTau_le,
    protectedTau_le_of_hasExactZeroFirstInsideOnInterior⟩

/-- On a genuine protected stop, the first native return occurs before every
scale exit. Under actual absolute-height domination its selected common-zero
circuit encloses the full observation box. -/
theorem protectedStop_nativeExactZero_commonZero_enclosure
    {v : ℤ × ℤ} {B : Finset (ℤ × ℤ)} {γ : LoopGeometry v}
    {a : (γ.enclosed : Set (ℤ × ℤ))} {h0 : (0 : ℤ) % 2 = 0} {n : ℕ}
    {h : InteriorExtension γ a 0} {low : ℤ × ℤ → ℤ} {C₀ r : ℕ}
    (hstop : h ∈ protectedStopEvent v (nativeReturnPrime γ a h0 n)
      (NativeExactZeroReturnAt B γ a h0 n) C₀ r n)
    (hdom : ∀ z ∈ γ.enclosed, |low z| ≤ |extendedHeight γ h z|)
    (hC : 1 ≤ C₀) :
    ∃ i ≤ n, ∃ δ : EssentialLoopDatum (extendedHeight γ h) v,
      NativeExactZeroReturnAt B γ a h0 n i h ∧
      nativeReturnPrime γ a h0 n i h = some δ.certificate.enclosed ∧
      CommonZeroHeightLoop (essentialZeroAdaptiveState δ)
        (extendedHeight γ h) low ∧
      vertexBox v r ⊆ (essentialZeroAdaptiveState δ).unprimed := by
  obtain ⟨i, hin, hi, hscale⟩ := mem_protectedStopEvent_iff.mp hstop
  obtain ⟨δ, hindex, hget, hzero⟩ := hi.1
  have hprime : nativeReturnPrime γ a h0 n i h = some δ.certificate.enclosed := by
    simp [nativeReturnPrime, hget]
  have hg := hscale i (le_refl i)
  rw [hprime] at hg
  obtain ⟨q, hq, hbox⟩ := hg
  have hr : r ≤ 2 ^ q := by
    calc
      r = 1 * r := by omega
      _ ≤ C₀ * r := Nat.mul_le_mul_right r hC
      _ ≤ 2 ^ q := hq
  have hδmem : δ ∈ genuineEssentialTrace n (interiorRoot γ a 0 h0 h) := by
    obtain ⟨hi', hδeq⟩ := List.getElem?_eq_some_iff.mp hget
    exact List.mem_iff_getElem.mpr ⟨i, hi', hδeq⟩
  have hsub : δ.certificate.enclosed ⊆ γ.enclosed :=
    (genuineEssentialTrace_spec n (interiorRoot γ a 0 h0 h)).2.1 δ hδmem
  have hdomCircuit : ∀ z ∈ δ.certificate.circuit,
      |low z| ≤ |extendedHeight γ h z| := by
    intro z hz
    exact hdom z (hsub (δ.certificate.circuit_subset z hz))
  refine ⟨i, hin, δ, ⟨δ, hindex, hget, hzero⟩, hprime,
    commonZeroHeightLoop_essentialZero_of_abs_le δ hzero hdomCircuit, ?_⟩
  exact (vertexBox_subset_vertexBox v hr).trans hbox

/-- The same protected native return gives literal height and modular-colour
agreement throughout the observation box. Both splices use the actual
selected exact-zero circuit; no survival or scale-exit probability is asserted. -/
theorem protectedStop_nativeExactZero_commonZero_observationAgreement
    {v : ℤ × ℤ} {B : Finset (ℤ × ℤ)} {γ : LoopGeometry v}
    {a : (γ.enclosed : Set (ℤ × ℤ))} {h0 : (0 : ℤ) % 2 = 0} {n : ℕ}
    {h : InteriorExtension γ a 0} {low : ℤ × ℤ → ℤ} {C₀ r : ℕ}
    (hstop : h ∈ protectedStopEvent v (nativeReturnPrime γ a h0 n)
      (NativeExactZeroReturnAt B γ a h0 n) C₀ r n)
    (hdom : ∀ z ∈ γ.enclosed, |low z| ≤ |extendedHeight γ h z|)
    (hC : 1 ≤ C₀) :
    ∃ i ≤ n, ∃ δ : EssentialLoopDatum (extendedHeight γ h) v,
      NativeExactZeroReturnAt B γ a h0 n i h ∧
      nativeReturnPrime γ a h0 n i h = some δ.certificate.enclosed ∧
      CommonZeroHeightLoop (essentialZeroAdaptiveState δ)
        (extendedHeight γ h) low ∧
      vertexBox v r ⊆ (essentialZeroAdaptiveState δ).unprimed ∧
      ∀ z ∈ vertexBox v r,
        (commonZeroHeightPair (essentialZeroAdaptiveState δ)
          (extendedHeight γ h) low).1 z =
        (commonZeroHeightPair (essentialZeroAdaptiveState δ)
          (extendedHeight γ h) low).2 z ∧
        (((commonZeroHeightPair (essentialZeroAdaptiveState δ)
          (extendedHeight γ h) low).1 z : ℤ) : ZMod 3) =
        (((commonZeroHeightPair (essentialZeroAdaptiveState δ)
          (extendedHeight γ h) low).2 z : ℤ) : ZMod 3) := by
  obtain ⟨i, hin, δ, hreturn, hprime, hcommon, hbox⟩ :=
    protectedStop_nativeExactZero_commonZero_enclosure hstop hdom hC
  refine ⟨i, hin, δ, hreturn, hprime, hcommon, hbox, ?_⟩
  intro z hz
  have hz' := hbox hz
  exact ⟨commonZeroHeightPair_agree_of_mem hcommon hz',
    commonZeroHeightPair_color_agree_of_mem hcommon hz'⟩

/-- Transport any lower bound for the genuine exact-zero event to the raw
protected return-time event on the same finite native law. -/
theorem probability_native_protectedTau_le_of_exactZero_lower
    {v : ℤ × ℤ} {B : Finset (ℤ × ℤ)} {γ : LoopGeometry v}
    {a : (γ.enclosed : Set (ℤ × ℤ))} {h0 : (0 : ℤ) % 2 = 0} {n : ℕ}
    [Fintype (InteriorExtension γ a 0)]
    (μ : PMF (InteriorExtension γ a 0)) {b : ℝ}
    (hb : b ≤ Coupling.probability μ
      {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h}) :
    b ≤ Coupling.probability μ
      {h | protectedTau (NativeExactZeroReturnAt B γ a h0 n) n h ≤ n} := by
  apply hb.trans
  apply Coupling.probability_mono
  intro h hh
  exact protectedTau_le_of_hasExactZeroFirstInsideOnInterior hh

/-- The raw return-time event and the source exact-zero event have exactly the
same native probability, not merely comparable lower bounds. -/
theorem probability_native_protectedTau_eq_exactZero
    {v : ℤ × ℤ} {B : Finset (ℤ × ℤ)} {γ : LoopGeometry v}
    {a : (γ.enclosed : Set (ℤ × ℤ))} {h0 : (0 : ℤ) % 2 = 0} {n : ℕ}
    [Fintype (InteriorExtension γ a 0)]
    (μ : PMF (InteriorExtension γ a 0)) :
    Coupling.probability μ
        {h | protectedTau (NativeExactZeroReturnAt B γ a h0 n) n h ≤ n} =
      Coupling.probability μ
        {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h} := by
  apply congrArg (Coupling.probability μ)
  ext h
  exact protectedTau_le_iff_hasExactZeroFirstInsideOnInterior h

/-- A raw return-time lower bound controls the exact protected non-success
complement, for any native optional scale process. The scale-exit probability
is deliberately not estimated here. -/
theorem probability_protectedNonSuccess_le_of_native_tau_lower
    {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {v : ℤ × ℤ}
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ)))
    (success : ℕ → Ω → Prop) (C₀ r n : ℕ) {b : ℝ}
    (hb : b ≤ Coupling.probability μ {ω | protectedTau success n ω ≤ n}) :
    Coupling.probability μ
      (protectedNonSuccessEvent v prime success C₀ r n) ≤ 1 - b := by
  let A : Set Ω := {ω | protectedTau success n ω ≤ n}
  have hsub : protectedNonSuccessEvent v prime success C₀ r n ⊆ Aᶜ := by
    intro ω hnon hτ
    exact (Nat.not_lt_of_ge hτ) hnon.1
  have hmono := Coupling.probability_mono hsub (μ := μ)
  have hadd := Coupling.probability_add_compl μ A
  have hnonneg := Coupling.probability_nonneg μ Aᶜ
  change Coupling.probability μ
    (protectedNonSuccessEvent v prime success C₀ r n) ≤ 1 - b
  change b ≤ Coupling.probability μ A at hb
  linarith

end

end SquareIce.RaySpinka.ProtectedIteration.NativeReturn
