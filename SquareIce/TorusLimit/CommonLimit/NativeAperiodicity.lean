import SquareIce.TorusLimit.CommonLimit.PeriodicColoringEntropy

/-!
# Absence of nonzero translation periods for the square-ice law

An arrow period adds a constant to the normalized height under translation.
Three such translations therefore fix the proper colouring modulo three.
-/

open scoped ENNReal
open MeasureTheory Set
open SquareIce Environment

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy

private lemma nativeColorTranslate_three_nsmul_eq_of_translate_eq
    (p : Environment × ZMod 3) {z : Lattice} (h : translate z p.1 = p.1) :
    nativeColorTranslate ((3 : ℕ) • z) (shiftedIceColoring p) = shiftedIceColoring p := by
  have hadd (x : Lattice) :
      normalizedHeight p.1 (x + z) =
        normalizedHeight p.1 x + normalizedHeight p.1 z := by
    have hh := congrFun (SquareIce.normalizedHeight_translate p.1 z) x
    rw [h] at hh
    omega
  apply Subtype.ext
  funext x
  change (normalizedHeight p.1 (x + (3 : ℕ) • z) : ZMod 3) + p.2 =
    (normalizedHeight p.1 x : ZMod 3) + p.2
  rw [show x + (3 : ℕ) • z = x + z + z + z by rw [three_nsmul]; abel]
  rw [hadd (x + z + z), hadd (x + z), hadd x]
  push_cast
  have hthree : (3 : ZMod 3) * (normalizedHeight p.1 z : ZMod 3) = 0 := by
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
  linear_combination hthree

private lemma three_nsmul_ne_zero {z : Lattice} (hz : z ≠ 0) :
    (3 : ℕ) • z ≠ 0 := by
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (3 : ℕ) • z.1 = 0 at h₁
  change (3 : ℕ) • z.2 = 0 at h₂
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h₁ h₂
  have hz₁ : z.1 = 0 := by omega
  have hz₂ : z.2 = 0 := by omega
  exact hz (Prod.ext hz₁ hz₂)

/-- Every nonzero translation fixes a null set under a native law whose
independently shifted colouring law has maximal entropy. -/
theorem measure_fixedEnvironments_eq_zero_of_isMaxEntropyColoringLaw
    {π : ProbabilityMeasure Environment}
    (hπ : IsMaxEntropyColoringLaw boxTopologicalEntropy (shiftedColoringLaw π))
    {z : Lattice} (hz : z ≠ 0) :
    (π : Measure Environment) {ω | translate z ω = ω} = 0 := by
  let S : Set Environment := {ω | translate z ω = ω}
  let T : Set ProperColoring := {c | nativeColorTranslate ((3 : ℕ) • z) c = c}
  have hs : MeasurableSet S :=
    (isClosed_eq (EnvironmentCompact.continuous_translate z) continuous_id).measurableSet
  have ht : MeasurableSet T :=
    (isClosed_eq (continuous_nativeColorTranslate _) continuous_id).measurableSet
  have ht₀ := measure_fixedColorings_eq_zero_of_isMaxEntropyColoringLaw hπ (three_nsmul_ne_zero hz)
  change (Measure.map shiftedIceColoring
    ((π : Measure Environment).prod uniformShiftMeasure)) T = 0 at ht₀
  rw [Measure.map_apply measurable_shiftedIceColoring ht] at ht₀
  have hf : MeasurePreserving Prod.fst
      ((π : Measure Environment).prod uniformShiftMeasure) (π : Measure Environment) :=
    measurePreserving_fst
  have hsub : Prod.fst ⁻¹' S ⊆ shiftedIceColoring ⁻¹' T := by
    intro p hp
    exact nativeColorTranslate_three_nsmul_eq_of_translate_eq p hp
  change (π : Measure Environment) S = 0
  rw [← hf.measure_preimage hs.nullMeasurableSet]
  exact measure_mono_null hsub ht₀

/-- Absence of nonzero translation periods for almost every native
environment. -/
theorem ae_no_translation_period_of_shifted_maxEntropy {π : ProbabilityMeasure Environment}
    (hπ : IsMaxEntropyColoringLaw boxTopologicalEntropy (shiftedColoringLaw π)) :
    ∀ᵐ ω ∂(π : Measure Environment), ∀ z : Lattice, z ≠ 0 → translate z ω ≠ ω := by
  rw [ae_all_iff]
  intro z
  by_cases hz : z = 0
  · simp [hz]
  · have hae : ∀ᵐ ω ∂(π : Measure Environment), translate z ω ≠ ω := by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using measure_fixedEnvironments_eq_zero_of_isMaxEntropyColoringLaw hπ hz
    exact hae.mono (fun _ h _ => h)

end SquareIce.TorusLimit.M7
