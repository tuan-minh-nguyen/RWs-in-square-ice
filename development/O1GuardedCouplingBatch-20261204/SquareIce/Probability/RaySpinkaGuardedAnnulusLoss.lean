import SquareIce.Probability.RaySpinkaEquation47StoppedM5

set_option warningAsError true

/-! Unelaborated development candidate. Correct the live-scale quantifiers
of the two Corollary 4.2 inputs; retain the existing verified loss argument. -/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.Equation47M5
open SquareIce.RaySpinka
noncomputable section
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}

/-- An annulus with identical radii contains no nonempty certified loop. -/
theorem not_DyadicSixLoop_same_radius
    (h : ℤ × ℤ → ℤ) (v : ℤ × ℤ) (s : ℕ) :
    ¬ DyadicSixLoop h v s s := by
  rintro ⟨γ, _, _, hann⟩
  cases hc : γ.circuit with
  | nil => exact γ.circuit_ne hc
  | cons z zs =>
      have hz : z ∈ γ.circuit := by simp [hc]
      have hzann := hann z hz
      simpa [vertexAnnulus] using hzann

/-- For sufficiently large u, the unguarded second-annulus failure is
certain whenever the exponent is bounded above by u. -/
theorem secondAnnulusFailure_eq_univ_of_scale_le
    {h' : Ω → ℤ × ℤ → ℤ} {v : ℤ × ℤ} {s : Ω → ℕ} {u : ℕ}
    (hs : ∀ ω, s ω ≤ u) :
    {ω | ¬ DyadicSixLoop (h' ω) v (s ω - 2 * u) (s ω - u)} = Set.univ := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
  have h₁ : s ω - 2 * u = 0 := Nat.sub_eq_zero_of_le (by have := hs ω; omega)
  have h₂ : s ω - u = 0 := Nat.sub_eq_zero_of_le (hs ω)
  rw [h₁, h₂]
  exact not_DyadicSixLoop_same_radius _ _ _

/-- Explicit obstruction to the old universal unguarded premise at a
bounded finite-volume scale. -/
theorem not_unguarded_secondAnnulus_bound
    [IsProbabilityMeasure Q]
    {h' : Ω → ℤ × ℤ → ℤ} {v : ℤ × ℤ} {s : Ω → ℕ} {u : ℕ}
    {C c : ℝ} (hs : ∀ ω, s ω ≤ u) (hsmall : C * Real.exp (-c * u) < 1) :
    ¬ Q.real {ω | ¬ DyadicSixLoop (h' ω) v (s ω - 2 * u) (s ω - u)} ≤
      C * Real.exp (-c * u) := by
  rw [secondAnnulusFailure_eq_univ_of_scale_le hs, probReal_univ]
  exact not_le.mpr hsmall

theorem measureReal_stopped_large_loss_le_two_mul_exp_guarded [IsFiniteMeasure Q]
    {h h' : Ω → ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {old new newPrime : Ω → Option (Finset (ℤ × ℤ))} {s : Ω → ℕ} {t : ℕ} {C c : ℝ}
    (T : ∀ ω, StoppedStepSpec (h ω) (h' ω) v (old ω) (new ω) (newPrime ω))
    (hs : ∀ ω D, old ω = some D → enclosedDyadicExponent D v = s ω)
    (hbox : ∀ ω D, old ω = some D → vertexBox v (2 ^ s ω) ⊆ D)
    (hfirst : Q.real {ω : Ω | old ω ≠ none ∧ 2 * t ≤ s ω ∧ ¬ DyadicSixLoop (h ω) v (s ω - t) (s ω)} ≤
      C * Real.exp (-c * t))
    (hsecond : Q.real {ω : Ω | old ω ≠ none ∧ 2 * t ≤ s ω ∧ ¬ DyadicSixLoop (h' ω) v (s ω - 2 * t) (s ω - t)} ≤
      C * Real.exp (-c * t)) :
    Q.real {ω : Ω | 2 * t + 1 ≤ stoppedDyadicLoss (v := v) (old ω) (newPrime ω)} ≤
      2 * C * Real.exp (-c * t) := by
  have hsub : {ω : Ω | 2 * t + 1 ≤ stoppedDyadicLoss (v := v) (old ω) (newPrime ω)} ⊆
      {ω : Ω | old ω ≠ none ∧ 2 * t ≤ s ω ∧ ¬ DyadicSixLoop (h ω) v (s ω - t) (s ω)} ∪
        {ω : Ω | old ω ≠ none ∧ 2 * t ≤ s ω ∧ ¬ DyadicSixLoop (h' ω) v (s ω - 2 * t) (s ω - t)} := by
    intro ω hlarge
    change 2 * t + 1 ≤ stoppedDyadicLoss (v := v) (old ω) (newPrime ω) at hlarge
    have hlive : old ω ≠ none := by
      intro hn
      simp [hn, stoppedDyadicLoss] at hlarge
    obtain ⟨hscale, hbad⟩ :=
      stopped_large_dyadic_loss_or_no_sixLoop (T ω) (hs ω) (hbox ω) hlarge
    rcases hbad with hf | hs'
    · exact Or.inl ⟨hlive, hscale, hf⟩
    · exact Or.inr ⟨hlive, hscale, hs'⟩
  calc
    _ ≤ Q.real ({ω : Ω | old ω ≠ none ∧ 2 * t ≤ s ω ∧ ¬ DyadicSixLoop (h ω) v (s ω - t) (s ω)} ∪
        {ω : Ω | old ω ≠ none ∧ 2 * t ≤ s ω ∧ ¬ DyadicSixLoop (h' ω) v (s ω - 2 * t) (s ω - t)}) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ C * Real.exp (-c * t) + C * Real.exp (-c * t) :=
      (measureReal_union_le _ _).trans (add_le_add hfirst hsecond)
    _ = 2 * C * Real.exp (-c * t) := by ring

/-- Conditional Corollary 4.2 annulus inputs give the stopped loss MGF package. -/
theorem hasCondMGFBound_stopped_loss_of_guarded_annulus_estimates
    [StandardBorelSpace Ω] [IsProbabilityMeasure Q]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {h h' : Ω → ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {old new newPrime : Ω → Option (Finset (ℤ × ℤ))} {s : Ω → ℕ} {C c lam : ℝ}
    (hN : Measurable[mΩ] (fun ω =>
      (stoppedDyadicLoss (v := v) (old ω) (newPrime ω) : ℝ)))
    (hC : 1 ≤ C) (hc : 0 < c) (hlam : 0 < lam) (hlc : lam < c / 4)
    (T : ∀ ω, StoppedStepSpec (h ω) (h' ω) v (old ω) (new ω) (newPrime ω))
    (hs : ∀ ω D, old ω = some D → enclosedDyadicExponent D v = s ω)
    (hbox : ∀ ω D, old ω = some D → vertexBox v (2 ^ s ω) ⊆ D)
    (hfirst : ∀ t : ℕ, ∀ᵐ ω ∂(Q.trim hm),
      (condExpKernel (mΩ := mΩ) Q m ω).real
          {ω' : Ω | old ω' ≠ none ∧ 2 * t ≤ s ω' ∧ ¬ DyadicSixLoop (h ω') v (s ω' - t) (s ω')} ≤ C * Real.exp (-c * t))
    (hsecond : ∀ t : ℕ, ∀ᵐ ω ∂(Q.trim hm),
      (condExpKernel (mΩ := mΩ) Q m ω).real
          {ω' : Ω | old ω' ≠ none ∧ 2 * t ≤ s ω' ∧ ¬ DyadicSixLoop (h' ω') v (s ω' - 2 * t) (s ω' - t)} ≤
        C * Real.exp (-c * t)) :
    HasCondMGFBound m hm
      (fun ω => (stoppedDyadicLoss (v := v) (old ω) (newPrime ω) : ℝ)) lam
      (1 + (2 * (2 * C) * Real.exp c) * lam / (c / 4 - lam)) Q := by
  apply hasCondMGFBound_of_nat_odd_threshold hm hN (C := 2 * C) (c := c)
    (by linarith) hc hlam hlc
  rw [ae_all_iff]
  intro t
  filter_upwards [hfirst t, hsecond t] with ω hωfirst hωsecond
  exact measureReal_stopped_large_loss_le_two_mul_exp_guarded T hs hbox hωfirst hωsecond


end
end SquareIce.RaySpinka.Equation47M5
