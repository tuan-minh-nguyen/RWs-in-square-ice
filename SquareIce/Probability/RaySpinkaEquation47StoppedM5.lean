import SquareIce.Probability.RaySpinkaEquation47GeneralDecayM5

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.Equation47M5

open SquareIce.RaySpinka

noncomputable section

/-- Source-strength specification of one stopped exploration transition.
`noFirst` records genuine failure to find the first loop, `noSecond` records
failure after a genuine first loop, and `next` retains both selected domains.
The `stopped` branch is absorbing; it is not a hidden default history. -/
inductive StoppedStepSpec (h h' : ℤ × ℤ → ℤ) (v : ℤ × ℤ) :
    Option (Finset (ℤ × ℤ)) → Option (Finset (ℤ × ℤ)) →
      Option (Finset (ℤ × ℤ)) → Prop where
  | noFirst (old : Finset (ℤ × ℤ))
      (hno : ∀ γ : CertifiedLevelLoop h v 6, γ.enclosed ⊆ old → False) :
      StoppedStepSpec h h' v (some old) none none
  | noSecond (old E : Finset (ℤ × ℤ))
      (hnested : E ⊆ old)
      (first : ∀ γ : CertifiedLevelLoop h v 6,
        γ.enclosed ⊆ old → γ.enclosed ⊆ E)
      (hno : ∀ γ : CertifiedLevelLoop h' v 6, γ.enclosed ⊆ E → False) :
      StoppedStepSpec h h' v (some old) (some E) none
  | next (old E D' : Finset (ℤ × ℤ))
      (hnested : E ⊆ old) (hprime : D' ⊆ E)
      (first : ∀ γ : CertifiedLevelLoop h v 6,
        γ.enclosed ⊆ old → γ.enclosed ⊆ E)
      (second : ∀ γ : CertifiedLevelLoop h' v 6,
        γ.enclosed ⊆ E → γ.enclosed ⊆ D') :
      StoppedStepSpec h h' v (some old) (some E) (some D')
  | stopped : StoppedStepSpec h h' v none none none

/-- Natural loss of primed enclosed exponent, with failure contributing the
remaining exponent plus one and the absorbing state contributing zero. -/
def stoppedDyadicLoss {v : ℤ × ℤ} :
    Option (Finset (ℤ × ℤ)) → Option (Finset (ℤ × ℤ)) → ℕ
  | none, _ => 0
  | some old, some newPrime =>
      dyadicRadiusDecrement old newPrime v
  | some old, none => enclosedDyadicExponent old v + 1

/-- One-step signed decay decomposition for every valid stopped transition. -/
lemma stopped_exponent_sub_eq_cast_loss {h h' : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {old new newPrime : Option (Finset (ℤ × ℤ))} {D D' : Finset (ℤ × ℤ)}
    (hD : old = some D) (hD' : newPrime = some D')
    (_T : StoppedStepSpec h h' v old new newPrime)
    (hs : enclosedDyadicExponent D v = s)
    (hsub : D' ⊆ D) :
    loopDyadicExponent (v := v) old - loopDyadicExponent (v := v) newPrime =
      (dyadicRadiusDecrement D D' v : ℤ) := by
  rw [hD, hD', loopDyadicExponent_some, loopDyadicExponent_some, dyadicRadiusDecrement,
    hs, Nat.cast_sub (show enclosedDyadicExponent D' v ≤ s from
      hs ▸ enclosedDyadicExponent_mono hsub v)]

/-- The signed exponent drop is exactly the natural stopped loss. -/
theorem stopped_exponent_sub_eq_stopped_loss {h h' : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {old new newPrime : Option (Finset (ℤ × ℤ))} {s : ℕ}
    (T : StoppedStepSpec h h' v old new newPrime)
    (hs : ∀ D, old = some D → enclosedDyadicExponent D v = s) :
    loopDyadicExponent (v := v) old - loopDyadicExponent (v := v) newPrime =
      (stoppedDyadicLoss (v := v) old newPrime : ℤ) := by
  cases T with
  | noFirst old hno =>
      simp [stoppedDyadicLoss, loopDyadicExponent, hs old rfl]
  | noSecond old E hnested first hno =>
      simp [stoppedDyadicLoss, loopDyadicExponent, hs old rfl]
  | next old E D' hnested hprime first second =>
      exact stopped_exponent_sub_eq_cast_loss rfl rfl
        (StoppedStepSpec.next old E D' hnested hprime first second) (hs old rfl)
        (hprime.trans hnested)
  | stopped => simp [stoppedDyadicLoss, loopDyadicExponent]


/-- The two-annulus alternative also holds for failed and absorbing stopped
transitions.  The explicit dyadic-box enclosure is retained at exponent zero. -/
theorem stopped_large_dyadic_loss_or_no_sixLoop
    {h h' : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {old new newPrime : Option (Finset (ℤ × ℤ))} {s t : ℕ}
    (T : StoppedStepSpec h h' v old new newPrime)
    (hs : ∀ D, old = some D → enclosedDyadicExponent D v = s)
    (hbox : ∀ D, old = some D → vertexBox v (2 ^ s) ⊆ D)
    (hlarge : 2 * t + 1 ≤ stoppedDyadicLoss (v := v) old newPrime) :
    2 * t ≤ s ∧
      (¬ DyadicSixLoop h v (s - t) s ∨
        ¬ DyadicSixLoop h' v (s - 2 * t) (s - t)) := by
  have hts : 2 * t ≤ s := by
    cases T with
    | noFirst old hno =>
        simp [stoppedDyadicLoss, hs old rfl] at hlarge
        omega
    | noSecond old E hnested first hno =>
        simp [stoppedDyadicLoss, hs old rfl] at hlarge
        omega
    | next old E D' hnested hprime first second =>
        have hle := dyadicRadiusDecrement_le (old := old) (new := D') v
        rw [hs old rfl] at hle
        have hloss : 2 * t + 1 ≤ s := hlarge.trans hle
        omega
    | stopped => simp [stoppedDyadicLoss] at hlarge
  refine ⟨hts, ?_⟩
  cases T with
  | noFirst old hno =>
      left
      intro hloop
      obtain ⟨γ, hγinner, hγouter, _⟩ := hloop
      exact hno γ (hγouter.trans (hbox old rfl))
  | noSecond old E hnested first hno =>
      by_cases hfirstLoop : DyadicSixLoop h v (s - t) s
      · right
        intro hsecondLoop
        obtain ⟨γ, hγinner, hγouter, _⟩ := hfirstLoop
        obtain ⟨δ, hδinner, hδouter, _⟩ := hsecondLoop
        have hγE : γ.enclosed ⊆ E := first γ (hγouter.trans (hbox old rfl))
        have hmiddle : vertexBox v (2 ^ (s - t)) ⊆ E := hγinner.trans hγE
        exact hno δ (hδouter.trans hmiddle)
      · exact Or.inl hfirstLoop
  | next old E D' hnested hprime first second =>
      exact large_dyadic_loss_or_no_sixLoop hnested hprime (hs old rfl)
        first second hlarge |>.2
  | stopped => simp [stoppedDyadicLoss] at hlarge


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}

/-- Measure form of the stopped two-annulus alternative. -/
theorem measureReal_stopped_large_loss_le_two_mul_exp [IsFiniteMeasure Q]
    {h h' : Ω → ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {old new newPrime : Ω → Option (Finset (ℤ × ℤ))} {s : Ω → ℕ} {t : ℕ} {C c : ℝ}
    (T : ∀ ω, StoppedStepSpec (h ω) (h' ω) v (old ω) (new ω) (newPrime ω))
    (hs : ∀ ω D, old ω = some D → enclosedDyadicExponent D v = s ω)
    (hbox : ∀ ω D, old ω = some D → vertexBox v (2 ^ s ω) ⊆ D)
    (hfirst : Q.real {ω : Ω | ¬ DyadicSixLoop (h ω) v (s ω - t) (s ω)} ≤
      C * Real.exp (-c * t))
    (hsecond : Q.real {ω : Ω | ¬ DyadicSixLoop (h' ω) v (s ω - 2 * t) (s ω - t)} ≤
      C * Real.exp (-c * t)) :
    Q.real {ω : Ω | 2 * t + 1 ≤ stoppedDyadicLoss (v := v) (old ω) (newPrime ω)} ≤
      2 * C * Real.exp (-c * t) := by
  have hsub : {ω : Ω | 2 * t + 1 ≤ stoppedDyadicLoss (v := v) (old ω) (newPrime ω)} ⊆
      {ω : Ω | ¬ DyadicSixLoop (h ω) v (s ω - t) (s ω)} ∪
        {ω : Ω | ¬ DyadicSixLoop (h' ω) v (s ω - 2 * t) (s ω - t)} := by
    intro ω hlarge
    exact (stopped_large_dyadic_loss_or_no_sixLoop (T ω) (hs ω) (hbox ω) hlarge).2
  calc
    _ ≤ Q.real ({ω : Ω | ¬ DyadicSixLoop (h ω) v (s ω - t) (s ω)} ∪
        {ω : Ω | ¬ DyadicSixLoop (h' ω) v (s ω - 2 * t) (s ω - t)}) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ C * Real.exp (-c * t) + C * Real.exp (-c * t) :=
      (measureReal_union_le _ _).trans (add_le_add hfirst hsecond)
    _ = 2 * C * Real.exp (-c * t) := by ring

/-- Conditional Corollary 4.2 annulus inputs give the stopped loss MGF package. -/
theorem hasCondMGFBound_stopped_loss_of_annulus_estimates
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
          {ω' : Ω | ¬ DyadicSixLoop (h ω') v (s ω' - t) (s ω')} ≤ C * Real.exp (-c * t))
    (hsecond : ∀ t : ℕ, ∀ᵐ ω ∂(Q.trim hm),
      (condExpKernel (mΩ := mΩ) Q m ω).real
          {ω' : Ω | ¬ DyadicSixLoop (h' ω') v (s ω' - 2 * t) (s ω' - t)} ≤
        C * Real.exp (-c * t)) :
    HasCondMGFBound m hm
      (fun ω => (stoppedDyadicLoss (v := v) (old ω) (newPrime ω) : ℝ)) lam
      (1 + (2 * (2 * C) * Real.exp c) * lam / (c / 4 - lam)) Q := by
  apply hasCondMGFBound_of_nat_odd_threshold hm hN (C := 2 * C) (c := c)
    (by linarith) hc hlam hlc
  rw [ae_all_iff]
  intro t
  filter_upwards [hfirst t, hsecond t] with ω hωfirst hωsecond
  exact measureReal_stopped_large_loss_le_two_mul_exp T hs hbox hωfirst hωsecond

/-- The signed primed exponents telescope to the real stopped loss sum. -/
theorem stopped_sum_cast_loss_eq_exponent_sub
    {D : ℕ → Option (Finset (ℤ × ℤ))} {new : ℕ → Option (Finset (ℤ × ℤ))}
    {h h' : ℕ → ℤ × ℤ → ℤ} {v : ℤ × ℤ} {s : ℕ → ℕ}
    (T : ∀ i, StoppedStepSpec (h i) (h' i) v (D i) (new i) (D (i + 1)))
    (hs : ∀ i E, D i = some E → enclosedDyadicExponent E v = s i) (m : ℕ) :
    loopDyadicExponent (v := v) (D 0) - loopDyadicExponent (v := v) (D m) =
      ∑ i ∈ Finset.range m, (stoppedDyadicLoss (v := v) (D i) (D (i + 1)) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := stopped_exponent_sub_eq_stopped_loss (T m) (hs m)
    calc
      loopDyadicExponent (v := v) (D 0) - loopDyadicExponent (v := v) (D (m + 1)) =
          (loopDyadicExponent (v := v) (D 0) - loopDyadicExponent (v := v) (D m)) +
            (loopDyadicExponent (v := v) (D m) - loopDyadicExponent (v := v) (D (m + 1))) := by
        ring
      _ = (∑ i ∈ Finset.range m,
          (stoppedDyadicLoss (v := v) (D i) (D (i + 1)) : ℤ)) +
          (stoppedDyadicLoss (v := v) (D m) (D (m + 1)) : ℤ) := by rw [ih, hstep]
      _ = ∑ i ∈ Finset.range (m + 1),
          (stoppedDyadicLoss (v := v) (D i) (D (i + 1)) : ℤ) :=
        (Finset.sum_range_succ _ _).symm

/-- At failure, the stopped loss sum is exactly the initial exponent plus one. -/
theorem stopped_sum_cast_loss_eq_initial_add_one_of_failure
    {D : ℕ → Option (Finset (ℤ × ℤ))} {new : ℕ → Option (Finset (ℤ × ℤ))}
    {h h' : ℕ → ℤ × ℤ → ℤ} {v : ℤ × ℤ} {s : ℕ → ℕ} {m : ℕ}
    (T : ∀ i, StoppedStepSpec (h i) (h' i) v (D i) (new i) (D (i + 1)))
    (hs : ∀ i E, D i = some E → enclosedDyadicExponent E v = s i)
    (hfail : D m = none) :
    loopDyadicExponent (v := v) (D 0) + 1 =
      ∑ i ∈ Finset.range m, (stoppedDyadicLoss (v := v) (D i) (D (i + 1)) : ℤ) := by
  have h := stopped_sum_cast_loss_eq_exponent_sub T hs m
  rw [hfail, loopDyadicExponent_none] at h
  linarith

/-- Real-valued form of the failure telescope, matching the probability sum. -/
theorem stopped_real_sum_eq_initial_add_one_of_failure
    {D : ℕ → Option (Finset (ℤ × ℤ))} {new : ℕ → Option (Finset (ℤ × ℤ))}
    {h h' : ℕ → ℤ × ℤ → ℤ} {v : ℤ × ℤ} {s : ℕ → ℕ} {m : ℕ}
    (T : ∀ i, StoppedStepSpec (h i) (h' i) v (D i) (new i) (D (i + 1)))
    (hs : ∀ i E, D i = some E → enclosedDyadicExponent E v = s i)
    (hfail : D m = none) :
    (loopDyadicExponent (v := v) (D 0) : ℝ) + 1 =
      ∑ i ∈ Finset.range m, (stoppedDyadicLoss (v := v) (D i) (D (i + 1)) : ℝ) := by
  have h := stopped_sum_cast_loss_eq_initial_add_one_of_failure T hs hfail
  exact_mod_cast h


/-- General stopped failure estimate behind equation (4.7).  The only
probabilistic inputs are the two history-conditioned annulus families; the
absorbing/failure arithmetic and the stochastic iteration are proved here. -/
theorem measureReal_stopped_failure_le_exp_of_annulus_estimates
    [StandardBorelSpace Ω] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℕ mΩ} {h h' : ℕ → Ω → ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {prime unprimed : ℕ → Ω → Option (Finset (ℤ × ℤ))} {s : ℕ → Ω → ℕ}
    {C c lam q r : ℝ} {m : ℕ}
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i + 1)] (fun ω =>
      (stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) : ℝ)))
    (hC : 1 ≤ C) (hc : 0 < c) (hlam : 0 < lam) (hlc : lam < c / 4)
    (T : ∀ i ω, StoppedStepSpec (h i ω) (h' i ω) v
      (prime i ω) (unprimed i ω) (prime (i + 1) ω))
    (hs : ∀ i ω D, prime i ω = some D → enclosedDyadicExponent D v = s i ω)
    (hbox : ∀ i ω D, prime i ω = some D → vertexBox v (2 ^ s i ω) ⊆ D)
    (hfirst : ∀ i t : ℕ, ∀ᵐ ω ∂(Q.trim (ℱ.le i)),
      (condExpKernel (mΩ := mΩ) Q (ℱ i) ω).real
          {ω' : Ω | ¬ DyadicSixLoop (h i ω') v (s i ω' - t) (s i ω')} ≤
        C * Real.exp (-c * t))
    (hsecond : ∀ i t : ℕ, ∀ᵐ ω ∂(Q.trim (ℱ.le i)),
      (condExpKernel (mΩ := mΩ) Q (ℱ i) ω).real
          {ω' : Ω | ¬ DyadicSixLoop (h' i ω') v (s i ω' - 2 * t) (s i ω' - t)} ≤
        C * Real.exp (-c * t))
    (hm : (m : ℝ) ≤ q * r)
    (hr : ∀ ω, r ≤ (loopDyadicExponent (v := v) (prime 0 ω) : ℝ) + 1) :
    Q.real {ω | prime m ω = none} ≤
      Real.exp (-(lam - q * Real.log
        (1 + (2 * (2 * C) * Real.exp c) * lam / (c / 4 - lam))) * r) := by
  let K : ℝ := 1 + (2 * (2 * C) * Real.exp c) * lam / (c / 4 - lam)
  have hcond : ∀ i, HasCondMGFBound (ℱ i) (ℱ.le i)
      (fun ω => (stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) : ℝ))
      lam K Q := by
    intro i
    exact hasCondMGFBound_stopped_loss_of_annulus_estimates (ℱ.le i)
      (((hΔ i).mono (ℱ.le (i + 1))).measurable) hC hc hlam hlc
      (T i) (hs i) (hbox i) (hfirst i) (hsecond i)
  have hden : 0 < c / 4 - lam := by linarith
  have hnum : 0 ≤ (2 * (2 * C) * Real.exp c) * lam := by positivity
  have hfrac : 0 ≤ (2 * (2 * C) * Real.exp c) * lam / (c / 4 - lam) :=
    div_nonneg hnum hden.le
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have htail := measureReal_sum_loss_le_exp_of_nat_le hΔ hcond hK hlam hm
  have hsub : {ω | prime m ω = none} ⊆
      {ω | r ≤ ∑ i ∈ Finset.range m,
        (stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) : ℝ)} := by
    intro ω hfail
    have ht := stopped_real_sum_eq_initial_add_one_of_failure
      (D := fun i => prime i ω) (new := fun i => unprimed i ω)
      (h := fun i => h i ω) (h' := fun i => h' i ω) (s := fun i => s i ω)
      (fun i => T i ω) (fun i D hD => hs i ω D hD) hfail
    exact (hr ω).trans_eq ht
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans htail

end

end SquareIce.RaySpinka.Equation47M5
