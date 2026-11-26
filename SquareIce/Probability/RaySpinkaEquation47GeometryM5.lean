import SquareIce.Probability.RaySpinkaEssentialLoops
import Mathlib.Probability.Kernel.Condexp

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Equation47M5

open SquareIce.RaySpinka

noncomputable section

/-- The square annulus `Λ_R(v) \ Λ_r(v)` in the normalization of Ray--Spinka. -/
def vertexAnnulus (v : ℤ × ℤ) (r R : ℕ) : Finset (ℤ × ℤ) :=
  vertexBox v R \ vertexBox v r

/-- A genuine certified level loop of height `0 mod 6` in the dyadic annulus
`A_{2^r,2^R}(v)`.  Its enclosure contains the inner dyadic box and is contained
in the outer one; its circuit itself lies in the annulus. -/
def DyadicSixLoop (h : ℤ × ℤ → ℤ) (v : ℤ × ℤ) (r R : ℕ) : Prop :=
  ∃ γ : CertifiedLevelLoop h v 6,
    vertexBox v (2 ^ r) ⊆ γ.enclosed ∧
    γ.enclosed ⊆ vertexBox v (2 ^ R) ∧
    ∀ z ∈ γ.circuit, z ∈ vertexAnnulus v (2 ^ r) (2 ^ R)

/-- The deterministic alternative behind equation (4.7).  If the old primed
exponent is `s` and the total loss to the new primed domain is at least
`2*t+1`, then `2*t ≤ s`, and at least one of the two source annuli has no
`0 mod 6` loop.  `firstOutermost` and `secondOutermost` are exactly the two
outermost-selection facts used in the paper, not probability assumptions. -/
theorem large_dyadic_loss_or_no_sixLoop
    {h h' : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {oldPrime newPrime new : Finset (ℤ × ℤ)} {s t : ℕ}
    (hnew : new ⊆ oldPrime) (hnewPrime : newPrime ⊆ new)
    (hs : enclosedDyadicExponent oldPrime v = s)
    (firstOutermost : ∀ γ : CertifiedLevelLoop h v 6,
      γ.enclosed ⊆ oldPrime → γ.enclosed ⊆ new)
    (secondOutermost : ∀ γ : CertifiedLevelLoop h' v 6,
      γ.enclosed ⊆ new → γ.enclosed ⊆ newPrime)
    (hlarge : 2 * t + 1 ≤ dyadicRadiusDecrement oldPrime newPrime v) :
    2 * t ≤ s ∧
      (¬ DyadicSixLoop h v (s - t) s ∨
        ¬ DyadicSixLoop h' v (s - 2 * t) (s - t)) := by
  have hle := dyadicRadiusDecrement_le (old := oldPrime) (new := newPrime) v
  rw [hs] at hle
  have hloss : 2 * t + 1 ≤ s := hlarge.trans hle
  have hts : 2 * t ≤ s := by omega
  refine ⟨hts, ?_⟩
  by_cases hfirst : DyadicSixLoop h v (s - t) s
  · right
    intro hsecond
    obtain ⟨γ, hγinner, hγouter, _⟩ := hfirst
    obtain ⟨δ, hδinner, hδouter, _⟩ := hsecond
    have hs0 : s ≠ 0 := by omega
    have hs' := hs
    have hboxOld : vertexBox v (2 ^ s) ⊆ oldPrime := by
      unfold enclosedDyadicExponent at hs'
      exact (Nat.findGreatest_eq_iff.mp hs').2.1 hs0
    have hγnew : γ.enclosed ⊆ new := firstOutermost γ (hγouter.trans hboxOld)
    have hmiddle : vertexBox v (2 ^ (s - t)) ⊆ new := hγinner.trans hγnew
    have hδnewPrime : δ.enclosed ⊆ newPrime :=
      secondOutermost δ (hδouter.trans hmiddle)
    have hlow : s - 2 * t ≤ enclosedDyadicExponent newPrime v :=
      le_enclosedDyadicExponent (hδinner.trans hδnewPrime)
    have hmono : enclosedDyadicExponent newPrime v ≤ s := by
      rw [← hs]
      exact enclosedDyadicExponent_mono (hnewPrime.trans hnew) v
    unfold dyadicRadiusDecrement at hlarge
    rw [hs] at hlarge
    omega
  · exact Or.inl hfirst


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}

/-- Measure-theoretic form of the two-annulus alternative.  `Q` can in particular
be a genuine conditional-exploration kernel evaluated at a history. -/
theorem measureReal_large_dyadic_loss_le [IsFiniteMeasure Q]
    {h h' : Ω → ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {oldPrime newPrime new : Ω → Finset (ℤ × ℤ)} {s : Ω → ℕ} {t : ℕ}
    (hnew : ∀ ω, new ω ⊆ oldPrime ω)
    (hnewPrime : ∀ ω, newPrime ω ⊆ new ω)
    (hs : ∀ ω, enclosedDyadicExponent (oldPrime ω) v = s ω)
    (firstOutermost : ∀ ω (γ : CertifiedLevelLoop (h ω) v 6),
      γ.enclosed ⊆ oldPrime ω → γ.enclosed ⊆ new ω)
    (secondOutermost : ∀ ω (γ : CertifiedLevelLoop (h' ω) v 6),
      γ.enclosed ⊆ new ω → γ.enclosed ⊆ newPrime ω) :
    Q.real {ω | 2 * t + 1 ≤ dyadicRadiusDecrement (oldPrime ω) (newPrime ω) v} ≤
      Q.real {ω | ¬ DyadicSixLoop (h ω) v (s ω - t) (s ω)} +
        Q.real {ω | ¬ DyadicSixLoop (h' ω) v (s ω - 2 * t) (s ω - t)} := by
  have hsub : {ω | 2 * t + 1 ≤ dyadicRadiusDecrement (oldPrime ω) (newPrime ω) v} ⊆
      {ω | ¬ DyadicSixLoop (h ω) v (s ω - t) (s ω)} ∪
        {ω | ¬ DyadicSixLoop (h' ω) v (s ω - 2 * t) (s ω - t)} := by
    intro ω hlarge
    have h := large_dyadic_loss_or_no_sixLoop (hnew ω) (hnewPrime ω) (hs ω)
      (firstOutermost ω) (secondOutermost ω) hlarge
    exact h.2
  calc
    Q.real {ω | 2 * t + 1 ≤ dyadicRadiusDecrement (oldPrime ω) (newPrime ω) v} ≤
        Q.real ({ω | ¬ DyadicSixLoop (h ω) v (s ω - t) (s ω)} ∪
          {ω | ¬ DyadicSixLoop (h' ω) v (s ω - 2 * t) (s ω - t)}) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _

/-- Two uniform conditional annulus estimates give the exact one-step odd-threshold
scale-loss tail used by the source. -/
theorem measureReal_large_dyadic_loss_le_two_mul_exp [IsFiniteMeasure Q]
    {h h' : Ω → ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {oldPrime newPrime new : Ω → Finset (ℤ × ℤ)} {s : Ω → ℕ} {t : ℕ} {C c : ℝ}
    (hnew : ∀ ω, new ω ⊆ oldPrime ω)
    (hnewPrime : ∀ ω, newPrime ω ⊆ new ω)
    (hs : ∀ ω, enclosedDyadicExponent (oldPrime ω) v = s ω)
    (firstOutermost : ∀ ω (γ : CertifiedLevelLoop (h ω) v 6),
      γ.enclosed ⊆ oldPrime ω → γ.enclosed ⊆ new ω)
    (secondOutermost : ∀ ω (γ : CertifiedLevelLoop (h' ω) v 6),
      γ.enclosed ⊆ new ω → γ.enclosed ⊆ newPrime ω)
    (hfirst : Q.real {ω | ¬ DyadicSixLoop (h ω) v (s ω - t) (s ω)} ≤
      C * Real.exp (-c * t))
    (hsecond : Q.real {ω | ¬ DyadicSixLoop (h' ω) v (s ω - 2 * t) (s ω - t)} ≤
      C * Real.exp (-c * t)) :
    Q.real {ω | 2 * t + 1 ≤ dyadicRadiusDecrement (oldPrime ω) (newPrime ω) v} ≤
      2 * C * Real.exp (-c * t) := by
  calc
    _ ≤ _ := measureReal_large_dyadic_loss_le hnew hnewPrime hs firstOutermost secondOutermost
    _ ≤ C * Real.exp (-c * t) + C * Real.exp (-c * t) := add_le_add hfirst hsecond
    _ = 2 * C * Real.exp (-c * t) := by ring


/-- The same one-step bound for the actual regular conditional law given a
sub-`σ`-algebra.  The two hypotheses are precisely the remaining
history-conditioned Corollary 4.2 inputs; the event inclusion and union bound
are proved here for every such conditional law. -/
theorem condExpKernel_large_dyadic_loss_le_two_mul_exp
    [StandardBorelSpace Ω] [IsFiniteMeasure Q]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {h h' : Ω → ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {oldPrime newPrime new : Ω → Finset (ℤ × ℤ)} {s : Ω → ℕ} {t : ℕ} {C c : ℝ}
    (hnew : ∀ ω, new ω ⊆ oldPrime ω)
    (hnewPrime : ∀ ω, newPrime ω ⊆ new ω)
    (hs : ∀ ω, enclosedDyadicExponent (oldPrime ω) v = s ω)
    (firstOutermost : ∀ ω (γ : CertifiedLevelLoop (h ω) v 6),
      γ.enclosed ⊆ oldPrime ω → γ.enclosed ⊆ new ω)
    (secondOutermost : ∀ ω (γ : CertifiedLevelLoop (h' ω) v 6),
      γ.enclosed ⊆ new ω → γ.enclosed ⊆ newPrime ω)
    (hfirst : ∀ᵐ ω ∂(Q.trim hm),
      (condExpKernel (mΩ := mΩ) Q m ω).real {ω' | ¬ DyadicSixLoop (h ω') v (s ω' - t) (s ω')} ≤
        C * Real.exp (-c * t))
    (hsecond : ∀ᵐ ω ∂(Q.trim hm),
      (condExpKernel (mΩ := mΩ) Q m ω).real
          {ω' | ¬ DyadicSixLoop (h' ω') v (s ω' - 2 * t) (s ω' - t)} ≤
        C * Real.exp (-c * t)) :
    ∀ᵐ ω ∂(Q.trim hm),
      (condExpKernel (mΩ := mΩ) Q m ω).real
        {ω' | 2 * t + 1 ≤ dyadicRadiusDecrement (oldPrime ω') (newPrime ω') v} ≤
          2 * C * Real.exp (-c * t) := by
  filter_upwards [hfirst, hsecond] with ω hωfirst hωsecond
  exact measureReal_large_dyadic_loss_le_two_mul_exp hnew hnewPrime hs
    firstOutermost secondOutermost hωfirst hωsecond

end

end SquareIce.RaySpinka.Equation47M5
