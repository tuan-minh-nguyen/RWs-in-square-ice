import SquareIce.Probability.RaySpinkaProtectedFinitePowerClient

set_option warningAsError true

/-!
# Process inputs for the protected iteration

This module supplies the deterministic scale-loss inclusion for the genuine
`Equation47M5.stoppedDyadicLoss`, finite-prefix measurability of protected
histories, and the complement step from the raw two-attempt success event to
the non-success bound consumed by the finite-power theorem.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.ProcessInputs

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration

noncomputable section

variable {Ω : Type*}

/-- The explicit finite-prefix form of protected non-success. In particular,
there is no measurability condition on a `Nat.find` in the proof below. -/
lemma mem_protectedNonSuccessEvent_iff {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r n : ℕ} {ω : Ω} :
    ω ∈ protectedNonSuccessEvent v prime success C₀ r n ↔
      (∀ j ≤ n, ¬ success j ω) ∧
        ∀ j ≤ n, DyadicScaleGate v C₀ r (prime j ω) := by
  constructor
  · intro hω
    have hmτ := hω.1
    have hmζ := hω.2
    constructor
    · intro j hjn hs
      have hlt : j < protectedTau success n ω := by omega
      exact (not_of_lt_firstWithin (p := success) (m := n) (j := j) (ω := ω) hlt) hs
    · intro j hjn
      have hlt : j < protectedZeta v prime C₀ r n ω := by omega
      have hn := not_of_lt_firstWithin
        (p := fun j ω => ¬ DyadicScaleGate v C₀ r (prime j ω))
        (m := n) (j := j) (ω := ω) hlt
      exact of_not_not hn
  · rintro ⟨hns, hg⟩
    constructor
    · apply lt_firstWithin_of_no_witness
      exact hns
    · apply lt_firstWithin_of_no_witness
      intro j hjn hnongate
      exact hnongate (hg j hjn)

/-- Protected non-success is measurable from the actual individual success and
scale-gate events at the same finite history time. -/
lemma measurableSet_protectedNonSuccessEvent {m : MeasurableSpace Ω}
    {v : ℤ × ℤ} {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r n : ℕ}
    (hsuccess : ∀ j ≤ n, MeasurableSet[m] {ω | success j ω})
    (hgate : ∀ j ≤ n, MeasurableSet[m] {ω | DyadicScaleGate v C₀ r (prime j ω)}) :
    MeasurableSet[m] (protectedNonSuccessEvent v prime success C₀ r n) := by
  rw [show protectedNonSuccessEvent v prime success C₀ r n =
      ⋂ j : ℕ, ⋂ (_ : j ≤ n),
        ({ω | success j ω}ᶜ ∩ {ω | DyadicScaleGate v C₀ r (prime j ω)}) by
    ext ω
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq, mem_protectedNonSuccessEvent_iff]
    constructor
    · rintro ⟨hns, hg⟩ j hjn
      exact ⟨hns j hjn, hg j hjn⟩
    · intro h
      exact ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hjn =>
    (hsuccess j hjn).compl.inter (hgate j hjn)

/-- A lower bound on the literal event `tau ≤ n` is exactly the conditional
upper bound on non-success at time `n` required by the two-attempt recursion.
No strengthened `tau < zeta` success event is imposed on the source. -/
theorem protectedNonSuccess_condExpKernel_le_one_sub_of_tau_le
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r n : ℕ} {hist : Set Ω} {b : ℝ}
    (hnext : @MeasurableSet Ω mΩ (protectedNonSuccessEvent v prime success C₀ r n))
    (hstop : ∀ᵐ ω ∂(μ.restrict hist),
      b ≤ (condExpKernel (mΩ := mΩ) μ m ω).real
        {ω' | protectedTau success n ω' ≤ n}) :
    ∀ᵐ ω ∂(μ.restrict hist),
      (condExpKernel (mΩ := mΩ) μ m ω).real
        (protectedNonSuccessEvent v prime success C₀ r n) ≤ 1 - b := by
  filter_upwards [hstop] with ω hω
  have hsub : {ω' | protectedTau success n ω' ≤ n} ⊆
      (protectedNonSuccessEvent v prime success C₀ r n)ᶜ := by
    intro ω' hτ hnon
    exact (Nat.not_lt_of_ge hτ) hnon.1
  have hmono := measureReal_mono hsub
    (measure_ne_top ((condExpKernel (mΩ := mΩ) μ m ω))
      (protectedNonSuccessEvent v prime success C₀ r n)ᶜ)
  have hb : b ≤ (condExpKernel (mΩ := mΩ) μ m ω).real
      (protectedNonSuccessEvent v prime success C₀ r n)ᶜ := hω.trans hmono
  rw [measureReal_compl hnext, probReal_univ] at hb
  linarith

/-- The common MGF constant produced by the accepted stopped two-annulus
estimate. -/
noncomputable def protectedStoppedMGFConstant (C c theta : ℝ) : ℝ :=
  1 + (2 * (2 * C) * Real.exp c) * theta / (c / 4 - theta)

lemma one_le_protectedStoppedMGFConstant {C c theta : ℝ}
    (hC : 1 ≤ C) (htheta : 0 < theta) (htc : theta < c / 4) :
    1 ≤ protectedStoppedMGFConstant C c theta := by
  have hC0 : 0 ≤ C := by linarith
  have hden : 0 < c / 4 - theta := by linarith
  have hfrac : 0 ≤ (2 * (2 * C) * Real.exp c) * theta / (c / 4 - theta) :=
    div_nonneg (by positivity) hden.le
  dsimp [protectedStoppedMGFConstant]
  linarith

/-- **Deterministic scale-exit inclusion.** At the first failed protected gate,
the actual stopped loss already exceeds the initial-to-`C₀*r` scale gap. The
source is initialized by a genuine optional domain enclosing the prescribed
initial dyadic box; no enclosing-exponent bound is separately postulated. -/
theorem protectedScaleExitEvent_subset_sum_stoppedDyadicLoss_nat
    {v : ℤ × ℤ} {prime unprimed : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {h h' : ℕ → Ω → ℤ × ℤ → ℤ}
    {s : ℕ → Ω → ℕ} {C₀ r q₀ L m : ℕ}
    (T : ∀ i ω, Equation47M5.StoppedStepSpec (h i ω) (h' i ω) v
      (prime i ω) (unprimed i ω) (prime (i + 1) ω))
    (hs : ∀ i ω D, prime i ω = some D → enclosedDyadicExponent D v = s i ω)
    (hbox : ∀ i ω D, prime i ω = some D → vertexBox v (2 ^ s i ω) ⊆ D)
    (hinit : ∀ ω, ∃ D, prime 0 ω = some D ∧
      vertexBox v (2 ^ (q₀ + L)) ⊆ D)
    (hthreshold : C₀ * r ≤ 2 ^ q₀) :
    protectedScaleExitEvent v prime success C₀ r m ⊆
      {ω | L ≤ ∑ i ∈ Finset.range m,
        Equation47M5.stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω)} := by
  intro ω hω
  obtain ⟨D₀, hD₀, hbox₀⟩ := hinit ω
  have hS₀ : q₀ + L ≤ enclosedDyadicExponent D₀ v :=
    le_enclosedDyadicExponent hbox₀
  let k := protectedZeta v prime C₀ r m ω
  have hk : k ≤ m ∧ ¬ DyadicScaleGate v C₀ r (prime k ω) :=
    firstWithin_spec_of_le hω.1
  have hkm : k ≤ m := hk.1
  have hbad := hk.2
  have hprefix : L ≤ ∑ i ∈ Finset.range k,
      Equation47M5.stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) := by
    cases hkdom : prime k ω with
    | none =>
        have htel := Equation47M5.stopped_sum_cast_loss_eq_initial_add_one_of_failure
          (D := fun i => prime i ω) (new := fun i => unprimed i ω)
          (h := fun i => h i ω) (h' := fun i => h' i ω)
          (s := fun i => s i ω) (v := v) (m := k)
          (fun i => T i ω) (fun i D hD => hs i ω D hD) hkdom
        rw [hD₀, loopDyadicExponent_some] at htel
        have htelNat : enclosedDyadicExponent D₀ v + 1 =
            ∑ i ∈ Finset.range k,
              Equation47M5.stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) := by
          exact_mod_cast htel
        omega
    | some Dk =>
        rw [hkdom] at hbad
        have hsmall : 2 ^ s k ω < C₀ * r := by
          by_contra hn
          have hgrow : C₀ * r ≤ 2 ^ s k ω := by omega
          exact hbad ⟨s k ω, hgrow, hbox k ω Dk hkdom⟩
        have hsq : s k ω + 1 ≤ q₀ := by
          by_contra hn
          have hqs : q₀ ≤ s k ω := by omega
          have hp : 2 ^ q₀ ≤ 2 ^ s k ω := Nat.pow_le_pow_right (by omega) hqs
          omega
        have htel := Equation47M5.stopped_sum_cast_loss_eq_exponent_sub
          (D := fun i => prime i ω) (new := fun i => unprimed i ω)
          (h := fun i => h i ω) (h' := fun i => h' i ω)
          (s := fun i => s i ω) (v := v) (m := k)
          (fun i => T i ω) (fun i D hD => hs i ω D hD)
        rw [hD₀, hkdom, loopDyadicExponent_some, loopDyadicExponent_some,
          hs k ω Dk hkdom] at htel
        have htelNat : s k ω + ∑ i ∈ Finset.range k,
            Equation47M5.stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) =
              enclosedDyadicExponent D₀ v := by
          have htel' : (s k ω : ℤ) + ∑ i ∈ Finset.range k,
              (Equation47M5.stoppedDyadicLoss (v := v)
                (prime i ω) (prime (i + 1) ω) : ℤ) =
                (enclosedDyadicExponent D₀ v : ℤ) := by
            linarith
          exact_mod_cast htel'
        omega
  exact hprefix.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hkm) (fun i _ _ => Nat.zero_le _))

/-- Real-threshold form used verbatim by the stopped-MGF scale client. -/
theorem protectedScaleExitEvent_subset_sum_stoppedDyadicLoss
    {v : ℤ × ℤ} {prime unprimed : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {h h' : ℕ → Ω → ℤ × ℤ → ℤ}
    {s : ℕ → Ω → ℕ} {C₀ r q₀ L m : ℕ} {ell : ℝ}
    (T : ∀ i ω, Equation47M5.StoppedStepSpec (h i ω) (h' i ω) v
      (prime i ω) (unprimed i ω) (prime (i + 1) ω))
    (hs : ∀ i ω D, prime i ω = some D → enclosedDyadicExponent D v = s i ω)
    (hbox : ∀ i ω D, prime i ω = some D → vertexBox v (2 ^ s i ω) ⊆ D)
    (hinit : ∀ ω, ∃ D, prime 0 ω = some D ∧
      vertexBox v (2 ^ (q₀ + L)) ⊆ D)
    (hthreshold : C₀ * r ≤ 2 ^ q₀) (hell : ell ≤ (L : ℝ)) :
    protectedScaleExitEvent v prime success C₀ r m ⊆
      {ω | ell ≤ ∑ i ∈ Finset.range m,
        (Equation47M5.stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) : ℝ)} := by
  intro ω hω
  have hn := protectedScaleExitEvent_subset_sum_stoppedDyadicLoss_nat
    T hs hbox hinit hthreshold hω
  have hr : (L : ℝ) ≤ ∑ i ∈ Finset.range m,
      (Equation47M5.stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) : ℝ) := by
    exact_mod_cast hn
  exact hell.trans hr

/-- Feed the actual stopped losses and native transition into the accepted
stopped-MGF engine. The two explicit annulus families are precisely the retained
Corollary-4.2 inputs; the deterministic loss inclusion is proved above. -/
theorem measureReal_protectedScaleExit_le_exp_mul_pow_of_annulus
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    {prime unprimed : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {h h' : ℕ → Ω → ℤ × ℤ → ℤ}
    {s : ℕ → Ω → ℕ} {C₀ r q₀ L m : ℕ} {C c theta ell : ℝ}
    (T : ∀ i ω, Equation47M5.StoppedStepSpec (h i ω) (h' i ω) v
      (prime i ω) (unprimed i ω) (prime (i + 1) ω))
    (hs : ∀ i ω D, prime i ω = some D → enclosedDyadicExponent D v = s i ω)
    (hbox : ∀ i ω D, prime i ω = some D → vertexBox v (2 ^ s i ω) ⊆ D)
    (hinit : ∀ ω, ∃ D, prime 0 ω = some D ∧
      vertexBox v (2 ^ (q₀ + L)) ⊆ D)
    (hthreshold : C₀ * r ≤ 2 ^ q₀) (hell : ell ≤ (L : ℝ))
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i + 1)] (fun ω =>
      (Equation47M5.stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) : ℝ)))
    (hC : 1 ≤ C) (hc : 0 < c) (htheta : 0 < theta) (htc : theta < c / 4)
    (hfirst : ∀ i t : ℕ, ∀ᵐ ω ∂(μ.trim (ℱ.le i)),
      (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
        {ω' | ¬ Equation47M5.DyadicSixLoop (h i ω') v (s i ω' - t) (s i ω')} ≤
          C * Real.exp (-c * t))
    (hsecond : ∀ i t : ℕ, ∀ᵐ ω ∂(μ.trim (ℱ.le i)),
      (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
        {ω' | ¬ Equation47M5.DyadicSixLoop (h' i ω') v (s i ω' - 2 * t) (s i ω' - t)} ≤
          C * Real.exp (-c * t)) :
    μ.real (protectedScaleExitEvent v prime success C₀ r m) ≤
      Real.exp (-theta * ell) * protectedStoppedMGFConstant C c theta ^ m := by
  have hcond : ∀ i, Equation47M5.HasCondMGFBound (ℱ i) (ℱ.le i)
      (fun ω => (Equation47M5.stoppedDyadicLoss (v := v)
        (prime i ω) (prime (i + 1) ω) : ℝ)) theta
        (protectedStoppedMGFConstant C c theta) μ := by
    intro i
    exact Equation47M5.hasCondMGFBound_stopped_loss_of_annulus_estimates
      (ℱ.le i) (((hΔ i).mono (ℱ.le (i + 1))).measurable)
      hC hc htheta htc (T i) (hs i) (hbox i) (hfirst i) (hsecond i)
  calc
    μ.real (protectedScaleExitEvent v prime success C₀ r m) ≤
        μ.real {ω | ell ≤ ∑ i ∈ Finset.range m,
          (Equation47M5.stoppedDyadicLoss (v := v)
            (prime i ω) (prime (i + 1) ω) : ℝ)} :=
      measureReal_mono (protectedScaleExitEvent_subset_sum_stoppedDyadicLoss
        T hs hbox hinit hthreshold hell) (measure_ne_top _ _)
    _ ≤ Real.exp (-theta * ell) * protectedStoppedMGFConstant C c theta ^ m :=
      Equation47M5.measureReal_sum_loss_le_exp_mul_pow hΔ hcond ell htheta m

end
end SquareIce.RaySpinka.ProtectedIteration.ProcessInputs
