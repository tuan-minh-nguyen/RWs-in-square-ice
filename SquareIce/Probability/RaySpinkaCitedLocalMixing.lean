import SquareIce.Probability.RaySpinkaSourceDiamonds

/-! # From finite exploration to the whole-box estimate

We follow Ray–Spinka, §4.2, equations (4.7) and (4.8). We assume the
finite exploration, exterior independence and two conditional estimates.
We prove the power bound on disagreement and pass to the full-plane law
whenever the larger diamond laws converge. -/

set_option autoImplicit false
set_option warningAsError true

open scoped ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open SquareIce InfiniteVolume TorusLimit TorusLimit.M7
open FiniteHeight FiniteNativeLawBridge WholeInteriorLimit
open ProtectedIteration.ProcessInputs

noncomputable section

/-- The finite source experiment on the two constant-even-boundary diamonds.
The filtration is on the exploration history, which carries the retained
domains and the first common-interior success. -/
structure RaySpinkaExploration (t n N C₀ : ℕ) (C c b : ℝ) where
  law : PMF (Fin N)
  large : Fin N → Coloring (squareLatticeModel (largeSourceDomain t n) 0 1)
  small : Fin N → Coloring (squareLatticeModel (smallSourceDomain t) 0 1)
  large_marginal : law.map large = squareLatticeUniformLaw (largeSourceDomain t n)
    (by decide : (0 : ZMod 3) ≠ 1)
  small_marginal : law.map small = squareLatticeUniformLaw (smallSourceDomain t)
    (by decide : (0 : ZMod 3) ≠ 1)
  exterior_independence :
    ∀ (f : (↥((↑(largeSourceDomain t n) : Set Lattice) \
          ↑(smallSourceDomain t)) → ZMod 3) → ℝ)
      (g : Coloring (squareLatticeModel (smallSourceDomain t) 0 1) → ℝ),
      Coupling.expect law (fun ω => f (fun z =>
        extendColor (largeSourceDomain t n) (large ω) z.1) * g (small ω)) =
      Coupling.expect law (fun ω => f (fun z =>
        extendColor (largeSourceDomain t n) (large ω) z.1)) *
      Coupling.expect law (fun ω => g (small ω))
  history : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))
  retained : ℕ → Fin N → Option (Finset Lattice)
  success : ℕ → Fin N → Prop
  initial : ∀ ω, retained 0 ω = some (smallSourceDomain t)
  nested : ∀ i ω D, retained (i + 1) ω = some D →
    ∃ E, retained i ω = some E ∧ D ⊆ E
  retained_measurable : ∀ (i : ℕ) (A : Set (Option (Finset Lattice))),
    MeasurableSet[history i] (retained i ⁻¹' A)
  success_measurable : ∀ i, MeasurableSet[history i] {ω | success i ω}
  common_interior : ∀ i ω D, success i ω → retained i ω = some D →
    ∀ z ∈ D, extendColor (largeSourceDomain t n) (large ω) z =
      extendColor (smallSourceDomain t) (small ω) z
  loss_bound : ∀ i, ∀ᵐ ω ∂(law.toMeasure.trim (history.le i)), ∀ u : ℕ,
    (condExpKernel law.toMeasure (history i) ω).real
      {ω' | 2 * u + 1 ≤ sourceLoss 0 retained i ω'} ≤ C * Real.exp (-c * u)
  success_bound : ∀ j, ∀ᵐ ω ∂(law.toMeasure.restrict
      (protectedNonSuccessEvent 0 retained success C₀ 1 (2 * j))),
    b ≤ (condExpKernel law.toMeasure (history (2 * j)) ω).real
      {ω' | protectedTau success (2 * (j + 1)) ω' ≤ 2 * (j + 1)}

private theorem RaySpinkaExploration.box_disagreement_le
    {t n N C₀ : ℕ} {C c b θ ε : ℝ} (P : RaySpinkaExploration t n N C₀ C c b)
    {r : ℕ} (hr : 1 ≤ r) (ht : 128 * (C₀ * r) ≤ t) (hC₀ : 1 ≤ C₀)
    (hC : 1 ≤ C) (hc : 0 < c) (hθ : 0 < θ) (hθc : θ < c / 4)
    (hb : 0 < b) (hb₁ : b < 1) (hε : 0 < ε)
    (hεM : ε * Real.log (1 + (2 * C * Real.exp c) * θ / (c / 4 - θ)) ≤ θ / 2) :
    P.law.toMeasure.real {ω |
      (extendColor (largeSourceDomain t n) (P.large ω),
        extendColor (smallSourceDomain t) (P.small ω)) ∈
        interiorDisagreement (vertexBox 0 r)} ≤
      protectedPowerConstant θ b ε (Real.log (128 * (C₀ : ℝ)) / Real.log 2) *
        ((r : ℝ) / t) ^ protectedPowerAlpha θ b ε := by
  obtain ⟨k, L, hk, hbox, htL⟩ := exists_smallSourceDomain_initial_scale C₀ r t hC₀ hr ht
  have hrt : r ≤ t := by
    calc
      r ≤ C₀ * r := by simpa only [one_mul] using Nat.mul_le_mul_right r hC₀
      _ ≤ 128 * (C₀ * r) := by omega
      _ ≤ t := ht
  have ht₁ : 1 ≤ t := hr.trans hrt
  have hm (i : ℕ) (ω : Fin N) : sourceScale 0 (P.retained (i + 1) ω) ≤
      sourceScale 0 (P.retained i ω) := by
    cases hD : P.retained (i + 1) ω with
    | none => simp [sourceScale]
    | some D =>
      obtain ⟨E, hE, hDE⟩ := P.nested i ω D hD
      rw [hE]
      exact sourceScale_mono_of_subset hDE
  have hΔ (i : ℕ) : StronglyMeasurable[P.history (i + 1)]
      (fun ω => (sourceLoss 0 P.retained i ω : ℝ)) := by
    have hs (j : ℕ) : Measurable[P.history j]
        (fun ω => (sourceScale 0 (P.retained j ω) : ℝ)) :=
      fun s _ => P.retained_measurable j ((fun d => (sourceScale 0 d : ℝ)) ⁻¹' s)
    have hu : Measurable[P.history (i + 1)]
        (fun ω => (sourceScale 0 (P.retained i ω) : ℝ)) :=
      (hs i).mono (P.history.mono (Nat.le_succ i)) le_rfl
    have heq : (fun ω => (sourceLoss 0 P.retained i ω : ℝ)) =
        (fun ω => (sourceScale 0 (P.retained i ω) : ℝ)) -
          (fun ω => (sourceScale 0 (P.retained (i + 1) ω) : ℝ)) := by
      funext ω
      exact Nat.cast_sub (hm i ω)
    rw [heq]
    exact (hu.sub (hs (i + 1))).stronglyMeasurable
  apply measureReal_finalDisagreement_le_power_of_cited_source (ℱ := P.history)
    (prime := P.retained) (success := P.success) (q := k) (L := L) (ell := (L : ℝ))
    (C₀ := C₀) (rObs := r) (t := t) (Subset.rfl) P.common_interior hm
    (fun ω => ⟨_, P.initial ω, hbox⟩)
    ((Nat.mul_le_mul_left C₀ (Nat.le_succ r)).trans hk) le_rfl
    hΔ hC hc hθ hθc P.loss_bound
    (fun i j hji => P.history.mono hji _ (P.success_measurable j))
    (fun i j hji => P.history.mono hji _ (P.retained_measurable j {d | DyadicScaleGate 0 C₀ r d}))
    ?_ hC₀ (by omega) hrt hb hb₁ hε hεM (by positivity) (sourceScale_log_ratio hC₀ hr ht₁ htL)
  intro j
  apply (P.success_bound j).filter_mono (ae_mono (Measure.restrict_mono ?_ le_rfl))
  intro ω hω
  obtain ⟨hn, hg⟩ := mem_protectedNonSuccessEvent_iff.mp hω
  refine mem_protectedNonSuccessEvent_iff.mpr ⟨hn, fun i hi => ?_⟩
  specialize hg i hi
  cases hd : P.retained i ω with
  | none =>
    rw [hd] at hg
    exact (not_dyadicScaleGate_none hg).elim
  | some D =>
    rw [hd] at hg
    obtain ⟨s, hs, hD⟩ := dyadicScaleGate_some.mp hg
    exact dyadicScaleGate_some.mpr ⟨s, (Nat.mul_le_mul_left C₀ hr).trans hs, hD⟩

/-- A common power bound on the probability of disagreement on a box
for all pairs of diamonds. The constants do not depend on their radii. -/
theorem exists_diamond_disagreement_bound
    {C₀ : ℕ} {C c b : ℝ} (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ {t n N r : ℕ}, 1 ≤ r → 128 * (C₀ * r) ≤ t →
      ∀ P : RaySpinkaExploration t n N C₀ C c b,
        P.law.toMeasure.real {ω |
          (extendColor (largeSourceDomain t n) (P.large ω),
            extendColor (smallSourceDomain t) (P.small ω)) ∈
            interiorDisagreement (vertexBox 0 r)} ≤ A * ((r : ℝ) / t) ^ α := by
  let θ := c / 8
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθc : θ < c / 4 := by dsimp [θ]; linarith
  let M := 1 + (2 * C * Real.exp c) * θ / (c / 4 - θ)
  have hM : 1 ≤ M := by
    have hden : 0 < c / 4 - θ := sub_pos.mpr hθc
    have hC' : 0 ≤ C := by linarith
    have hnum : 0 ≤ (2 * C * Real.exp c) * θ / (c / 4 - θ) := by positivity
    dsimp [M]
    linarith
  obtain ⟨ε, hε, hεM⟩ := exists_source_horizon_parameter hθ hM
  let K := Real.log (128 * (C₀ : ℝ)) / Real.log 2
  let A := protectedPowerConstant θ b ε K
  refine ⟨protectedPowerAlpha θ b ε, A, protectedPowerAlpha_pos hθ hb hb₁ hε,
    by unfold A protectedPowerConstant; positivity, ?_⟩
  intro t n N r hr ht P
  exact P.box_disagreement_le hr ht hC₀ hC hc hθ hθc hb hb₁ hε hεM

/-- For large scale ratios we use the actual finite diamonds, then resample
the larger colouring and pass to the square-ice limit. -/
theorem exists_properColoringCoupling_of_RaySpinka
    (ν : ProbabilityMeasure ProperColoring)
    (hlim : Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 ν))
    {C₀ : ℕ} {C c b : ℝ} (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ t n, 16 ≤ t → ∃ N, Nonempty (RaySpinkaExploration t n N C₀ C c b)) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ r t : ℕ, 1 ≤ r → 128 * (C₀ * r) ≤ t →
      Nonempty (ProperInteriorExteriorCoupling ν
        (Set.univ \ (↑(vertexBox 0 t) : Set Lattice)) (vertexBox 0 r)
        (A * ((r : ℝ) / t) ^ α)) := by
  obtain ⟨α, A, hα, hA, hpow⟩ := exists_diamond_disagreement_bound hC₀ hC hc hb hb₁
  refine ⟨α, 2 * A, hα, by positivity, ?_⟩
  intro r t hr ht
  have ht' : 16 ≤ t := by
    have hscale : 1 ≤ C₀ * r := Nat.mul_pos hC₀ hr
    omega
  choose N P using fun n => hexplore t n ht'
  let D := fun n => (largeSourceDomain t n)
  let E := (smallSourceDomain t)
  let measurableColoring (n : ℕ) : MeasurableSpace (Coloring (squareLatticeModel (D n) 0 1)) := ⊤
  let measurableSingletonColoring (n : ℕ) : MeasurableSingletonClass (Coloring (squareLatticeModel (D n) 0 1)) :=
    ⟨fun _ => trivial⟩
  let nonemptyColoring (n : ℕ) : Nonempty (Coloring (squareLatticeModel (D n) 0 1)) :=
    squareLatticeColoringNonempty (D n) (by decide)
  have hμ : Tendsto (fun n => extendedColoringProbability (D n)) atTop
      (𝓝 ν) := by
    have h := hlim.comp (tendsto_add_atTop_nat t)
    simpa [Function.comp_def, D, largeSourceDomain, Nat.add_comm t] using h
  have hsub : (E : Set Lattice) ⊆ (↑(vertexBox 0 t) : Set Lattice) :=
    smallSourceDomain_subset_box t
  rw [mul_assoc]
  apply nonempty_properInteriorExteriorCoupling_of_actualFiniteHistory D E
    (smallSourceDomain_strictly_inside t)
    (fun n => (P n).some.law) (fun n => (P n).some.large) (fun n => (P n).some.small)
    (fun n => (P n).some.large_marginal) ν (vertexBox 0 t)
    (vertexBox 0 r) (A * ((r : ℝ) / t) ^ α) hμ
    (largeSourceDomain_exhausts t)
  · intro n f g
    let restrict (v : ↥((D n : Set Lattice) \ (E : Set Lattice)) → ZMod 3)
        (z : ↥((D n : Set Lattice) \ (↑(vertexBox 0 t) : Set Lattice))) : ZMod 3 :=
      v ⟨z.1, z.2.1, fun he => z.2.2 (hsub he)⟩
    exact (P n).some.exterior_independence (f ∘ restrict) g
  · exact Filter.Eventually.of_forall fun n =>
      hpow hr ht (P n).some

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
