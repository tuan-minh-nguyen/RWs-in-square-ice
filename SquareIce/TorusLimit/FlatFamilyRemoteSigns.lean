/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SquareIce.TorusLimit.FlatFamilyComponentSigns

/-!
# Remote-height conditioning for arbitrary flat-component sign families

Every flip in `FlatFamilyComponentSigns` changes one whole period residue class.
For a fixed finite remote-height support avoiding that centre, however, all
large tori make the flip fix the remote cylinder.  Hence the complete joint
physical sign law persists after intersecting with such a cylinder, and fixed
clopen weak convergence transports it to an actual zero-winding cluster.

The result is a finite selected-height conditional law on the flat-singleton
sector.  It is not the full exterior DLR specification, infinite-component sign
law, remote mixing statement, or proof of sector positivity at a cluster.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FlatStar

open InfiniteVolume EnvironmentCompact

noncomputable section

open Classical

set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Flip-invariant predicates for an arbitrary finite sign action -/

private lemma familyInvariant_transform {Ω : Type*}
    (D : FiniteSignAction.Data ι Ω) (Q : Ω → Prop)
    (hQ : ∀ i ω, Q (D.flip i ω) ↔ Q ω) (b : ι → Bool)
    (l : List ι) (ω : Ω) : Q (D.transform b l ω) ↔ Q ω := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      change Q ((if b a then D.flip a else Equiv.refl Ω)
        (D.transform b l ω)) ↔ Q ω
      cases hba : b a
      · simpa [hba] using ih
      · simpa [hba] using (hQ a (D.transform b l ω)).trans ih

private lemma familyInvariant_flipBetween {Ω : Type*}
    (D : FiniteSignAction.Data ι Ω) (Q : Ω → Prop)
    (hQ : ∀ i ω, Q (D.flip i ω) ↔ Q ω) (s t : ι → Bool) (ω : Ω) :
    Q (D.flipBetween s t ω) ↔ Q ω :=
  familyInvariant_transform D Q hQ _ Finset.univ.toList ω

private noncomputable def familyInvariantSignFiberEquiv {Ω : Type*}
    (D : FiniteSignAction.Data ι Ω) (Q : Ω → Prop)
    (hQ : ∀ i ω, Q (D.flip i ω) ↔ Q ω) (s t : ι → Bool) :
    {ω : {ω // Q ω} // D.sign ω.1 = s} ≃
      {ω : {ω // Q ω} // D.sign ω.1 = t} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter Q (fun ω => D.sign ω = s)).trans
    ((Equiv.subtypeEquiv (D.flipBetween s t) (fun ω =>
      (and_congr (familyInvariant_flipBetween D Q hQ s t ω)
        (D.sign_flipBetween s t ω)).symm)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter Q (fun ω => D.sign ω = t)).symm)

private lemma card_familyInvariantSignFiber_eq {Ω : Type*} [Fintype Ω]
    (D : FiniteSignAction.Data ι Ω) (Q : Ω → Prop)
    (hQ : ∀ i ω, Q (D.flip i ω) ↔ Q ω) (s t : ι → Bool) :
    Fintype.card {ω : {ω // Q ω} // D.sign ω.1 = s} =
      Fintype.card {ω : {ω // Q ω} // D.sign ω.1 = t} :=
  Fintype.card_congr (familyInvariantSignFiberEquiv D Q hQ s t)

private lemma card_familyInvariant_signFiber_decomposition {Ω : Type*} [Fintype Ω]
    (D : FiniteSignAction.Data ι Ω) (Q : Ω → Prop) :
    Fintype.card {ω // Q ω} =
      ∑ s : ι → Bool, Fintype.card {ω : {ω // Q ω} // D.sign ω.1 = s} := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset {ω // Q ω}))
    (t := (Finset.univ : Finset (ι → Bool)))
    (f := fun ω : {ω // Q ω} => D.sign ω.1) (by simp [Set.MapsTo])
  simpa only [Finset.card_univ, ← Fintype.card_subtype] using h

private theorem card_familyInvariant_eq_two_pow_mul_signFiber {Ω : Type*} [Fintype Ω]
    (D : FiniteSignAction.Data ι Ω) (Q : Ω → Prop)
    (hQ : ∀ i ω, Q (D.flip i ω) ↔ Q ω) (s : ι → Bool) :
    Fintype.card {ω // Q ω} =
      2 ^ Fintype.card ι * Fintype.card {ω : {ω // Q ω} // D.sign ω.1 = s} := by
  rw [card_familyInvariant_signFiber_decomposition D Q]
  calc
    (∑ t : ι → Bool, Fintype.card {ω : {ω // Q ω} // D.sign ω.1 = t}) =
        ∑ _t : ι → Bool, Fintype.card {ω : {ω // Q ω} // D.sign ω.1 = s} := by
      apply Finset.sum_congr rfl
      intro t _ht
      exact card_familyInvariantSignFiber_eq D Q hQ t s
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
      simp only [nsmul_eq_mul]
      norm_cast

/-! ## Remote predicates fixed by the actual family flips -/

/-- A periodized family flip fixes every height coordinate avoiding the flipped
centre's residue class. -/
lemma normalizedHeight_periodicLift_flipFamily_eqOn (n : ℕ) [NeZero n]
    {J : Finset Lattice} (seeds : ι → Lattice) (i : ι)
    (hsep : ∀ z ∈ J, vertexMod n z ≠ vertexMod n (seeds i))
    (ω : FlatFamilyEnvironment n seeds) :
    ∀ z ∈ J, normalizedHeight (periodicLift (flipFamily n seeds i ω).1.1) z =
      normalizedHeight (periodicLift ω.1.1) z := by
  intro z hz
  rw [normalizedHeight_periodicLift_eq_zeroWindingHeight,
    normalizedHeight_periodicLift_eq_zeroWindingHeight,
    zeroWindingHeight_flipFamily, negateAtOfFlatStar_apply]
  exact if_neg (hsep z hz)

private noncomputable def signedFamilyRemoteFiberEquiv
    (n : ℕ) [NeZero n] (seeds : ι → Lattice)
    (Q : ZeroWindingEnvironment n → Prop) (s : ι → Bool) :
    {ω : ZeroWindingEnvironment n //
      FlatFamilySignedCertificateAt n (zeroWindingHeight ω).1.1 seeds s ∧ Q ω} ≃
      {a : {ω : FlatFamilyEnvironment n seeds // Q ω.1} //
        (flatFamilySignData n seeds).sign a.1 = s} where
  toFun ω := ⟨⟨⟨ω.1, ω.2.1.1⟩, ω.2.2⟩, ω.2.1.2⟩
  invFun a := ⟨a.1.1.1, ⟨⟨a.1.1.2, a.2⟩, a.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_zeroWinding_flatFamilySigned_remote
    (n : ℕ) [NeZero n] (J : Finset Lattice) (C : Set Environment)
    (hlocal : ∀ ω η, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    (seeds : ι → Lattice)
    (hsep : ∀ i, ∀ z ∈ J, vertexMod n z ≠ vertexMod n (seeds i))
    (s : ι → Bool) :
    2 ^ Fintype.card ι * ∑ ω : ZeroWindingEnvironment n,
      (if FlatFamilySignedCertificateAt n (zeroWindingHeight ω).1.1 seeds s ∧
          periodicLift ω.1 ∈ C then (1 : ℝ) else 0) =
      ∑ ω : ZeroWindingEnvironment n,
        if FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds ∧
          periodicLift ω.1 ∈ C then (1 : ℝ) else 0 := by
  let Q : ZeroWindingEnvironment n → Prop := fun ω => periodicLift ω.1 ∈ C
  let Q' : FlatFamilyEnvironment n seeds → Prop := fun ω => Q ω.1
  have hQ : ∀ i (ω : FlatFamilyEnvironment n seeds),
      Q' ((flatFamilySignData n seeds).flip i ω) ↔ Q' ω := by
    intro i ω
    exact hlocal _ _ (normalizedHeight_periodicLift_flipFamily_eqOn
      n seeds i (hsep i) ω)
  have hc : Fintype.card {ω : FlatFamilyEnvironment n seeds // Q' ω} =
      2 ^ Fintype.card ι * Fintype.card
        {a : {ω : FlatFamilyEnvironment n seeds // Q' ω} //
          (flatFamilySignData n seeds).sign a.1 = s} :=
    card_familyInvariant_eq_two_pow_mul_signFiber
      (flatFamilySignData n seeds) Q' hQ s
  have hcS : Fintype.card {ω : ZeroWindingEnvironment n //
      FlatFamilySignedCertificateAt n (zeroWindingHeight ω).1.1 seeds s ∧ Q ω} =
      Fintype.card {a : {ω : FlatFamilyEnvironment n seeds // Q ω.1} //
        (flatFamilySignData n seeds).sign a.1 = s} :=
    Fintype.card_congr (signedFamilyRemoteFiberEquiv n seeds Q s)
  have hcP : Fintype.card {ω : FlatFamilyEnvironment n seeds // Q ω.1} =
      Fintype.card {ω : ZeroWindingEnvironment n //
        FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds ∧ Q ω} :=
    Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun ω : ZeroWindingEnvironment n =>
        FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds) Q)
  rw [sum_ite_one_eq_card_subtype, sum_ite_one_eq_card_subtype]
  have hcS' : (Fintype.card {ω : ZeroWindingEnvironment n //
      FlatFamilySignedCertificateAt n (zeroWindingHeight ω).1.1 seeds s ∧ Q ω} : ℝ) =
      (Fintype.card {a : {ω : FlatFamilyEnvironment n seeds // Q ω.1} //
        (flatFamilySignData n seeds).sign a.1 = s} : ℝ) := by exact_mod_cast hcS
  have hcP' : (Fintype.card {ω : FlatFamilyEnvironment n seeds // Q ω.1} : ℝ) =
      (Fintype.card {ω : ZeroWindingEnvironment n //
        FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds ∧ Q ω} : ℝ) := by
    exact_mod_cast hcP
  change (2 ^ Fintype.card ι : ℝ) * _ = _
  rw [← hcP', hcS']
  exact_mod_cast hc.symm

/-! ## Finite and limiting remote measure identities -/

private noncomputable def finiteFlatFamilyRemoteObservable {C : Set Environment}
    (hC : IsClopen C) (n : ℕ) (seeds : ι → Lattice) : Environment →ᵇ ℝ :=
  BoundedContinuousFunction.indicator _
    ((isClopen_finiteFlatFamilyEvent n seeds).inter hC)

private noncomputable def finiteFlatFamilySignedRemoteObservable {C : Set Environment}
    (hC : IsClopen C) (n : ℕ) (seeds : ι → Lattice)
    (s : ι → Bool) : Environment →ᵇ ℝ :=
  BoundedContinuousFunction.indicator _
    ((isClopen_finiteFlatFamilySignedEvent n seeds s).inter hC)

private lemma finiteFlatFamilyRemoteObservable_lift {C : Set Environment}
    (hC : IsClopen C) (n : ℕ) [NeZero n] (seeds : ι → Lattice)
    (ω : ZeroWindingEnvironment n) :
    finiteFlatFamilyRemoteObservable hC n seeds (periodicLift ω.1) =
      if FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds ∧
        periodicLift ω.1 ∈ C then 1 else 0 := by
  by_cases hP : periodicLift ω.1 ∈ FiniteFlatFamilyEvent n seeds ∧ periodicLift ω.1 ∈ C
  · have hc : FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds ∧
        periodicLift ω.1 ∈ C :=
      ⟨(periodicLift_mem_finiteFlatFamilyEvent_iff n seeds ω).mp hP.1, hP.2⟩
    simp [finiteFlatFamilyRemoteObservable, hP, hc]
  · have hc : ¬ (FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds ∧
        periodicLift ω.1 ∈ C) := by
      intro hc
      exact hP ⟨(periodicLift_mem_finiteFlatFamilyEvent_iff n seeds ω).mpr hc.1, hc.2⟩
    simp [finiteFlatFamilyRemoteObservable, hP, hc]

private lemma finiteFlatFamilySignedRemoteObservable_lift {C : Set Environment}
    (hC : IsClopen C) (n : ℕ) [NeZero n] (seeds : ι → Lattice)
    (s : ι → Bool) (ω : ZeroWindingEnvironment n) :
    finiteFlatFamilySignedRemoteObservable hC n seeds s (periodicLift ω.1) =
      if FlatFamilySignedCertificateAt n (zeroWindingHeight ω).1.1 seeds s ∧
        periodicLift ω.1 ∈ C then 1 else 0 := by
  by_cases hP : periodicLift ω.1 ∈ FiniteFlatFamilySignedEvent n seeds s ∧
      periodicLift ω.1 ∈ C
  · have hc : FlatFamilySignedCertificateAt n (zeroWindingHeight ω).1.1 seeds s ∧
        periodicLift ω.1 ∈ C :=
      ⟨(periodicLift_mem_finiteFlatFamilySignedEvent_iff n seeds s ω).mp hP.1, hP.2⟩
    simp [finiteFlatFamilySignedRemoteObservable, hP, hc]
  · have hc : ¬ (FlatFamilySignedCertificateAt n (zeroWindingHeight ω).1.1 seeds s ∧
        periodicLift ω.1 ∈ C) := by
      intro hc
      exact hP ⟨(periodicLift_mem_finiteFlatFamilySignedEvent_iff n seeds s ω).mpr hc.1, hc.2⟩
    simp [finiteFlatFamilySignedRemoteObservable, hP, hc]

private theorem measureReal_zeroWinding_finiteFlatFamilySignedRemote
    {C : Set Environment} (hC : IsClopen C) (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (J : Finset Lattice)
    (hlocal : ∀ ω η, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    (seeds : ι → Lattice)
    (hsep : ∀ i, ∀ z ∈ J, vertexMod n z ≠ vertexMod n (seeds i))
    (s : ι → Bool) :
    (zeroWindingFiniteVolumeMeasure n).real
        (FiniteFlatFamilySignedEvent n seeds s ∩ C) =
      (2 ^ Fintype.card ι : ℝ)⁻¹ * (zeroWindingFiniteVolumeMeasure n).real
        (FiniteFlatFamilyEvent n seeds ∩ C) := by
  have hi : (2 ^ Fintype.card ι : ℝ) *
      (∫ ω, finiteFlatFamilySignedRemoteObservable hC n seeds s ω
        ∂zeroWindingFiniteVolumeMeasure n) =
      ∫ ω, finiteFlatFamilyRemoteObservable hC n seeds ω
        ∂zeroWindingFiniteVolumeMeasure n := by
    rw [integral_zeroWindingFiniteVolumeMeasure_eq_average n _
        (finiteFlatFamilySignedRemoteObservable hC n seeds s).continuous.measurable,
      integral_zeroWindingFiniteVolumeMeasure_eq_average n _
        (finiteFlatFamilyRemoteObservable hC n seeds).continuous.measurable]
    simp_rw [finiteFlatFamilySignedRemoteObservable_lift,
      finiteFlatFamilyRemoteObservable_lift]
    rw [← mul_div_assoc, sum_zeroWinding_flatFamilySigned_remote n J C hlocal seeds hsep s]
  simp only [finiteFlatFamilySignedRemoteObservable, finiteFlatFamilyRemoteObservable,
    BoundedContinuousFunction.indicator_apply,
    integral_indicator_one
      ((isClopen_finiteFlatFamilySignedEvent n seeds s).inter hC).1.measurableSet,
    integral_indicator_one
      ((isClopen_finiteFlatFamilyEvent n seeds).inter hC).1.measurableSet] at hi
  have hq : (2 ^ Fintype.card ι : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    _ = 1 * (zeroWindingFiniteVolumeMeasure n).real
        (FiniteFlatFamilySignedEvent n seeds s ∩ C) := (one_mul _).symm
    _ = ((2 ^ Fintype.card ι : ℝ)⁻¹ * (2 ^ Fintype.card ι : ℝ)) * _ := by
      rw [inv_mul_cancel₀ hq]
    _ = (2 ^ Fintype.card ι : ℝ)⁻¹ *
        ((2 ^ Fintype.card ι : ℝ) * (zeroWindingFiniteVolumeMeasure n).real
          (FiniteFlatFamilySignedEvent n seeds s ∩ C)) := by ring
    _ = _ := by rw [hi]

/-- Cofinal tori eventually make a fixed remote support avoid every family
centre's residue class. -/
theorem eventually_flatFamily_remoteAvoidance (J : Finset Lattice)
    (seeds : ι → Lattice) (havoid : ∀ i, seeds i ∉ J)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∀ᶠ k : ℕ in atTop, ∀ i, ∀ z ∈ J,
      vertexMod (2 * (φ k + 1)) z ≠ vertexMod (2 * (φ k + 1)) (seeds i) := by
  have hev : ∀ᶠ k : ℕ in atTop, ∀ i ∈ Finset.univ, ∀ z ∈ J,
      vertexMod (2 * (φ k + 1)) z ≠ vertexMod (2 * (φ k + 1)) (seeds i) := by
    apply (Finset.univ.eventually_all).2
    intro i _hi
    exact eventually_residueAvoidance J (seeds i) (havoid i) hφ
  filter_upwards [hev] with k hk i z hz
  exact hk i (Finset.mem_univ i) z hz

/-- **Remote selected-height joint sign law at an actual cluster.**  The exact
`2 ^ (-|ι|)` factorization holds after intersecting with every height-local
clopen event whose support avoids all physical sign centres. -/
theorem measureReal_flatFamilySigned_inter_remote_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (J : Finset Lattice) {C : Set Environment} (hC : IsClopen C)
    (hlocal : ∀ ω η, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (havoid : ∀ i, seeds i ∉ J) (s : ι → Bool) :
    (π : Measure Environment).real (FlatFamilySignedEvent seeds s ∩ C) =
      (2 ^ Fintype.card ι : ℝ)⁻¹ *
        (π : Measure Environment).real (FlatFamilyEvent seeds ∩ C) := by
  have hS : Tendsto (fun k => ((zeroWindingProbability (φ k) :
      ProbabilityMeasure Environment) : Measure Environment).real
      (FlatFamilySignedEvent seeds s ∩ C)) atTop
      (𝓝 ((π : Measure Environment).real (FlatFamilySignedEvent seeds s ∩ C))) := by
    simpa only [Function.comp_def] using tendsto_measureReal_of_isClopen hlim
      ((isClopen_flatFamilySignedEvent seeds s).inter hC)
  have hF : Tendsto (fun k => ((zeroWindingProbability (φ k) :
      ProbabilityMeasure Environment) : Measure Environment).real
      (FlatFamilyEvent seeds ∩ C)) atTop
      (𝓝 ((π : Measure Environment).real (FlatFamilyEvent seeds ∩ C))) := by
    simpa only [Function.comp_def] using tendsto_measureReal_of_isClopen hlim
      ((isClopen_flatFamilyEvent seeds).inter hC)
  have hsep := eventually_flatFamily_residueSeparation seeds hinj hφ
  have hremote := eventually_flatFamily_remoteAvoidance J seeds havoid hφ
  have hfour : (fun k => ((zeroWindingProbability (φ k) :
      ProbabilityMeasure Environment) : Measure Environment).real
      (FlatFamilySignedEvent seeds s ∩ C)) =ᶠ[atTop]
      (fun k => (2 ^ Fintype.card ι : ℝ)⁻¹ *
        ((zeroWindingProbability (φ k) : ProbabilityMeasure Environment) :
          Measure Environment).real (FlatFamilyEvent seeds ∩ C)) := by
    filter_upwards [hsep, hremote] with k hk hkr
    rw [← finiteFlatFamilySignedEvent_eq_full_of_separated
        (2 * (φ k + 1)) seeds s hk,
      ← finiteFlatFamilyEvent_eq_full_of_separated (2 * (φ k + 1)) seeds hk]
    exact measureReal_zeroWinding_finiteFlatFamilySignedRemote
      hC (2 * (φ k + 1)) J hlocal seeds (fun i => by
        intro z hz
        exact hkr i z hz) s
  have hscaled := hF.const_mul (2 ^ Fintype.card ι : ℝ)⁻¹
  exact tendsto_nhds_unique (hS.congr' hfour) hscaled

/-- Concrete finite normalized-height cylinder form of the remote joint law. -/
theorem measureReal_flatFamilySigned_inter_normalizedHeightCylinder
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (J : Finset Lattice) (S : Set (J → ℤ))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (havoid : ∀ i, seeds i ∉ J) (s : ι → Bool) :
    (π : Measure Environment).real
        (FlatFamilySignedEvent seeds s ∩ normalizedHeightCylinder J S) =
      (2 ^ Fintype.card ι : ℝ)⁻¹ * (π : Measure Environment).real
        (FlatFamilyEvent seeds ∩ normalizedHeightCylinder J S) :=
  measureReal_flatFamilySigned_inter_remote_of_zeroWinding_cluster
    hφ hlim J (isClopen_normalizedHeightCylinder J S)
    (mem_normalizedHeightCylinder_iff_of_eqOn J S) seeds hinj havoid s

private lemma flatFamily_inter_signed (seeds : ι → Lattice) (s : ι → Bool)
    (C : Set Environment) :
    (FlatFamilyEvent seeds ∩ C) ∩ FlatFamilySignedEvent seeds s =
      FlatFamilySignedEvent seeds s ∩ C := by
  ext ω
  simp only [Set.mem_inter_iff, FlatFamilyEvent, FlatFamilySignedEvent,
    FlatFamilySignedAtHeight, Set.mem_ofPred_eq]
  tauto

/-- Normalized conditional probability on a nonnull flat-family/remote fibre.
All `2 ^ |ι|` physical sign vectors therefore have the same conditional mass. -/
theorem cond_flatFamilySigned_real_of_remote
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (J : Finset Lattice) {C : Set Environment} (hC : IsClopen C)
    (hlocal : ∀ ω η, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (havoid : ∀ i, seeds i ∉ J) (s : ι → Bool)
    (hpos : 0 < (π : Measure Environment).real (FlatFamilyEvent seeds ∩ C)) :
    ((π : Measure Environment)[|FlatFamilyEvent seeds ∩ C]).real
      (FlatFamilySignedEvent seeds s) = (2 ^ Fintype.card ι : ℝ)⁻¹ := by
  have hcommon : MeasurableSet (FlatFamilyEvent seeds ∩ C) :=
    ((isClopen_flatFamilyEvent seeds).1.measurableSet.inter hC.1.measurableSet)
  have hr := measureReal_flatFamilySigned_inter_remote_of_zeroWinding_cluster
    hφ hlim J hC hlocal seeds hinj havoid s
  simp only [Measure.real_def, ProbabilityTheory.cond_apply hcommon,
    flatFamily_inter_signed, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((π : Measure Environment) (FlatFamilySignedEvent seeds s ∩ C)).toReal =
    (2 ^ Fintype.card ι : ℝ)⁻¹ *
      ((π : Measure Environment) (FlatFamilyEvent seeds ∩ C)).toReal at hr
  rw [hr]
  have hne : ((π : Measure Environment) (FlatFamilyEvent seeds ∩ C)).toReal ≠ 0 :=
    ne_of_gt hpos
  field_simp

/-- Charged remote flat-family sectors remain charged after prescribing any
complete physical sign vector. -/
theorem measureReal_flatFamilySigned_inter_remote_pos
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (J : Finset Lattice) {C : Set Environment} (hC : IsClopen C)
    (hlocal : ∀ ω η, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (havoid : ∀ i, seeds i ∉ J)
    (hpos : 0 < (π : Measure Environment).real (FlatFamilyEvent seeds ∩ C))
    (s : ι → Bool) :
    0 < (π : Measure Environment).real (FlatFamilySignedEvent seeds s ∩ C) := by
  rw [measureReal_flatFamilySigned_inter_remote_of_zeroWinding_cluster
    hφ hlim J hC hlocal seeds hinj havoid s]
  exact mul_pos (inv_pos.mpr (pow_pos (by norm_num) _)) hpos

end

end SquareIce.TorusLimit.FlatStar
