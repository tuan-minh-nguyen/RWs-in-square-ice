import SquareIce.Probability.RaySpinkaAdaptiveExteriorIndependence
import SquareIce.Probability.RaySpinkaNestedLoopSplice

/-!
# Adaptive common-interior coupling with exact original marginals

The finite common-pattern coupling in `RaySpinkaFinite` has explicitly
conditional uniform marginals. This module mixes it over the actual pattern
law of an adaptive exploration. Adaptive domain--Markov disintegration then
identifies both mixed marginals with the original uniform colouring law, not
merely with a fibre mixture. The selected branch is retained in the sample;
stopping compatibility proves that it is still the branch of either output.
The two outputs agree on every labelled point of that branch, so the adaptive
disagreement event has exactly zero outer measure.

The literal finite square-lattice uniform law is included as a specialization.
This is a one-step finite common-interior coupling. It does not construct a
zero-height loop or estimate its probability, prove nested all-region coupling,
FKG, equations (4.7)--(4.8), infinite-volume mixing, or any QIP statement.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {V H K : Type*} [Fintype V] [Fintype K]

/-- The feasible pattern selected by an adaptive observation, viewed as jointly
feasible for two copies of the same finite colouring model. -/
private def adaptiveCommonPattern {M : FiniteColoringModel V}
    (ι : H → K → V) (τ : Coloring M → H) (c : Coloring M) :
    JointlyFeasible M M (ι (τ c)) (ι (τ c)) :=
  ⟨(observedPattern M (ι (τ c)) c).1,
    (observedPattern M (ι (τ c)) c).2,
    (observedPattern M (ι (τ c)) c).2⟩

/-- Reveal an adaptive pattern and independently sample two uniform extensions
on its two sides. The selected branch is carried along with the pair. -/
noncomputable def adaptiveCommonInteriorCoupling
    (M : FiniteColoringModel V) (ι : H → K → V) (τ : Coloring M → H)
    [Nonempty (Coloring M)] :
    PMF (H × (Coloring M × Coloring M)) :=
  (PMF.uniformOfFintype (Coloring M)).bind fun c =>
    (conditionalCouplingAt M M (ι (τ c)) (ι (τ c))
      (adaptiveCommonPattern ι τ c)).map fun p => (τ c, p)

/-- The first mixed marginal is exactly the original uniform law. -/
@[simp] theorem adaptiveCommonInteriorCoupling_fst
    (M : FiniteColoringModel V) (ι : H → K → V) (τ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ : AdaptiveObservationRule ι τ) :
    (adaptiveCommonInteriorCoupling M ι τ).map (fun q => q.2.1) =
      PMF.uniformOfFintype (Coloring M) := by
  classical
  simp only [adaptiveCommonInteriorCoupling, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  simp_rw [conditionalCouplingAt_fst]
  change adaptiveExplorationResamplingLaw M ι τ = PMF.uniformOfFintype (Coloring M)
  exact adaptiveExplorationResamplingLaw_eq_uniform M ι τ hτ

/-- The second mixed marginal is also exactly the original uniform law. -/
@[simp] theorem adaptiveCommonInteriorCoupling_snd
    (M : FiniteColoringModel V) (ι : H → K → V) (τ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ : AdaptiveObservationRule ι τ) :
    (adaptiveCommonInteriorCoupling M ι τ).map (fun q => q.2.2) =
      PMF.uniformOfFintype (Coloring M) := by
  classical
  simp only [adaptiveCommonInteriorCoupling, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  simp_rw [conditionalCouplingAt_snd]
  change adaptiveExplorationResamplingLaw M ι τ = PMF.uniformOfFintype (Coloring M)
  exact adaptiveExplorationResamplingLaw_eq_uniform M ι τ hτ

/-- The revealed pattern underlying any charged output pair. -/
private lemma mem_support_adaptiveCommonInteriorCoupling_pattern
    (M : FiniteColoringModel V) (ι : H → K → V) (τ : Coloring M → H)
    [Nonempty (Coloring M)] {q : H × (Coloring M × Coloring M)}
    (hq : q ∈ (adaptiveCommonInteriorCoupling M ι τ).support) :
    ∃ c : Coloring M, q.1 = τ c ∧
      restrict (ι (τ c)) q.2.1.1 = restrict (ι (τ c)) c.1 ∧
      restrict (ι (τ c)) q.2.2.1 = restrict (ι (τ c)) c.1 := by
  classical
  rw [adaptiveCommonInteriorCoupling, PMF.mem_support_bind_iff] at hq
  obtain ⟨c, _hc, hq⟩ := hq
  rw [PMF.mem_support_map_iff] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  refine ⟨c, rfl, ?_⟩
  rw [conditionalCouplingAt, PMF.mem_support_bind_iff] at hp
  obtain ⟨a, _ha, hp⟩ := hp
  rw [PMF.mem_support_map_iff] at hp
  obtain ⟨b, _hb, rfl⟩ := hp
  exact ⟨a.2, b.2⟩

/-- Stopping compatibility makes the carried branch the actual branch of both
outputs, rather than an unrelated label attached after resampling. -/
theorem mem_support_adaptiveCommonInteriorCoupling_branch
    (M : FiniteColoringModel V) (ι : H → K → V) (τ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ : AdaptiveObservationRule ι τ)
    {q : H × (Coloring M × Coloring M)}
    (hq : q ∈ (adaptiveCommonInteriorCoupling M ι τ).support) :
    τ q.2.1 = q.1 ∧ τ q.2.2 = q.1 := by
  obtain ⟨c, hq, hleft, hright⟩ :=
    mem_support_adaptiveCommonInteriorCoupling_pattern M ι τ hq
  rw [hq]
  exact ⟨(hτ c q.2.1 hleft.symm).symm, (hτ c q.2.2 hright.symm).symm⟩

/-- Every charged pair agrees on every labelled point of its carried branch. -/
theorem mem_support_adaptiveCommonInteriorCoupling
    (M : FiniteColoringModel V) (ι : H → K → V) (τ : Coloring M → H)
    [Nonempty (Coloring M)] {q : H × (Coloring M × Coloring M)}
    (hq : q ∈ (adaptiveCommonInteriorCoupling M ι τ).support) :
    restrict (ι q.1) q.2.1.1 = restrict (ι q.1) q.2.2.1 := by
  obtain ⟨c, hq, hleft, hright⟩ :=
    mem_support_adaptiveCommonInteriorCoupling_pattern M ι τ hq
  rw [hq]
  exact hleft.trans hright.symm

/-- The adaptive common-interior coupling has zero probability of disagreement
on the selected labelled region. -/
theorem adaptiveCommonInteriorCoupling_disagreement_eq_zero
    (M : FiniteColoringModel V) (ι : H → K → V) (τ : Coloring M → H)
    [Nonempty (Coloring M)] :
    (adaptiveCommonInteriorCoupling M ι τ).toOuterMeasure
      {q | restrict (ι q.1) q.2.1.1 ≠ restrict (ι q.1) q.2.2.1} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff]
  exact Set.disjoint_left.mpr fun _ hq hne =>
    hne (mem_support_adaptiveCommonInteriorCoupling M ι τ hq)

/-- Apply the Wave-69 common-zero splice on its literal successful event and
leave the input pair unchanged on failure. The Boolean records whether the
splice was applied; no loop-existence or success-probability premise is used. -/
noncomputable def adaptiveCommonZeroHeightSplice
    {v : ℤ × ℤ} (M : FiniteColoringModel V) (ι : H → K → V)
    (τ : Coloring M → H) [Nonempty (Coloring M)]
    (new : H → AdaptiveLoopState v)
    (height height' : Coloring M → ℤ × ℤ → ℤ) :
    PMF (Bool × (H × ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)))) := by
  classical
  exact (adaptiveCommonInteriorCoupling M ι τ).map fun q =>
    (if CommonZeroHeightLoop (new q.1) (height q.2.1) (height' q.2.2) then true else false,
      q.1,
      if CommonZeroHeightLoop (new q.1) (height q.2.1) (height' q.2.2) then
        commonZeroHeightPair (new q.1) (height q.2.1) (height' q.2.2)
      else (height q.2.1, height' q.2.2))

/-- The application flag has exactly the successful-loop law of the adaptive
finite common-pattern coupling. -/
theorem adaptiveCommonZeroHeightSplice_applied
    {v : ℤ × ℤ} (M : FiniteColoringModel V) (ι : H → K → V)
    (τ : Coloring M → H) [Nonempty (Coloring M)]
    (new : H → AdaptiveLoopState v)
    (height height' : Coloring M → ℤ × ℤ → ℤ) :
    (adaptiveCommonZeroHeightSplice M ι τ new height height').map Prod.fst =
      (adaptiveCommonInteriorCoupling M ι τ).map fun q =>
        (if CommonZeroHeightLoop (new q.1) (height q.2.1) (height' q.2.2) then true else false) := by
  classical
  rw [adaptiveCommonZeroHeightSplice, PMF.map_comp]
  rfl

/-- The second height marginal is exactly preserved, including off the
successful-loop event. -/
theorem adaptiveCommonZeroHeightSplice_snd
    {v : ℤ × ℤ} (M : FiniteColoringModel V) (ι : H → K → V)
    (τ : Coloring M → H) [Nonempty (Coloring M)]
    (hτ : AdaptiveObservationRule ι τ) (new : H → AdaptiveLoopState v)
    (height height' : Coloring M → ℤ × ℤ → ℤ) :
    (adaptiveCommonZeroHeightSplice M ι τ new height height').map
      (fun q => q.2.2.2) = (PMF.uniformOfFintype (Coloring M)).map height' := by
  classical
  have h := congrArg (PMF.map height') (adaptiveCommonInteriorCoupling_snd M ι τ hτ)
  rw [PMF.map_comp] at h
  rw [adaptiveCommonZeroHeightSplice, PMF.map_comp]
  convert h using 1
  congr 1
  funext q
  by_cases hs : CommonZeroHeightLoop (new q.1) (height q.2.1) (height' q.2.2)
  · simp [hs, commonZeroHeightPair, commonInteriorHeightPair]
    funext z
    simp [spliceHeightWithin]
  · simp [hs]

/-- On the charged successful event, the common-zero splice forces agreement
at its target vertex. -/
theorem mem_support_adaptiveCommonZeroHeightSplice_target
    {v : ℤ × ℤ} (M : FiniteColoringModel V) (ι : H → K → V)
    (τ : Coloring M → H) [Nonempty (Coloring M)]
    (new : H → AdaptiveLoopState v)
    (height height' : Coloring M → ℤ × ℤ → ℤ)
    {q : Bool × (H × ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)))}
    (hq : q ∈ (adaptiveCommonZeroHeightSplice M ι τ new height height').support)
    (hsuccess : q.1 = true) : q.2.2.1 v = q.2.2.2 v := by
  classical
  rw [adaptiveCommonZeroHeightSplice, PMF.mem_support_map_iff] at hq
  obtain ⟨p, _hp, rfl⟩ := hq
  by_cases hs : CommonZeroHeightLoop (new p.1) (height p.2.1) (height' p.2.2)
  · simp only [if_pos hs] at hsuccess ⊢
    exact commonZeroHeightPair_target hs
  · simp [hs] at hsuccess

/-- Successful samples agree throughout the selected common enclosure. -/
theorem mem_support_adaptiveCommonZeroHeightSplice_agree
    {v : ℤ × ℤ} (M : FiniteColoringModel V) (ι : H → K → V)
    (τ : Coloring M → H) [Nonempty (Coloring M)]
    (new : H → AdaptiveLoopState v)
    (height height' : Coloring M → ℤ × ℤ → ℤ)
    {q : Bool × (H × ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)))}
    (hq : q ∈ (adaptiveCommonZeroHeightSplice M ι τ new height height').support)
    (hsuccess : q.1 = true) {z : ℤ × ℤ} (hz : z ∈ (new q.2.1).unprimed) :
    q.2.2.1 z = q.2.2.2 z := by
  classical
  rw [adaptiveCommonZeroHeightSplice, PMF.mem_support_map_iff] at hq
  obtain ⟨p, _hp, rfl⟩ := hq
  by_cases hs : CommonZeroHeightLoop (new p.1) (height p.2.1) (height' p.2.2)
  · simp only [if_pos hs] at hsuccess hz ⊢
    exact commonZeroHeightPair_agree_of_mem hs hz
  · simp [hs] at hsuccess

/-- Successful disagreement has exactly zero probability; failure samples are
not silently counted as successful couplings. -/
theorem adaptiveCommonZeroHeightSplice_disagreement_eq_zero
    {v : ℤ × ℤ} (M : FiniteColoringModel V) (ι : H → K → V)
    (τ : Coloring M → H) [Nonempty (Coloring M)]
    (new : H → AdaptiveLoopState v)
    (height height' : Coloring M → ℤ × ℤ → ℤ) :
    (adaptiveCommonZeroHeightSplice M ι τ new height height').toOuterMeasure
      {q | q.1 = true ∧ q.2.2.1 v ≠ q.2.2.2 v} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff]
  exact Set.disjoint_left.mpr fun _ hq hne =>
    hne.2 (mem_support_adaptiveCommonZeroHeightSplice_target
      M ι τ new height height' hq hne.1)

/-- The adaptive common-interior coupling of the literal finite square-lattice
uniform proper-colouring law with itself. -/
noncomputable def squareLatticeAdaptiveCommonInteriorCoupling
    (D : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    (ι : H → K → D) (τ : Coloring (squareLatticeModel D i j) → H) :
    PMF (H × (Coloring (squareLatticeModel D i j) ×
      Coloring (squareLatticeModel D i j))) := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact adaptiveCommonInteriorCoupling (squareLatticeModel D i j) ι τ

/-- The actual square-lattice first marginal is preserved exactly. -/
@[simp] theorem squareLatticeAdaptiveCommonInteriorCoupling_fst
    (D : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    (ι : H → K → D) (τ : Coloring (squareLatticeModel D i j) → H)
    (hτ : AdaptiveObservationRule ι τ) :
    (squareLatticeAdaptiveCommonInteriorCoupling D hij ι τ).map
      (fun q => q.2.1) = squareLatticeUniformLaw D hij := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact adaptiveCommonInteriorCoupling_fst (squareLatticeModel D i j) ι τ hτ

/-- The actual square-lattice second marginal is preserved exactly. -/
@[simp] theorem squareLatticeAdaptiveCommonInteriorCoupling_snd
    (D : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    (ι : H → K → D) (τ : Coloring (squareLatticeModel D i j) → H)
    (hτ : AdaptiveObservationRule ι τ) :
    (squareLatticeAdaptiveCommonInteriorCoupling D hij ι τ).map
      (fun q => q.2.2) = squareLatticeUniformLaw D hij := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact adaptiveCommonInteriorCoupling_snd (squareLatticeModel D i j) ι τ hτ

/-- The carried branch is the stopping branch of both actual square-lattice
outputs throughout the support. -/
theorem mem_support_squareLatticeAdaptiveCommonInteriorCoupling_branch
    (D : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    (ι : H → K → D) (τ : Coloring (squareLatticeModel D i j) → H)
    (hτ : AdaptiveObservationRule ι τ)
    {q : H × (Coloring (squareLatticeModel D i j) ×
      Coloring (squareLatticeModel D i j))}
    (hq : q ∈ (squareLatticeAdaptiveCommonInteriorCoupling D hij ι τ).support) :
    τ q.2.1 = q.1 ∧ τ q.2.2 = q.1 := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact mem_support_adaptiveCommonInteriorCoupling_branch
    (squareLatticeModel D i j) ι τ hτ hq

/-- On the literal square-lattice law, both outputs share the entire selected
finite pattern on the support of the constructed coupling. -/
theorem mem_support_squareLatticeAdaptiveCommonInteriorCoupling
    (D : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    (ι : H → K → D) (τ : Coloring (squareLatticeModel D i j) → H)
    {q : H × (Coloring (squareLatticeModel D i j) ×
      Coloring (squareLatticeModel D i j))}
    (hq : q ∈ (squareLatticeAdaptiveCommonInteriorCoupling D hij ι τ).support) :
    restrict (ι q.1) q.2.1.1 = restrict (ι q.1) q.2.2.1 := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact mem_support_adaptiveCommonInteriorCoupling
    (squareLatticeModel D i j) ι τ hq

/-- Zero disagreement probability for the actual finite square-lattice law. -/
theorem squareLatticeAdaptiveCommonInteriorCoupling_disagreement_eq_zero
    (D : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    (ι : H → K → D) (τ : Coloring (squareLatticeModel D i j) → H) :
    (squareLatticeAdaptiveCommonInteriorCoupling D hij ι τ).toOuterMeasure
      {q | restrict (ι q.1) q.2.1.1 ≠ restrict (ι q.1) q.2.2.1} = 0 := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact adaptiveCommonInteriorCoupling_disagreement_eq_zero
    (squareLatticeModel D i j) ι τ

end

end SquareIce.RaySpinka
