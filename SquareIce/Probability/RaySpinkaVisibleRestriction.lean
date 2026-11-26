import SquareIce.Probability.RaySpinkaLocalMixingLimitM7
import SquareIce.Probability.RaySpinkaLimitCoupling

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open TopologicalSpace Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace SquareIce.RaySpinka.VisibleRestriction

noncomputable section

variable {V A : Type*}

open M7 LimitCoupling

/-- M7 padding and the coupling module's deterministic extension are the same
function, not merely two laws with equal finite marginals. -/
theorem pad_eq_extendField [MeasurableSpace A] (a₀ : A) (p : M7.FieldLaw V A) :
    p.pad a₀ = LimitCoupling.extendField a₀ p.domain := by
  rfl

@[simp] theorem paddedLaw_eq_extendLaw [MeasurableSpace A]
    (a₀ : A) (p : M7.FieldLaw V A) :
    p.paddedLaw a₀ = LimitCoupling.extendLaw a₀ p.domain p.law := by
  rfl

/-- The full-field law with its source-faithful visible sample type
`(Set.univ : Set V) → A`. -/
noncomputable def fullFieldLaw [MeasurableSpace A]
    (π : ProbabilityMeasure (V → A)) : M7.FieldLaw V A where
  domain := Set.univ
  law := LimitCoupling.restrictLaw Set.univ π

@[simp] theorem fullFieldLaw_domain [MeasurableSpace A]
    (π : ProbabilityMeasure (V → A)) :
    (fullFieldLaw π).domain = Set.univ := rfl

theorem extendLaw_fullFieldLaw [MeasurableSpace A]
    (a₀ : A) (π : ProbabilityMeasure (V → A)) :
    LimitCoupling.extendLaw a₀ (fullFieldLaw π).domain (fullFieldLaw π).law = π := by
  apply ProbabilityMeasure.toMeasure_injective
  change (((π : Measure (V → A)).map (LimitCoupling.restrictField Set.univ)).map
    (LimitCoupling.extendField a₀ Set.univ)) = π
  rw [Measure.map_map (LimitCoupling.measurable_extendField a₀ Set.univ)
    (LimitCoupling.measurable_restrictField Set.univ)]
  have hcomp : LimitCoupling.extendField (ι := V) (A := A) a₀ (Set.univ : Set V) ∘
      LimitCoupling.restrictField (ι := V) (A := A) (Set.univ : Set V) = id := by
    funext f v
    simp [LimitCoupling.extendField, LimitCoupling.restrictField]
  rw [hcomp, Measure.map_id]

@[simp] theorem paddedLaw_fullFieldLaw [MeasurableSpace A]
    (a₀ : A) (π : ProbabilityMeasure (V → A)) :
    (fullFieldLaw π).paddedLaw a₀ = π := by
  rw [paddedLaw_eq_extendLaw, extendLaw_fullFieldLaw]


/-- Restrict a coupling of ambient fields to two prescribed visible domains. -/
noncomputable def restrictCouplingLaw [MeasurableSpace A] (D E : Set V)
    (Q : ProbabilityMeasure ((V → A) × (V → A))) :
    ProbabilityMeasure ((D → A) × (E → A)) :=
  Q.map ((LimitCoupling.measurable_restrictField D).prodMap
    (LimitCoupling.measurable_restrictField E)).aemeasurable

@[simp] theorem restrictCouplingLaw_map_fst [MeasurableSpace A]
    (D E : Set V) (Q : ProbabilityMeasure ((V → A) × (V → A)))
    (μ : ProbabilityMeasure (V → A))
    (hfst : Q.map measurable_fst.aemeasurable = μ) :
    (restrictCouplingLaw D E Q).map measurable_fst.aemeasurable =
      LimitCoupling.restrictLaw D μ := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((Q : Measure ((V → A) × (V → A))).map
    (Prod.map (LimitCoupling.restrictField D) (LimitCoupling.restrictField E))).map
      Prod.fst = (μ : Measure (V → A)).map (LimitCoupling.restrictField D)
  rw [Measure.map_map measurable_fst
    ((LimitCoupling.measurable_restrictField D).prodMap
      (LimitCoupling.measurable_restrictField E))]
  have hcomp : Prod.fst ∘ Prod.map (LimitCoupling.restrictField (A := A) D)
      (LimitCoupling.restrictField (A := A) E) =
        LimitCoupling.restrictField (A := A) D ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map (LimitCoupling.measurable_restrictField D) measurable_fst]
  have hfst' : (Q : Measure ((V → A) × (V → A))).map Prod.fst =
      (μ : Measure (V → A)) := congrArg ProbabilityMeasure.toMeasure hfst
  exact congrArg (fun m : Measure (V → A) => m.map (LimitCoupling.restrictField D)) hfst'

@[simp] theorem restrictCouplingLaw_map_snd [MeasurableSpace A]
    (D E : Set V) (Q : ProbabilityMeasure ((V → A) × (V → A)))
    (ν : ProbabilityMeasure (V → A))
    (hsnd : Q.map measurable_snd.aemeasurable = ν) :
    (restrictCouplingLaw D E Q).map measurable_snd.aemeasurable =
      LimitCoupling.restrictLaw E ν := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((Q : Measure ((V → A) × (V → A))).map
    (Prod.map (LimitCoupling.restrictField D) (LimitCoupling.restrictField E))).map
      Prod.snd = (ν : Measure (V → A)).map (LimitCoupling.restrictField E)
  rw [Measure.map_map measurable_snd
    ((LimitCoupling.measurable_restrictField D).prodMap
      (LimitCoupling.measurable_restrictField E))]
  have hcomp : Prod.snd ∘ Prod.map (LimitCoupling.restrictField (A := A) D)
      (LimitCoupling.restrictField (A := A) E) =
        LimitCoupling.restrictField (A := A) E ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (LimitCoupling.measurable_restrictField E) measurable_snd]
  have hsnd' : (Q : Measure ((V → A) × (V → A))).map Prod.snd =
      (ν : Measure (V → A)) := congrArg ProbabilityMeasure.toMeasure hsnd
  exact congrArg (fun m : Measure (V → A) => m.map (LimitCoupling.restrictField E)) hsnd'

/-- Restriction recovers the literal first-visible-exterior versus whole
second-visible-field independence, by an actual map of the product law. -/
theorem restrictCouplingLaw_independent [MeasurableSpace A]
    (D E C : Set V) (Q : ProbabilityMeasure ((V → A) × (V → A)))
    (hind : IndepFun
      (fun (ω : (V → A) × (V → A)) (s : ↥(D \ C)) => ω.1 s.1)
      Prod.snd (Q : Measure _)) :
    IndepFun
      (fun (q : (D → A) × (E → A)) (s : ↥(D \ C)) => q.1 ⟨s.1, s.2.1⟩)
      Prod.snd (restrictCouplingLaw D E Q : Measure _) := by
  change IndepFun _ _
    ((Q : Measure ((V → A) × (V → A))).map
      (Prod.map (LimitCoupling.restrictField D) (LimitCoupling.restrictField E)))
  refine LimitCoupling.indepFun_map_of_comp
    (T := Prod.map (LimitCoupling.restrictField D) (LimitCoupling.restrictField E))
    (X := fun (ω : (V → A) × (V → A)) (s : ↥(D \ C)) => ω.1 s.1)
    (Y := (Prod.snd : (V → A) × (V → A) → (V → A)))
    (X' := fun (q : (D → A) × (E → A)) (s : ↥(D \ C)) => q.1 ⟨s.1, s.2.1⟩)
    (Y' := (Prod.snd : (D → A) × (E → A) → (E → A)))
    (u := id) (v := LimitCoupling.restrictField E)
    ((LimitCoupling.measurable_restrictField D).prodMap
      (LimitCoupling.measurable_restrictField E))
    measurable_id (LimitCoupling.measurable_restrictField E)
    (measurable_pi_lambda _ (fun (s : ↥(D \ C)) =>
      (measurable_pi_apply (⟨s.1, s.2.1⟩ : D)).comp measurable_fst))
    measurable_snd (hX := by rfl) (hY := by rfl) (hind := hind)

/-- Restriction exactly identifies a common-visible-coordinate disagreement
with its ambient disagreement event. -/
theorem restrictCouplingLaw_disagreementReal_of_mem [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (D E : Set V) (Q : ProbabilityMeasure ((V → A) × (V → A)))
    (v : V) (hvD : v ∈ D) (hvE : v ∈ E) :
    (restrictCouplingLaw D E Q : Measure _).real
        (LimitCoupling.domainDisagreementAt (A := A) D E v hvD hvE) =
      (Q : Measure _).real (LimitCoupling.disagreementAt (A := A) v) := by
  change ((Q : Measure ((V → A) × (V → A))).map
    (Prod.map (LimitCoupling.restrictField D) (LimitCoupling.restrictField E))).real _ = _
  have hc : Measurable (fun q : (D → A) × (E → A) =>
      (q.1 ⟨v, hvD⟩, q.2 ⟨v, hvE⟩)) :=
    ((measurable_pi_apply (⟨v, hvD⟩ : D)).comp measurable_fst).prodMk
      ((measurable_pi_apply (⟨v, hvE⟩ : E)).comp measurable_snd)
  have hs : MeasurableSet {p : A × A | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hm : MeasurableSet (LimitCoupling.domainDisagreementAt (A := A) D E v hvD hvE) :=
    hs.preimage hc
  rw [map_measureReal_apply
    ((LimitCoupling.measurable_restrictField D).prodMap
      (LimitCoupling.measurable_restrictField E)) hm]
  congr 1

/-- The exact reverse transport needed after ordered weak-limit extraction.
The output lives on the original visible product and has both original
marginals, the original asymmetric independence, and every common-visible
pointwise bound. -/
theorem exists_visibleCoupling_of_exteriorCoupling [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (a₀ : A) (p q : M7.FieldLaw V A) (C : Set V) (r : V → ℝ)
    (c : LimitCoupling.ExteriorCoupling
      (p.paddedLaw a₀) (q.paddedLaw a₀) p.domain C r) :
    ∃ ν : ProbabilityMeasure ((p.domain → A) × (q.domain → A)),
      (ν : Measure ((p.domain → A) × (q.domain → A))).map Prod.fst = p.law.toMeasure ∧
      (ν : Measure ((p.domain → A) × (q.domain → A))).map Prod.snd = q.law.toMeasure ∧
      IndepFun
        (fun (z : (p.domain → A) × (q.domain → A)) (s : ↥(p.domain \ C)) =>
          z.1 ⟨s.1, s.2.1⟩) Prod.snd
        (ν : Measure ((p.domain → A) × (q.domain → A))) ∧
      ∀ (v : V) (hvD : v ∈ p.domain) (hvE : v ∈ q.domain),
        (ν : Measure ((p.domain → A) × (q.domain → A))).real
          (LimitCoupling.domainDisagreementAt (A := A) p.domain q.domain v hvD hvE) ≤ r v := by
  let ν : ProbabilityMeasure ((p.domain → A) × (q.domain → A)) :=
    restrictCouplingLaw p.domain q.domain c.law
  have hfstPM : ν.map measurable_fst.aemeasurable = p.law := by
    rw [restrictCouplingLaw_map_fst p.domain q.domain c.law (p.paddedLaw a₀) c.map_fst]
    exact LimitCoupling.restrictLaw_extendLaw a₀ p.domain p.law
  have hsndPM : ν.map measurable_snd.aemeasurable = q.law := by
    rw [restrictCouplingLaw_map_snd p.domain q.domain c.law (q.paddedLaw a₀) c.map_snd]
    exact LimitCoupling.restrictLaw_extendLaw a₀ q.domain q.law
  refine ⟨ν, congrArg ProbabilityMeasure.toMeasure hfstPM,
    congrArg ProbabilityMeasure.toMeasure hsndPM,
    restrictCouplingLaw_independent p.domain q.domain C c.law c.independent, ?_⟩
  intro v hvD hvE
  rw [restrictCouplingLaw_disagreementReal_of_mem]
  exact c.disagreement_le v


/-- A single coordinate bound which encodes all `k ≤ n` estimates.  At a
covered coordinate use the least such `k`; off every covered box use one. -/
noncomputable def boxRate (box : ℕ → Finset V) (ρ : ℕ → ℝ) (n : ℕ) (v : V) : ℝ := by
  classical
  exact if h : ∃ k, k ≤ n ∧ v ∈ box k then ρ (n - Nat.find h) else 1

@[simp] theorem boxRate_eq_one_of_not_mem {box : ℕ → Finset V}
    (hbox : Monotone box) (ρ : ℕ → ℝ) {n : ℕ} {v : V} (hv : v ∉ box n) :
    boxRate box ρ n v = 1 := by
  classical
  rw [boxRate, dif_neg]
  rintro ⟨k, hk, hvk⟩
  exact hv (hbox hk hvk)

/-- The least-cover bound implies every requested `k` bound. -/
theorem boxRate_le_rate {box : ℕ → Finset V} (_hbox : Monotone box)
    {ρ : ℕ → ℝ} (hρ : M7.RateFunction ρ) {n k : ℕ} (hk : k ≤ n)
    {v : V} (hv : v ∈ box k) : boxRate box ρ n v ≤ ρ (n - k) := by
  classical
  have hex : ∃ j, j ≤ n ∧ v ∈ box j := ⟨k, hk, hv⟩
  rw [boxRate, dif_pos hex]
  have hfind : Nat.find hex ≤ k := Nat.find_le ⟨hk, hv⟩
  exact hρ.nonincreasing (Nat.sub_le_sub_left hfind n)

/-- At an uncovered coordinate the value is literally the trivial bound one. -/
theorem boxRate_eq_one_of_no_cover {box : ℕ → Finset V} {ρ : ℕ → ℝ} {n : ℕ} {v : V}
    (h : ¬ ∃ k, k ≤ n ∧ v ∈ box k) : boxRate box ρ n v = 1 := by
  classical
  rw [boxRate, dif_neg h]

/-- At a covered coordinate the single bound is one of the original source
bounds, witnessed by a covered `k`. -/
theorem exists_boxRate_eq_rate {box : ℕ → Finset V} {ρ : ℕ → ℝ} {n : ℕ} {v : V}
    (h : ∃ k, k ≤ n ∧ v ∈ box k) :
    ∃ k, k ≤ n ∧ v ∈ box k ∧ boxRate box ρ n v = ρ (n - k) := by
  classical
  rw [boxRate, dif_pos h]
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, rfl⟩

/-- Every ambient disagreement event has mass at most one.  This is the
appropriate bound when a coordinate is not visible in both original domains;
padding does not make two fields agree when exactly one domain is invisible. -/
theorem extendCouplingLaw_disagreementReal_le_one [MeasurableSpace A]
    (a₀ : A) (D E : Set V) (Q : ProbabilityMeasure ((D → A) × (E → A))) (v : V) :
    (LimitCoupling.extendCouplingLaw a₀ D E Q : Measure _).real
      (LimitCoupling.disagreementAt (A := A) v) ≤ 1 := by
  exact measureReal_le_one

/-- Package an original visible coupling as the full-field exterior coupling
used by `LimitCoupling.nonempty_orderedLimitCouplings`. -/
noncomputable def exteriorCoupling_of_visibleCoupling [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (a₀ : A) (p q : M7.FieldLaw V A) (C : Set V) (r : V → ℝ)
    (ν : ProbabilityMeasure ((p.domain → A) × (q.domain → A)))
    (hfst : (ν : Measure ((p.domain → A) × (q.domain → A))).map Prod.fst =
      p.law.toMeasure)
    (hsnd : (ν : Measure ((p.domain → A) × (q.domain → A))).map Prod.snd =
      q.law.toMeasure)
    (hind : IndepFun
      (fun (z : (p.domain → A) × (q.domain → A)) (s : ↥(p.domain \ C)) =>
        z.1 ⟨s.1, s.2.1⟩) Prod.snd
      (ν : Measure ((p.domain → A) × (q.domain → A))))
    (hbound : ∀ (v : V) (hvD : v ∈ p.domain) (hvE : v ∈ q.domain),
      (ν : Measure ((p.domain → A) × (q.domain → A))).real
        (LimitCoupling.domainDisagreementAt (A := A) p.domain q.domain v hvD hvE) ≤ r v)
    (hlarge : ∀ v, v ∉ p.domain ∨ v ∉ q.domain → 1 ≤ r v) :
    LimitCoupling.ExteriorCoupling
      (p.paddedLaw a₀) (q.paddedLaw a₀) p.domain C r where
  law := LimitCoupling.extendCouplingLaw a₀ p.domain q.domain ν
  map_fst := by
    apply LimitCoupling.extendCouplingLaw_map_fst
    apply ProbabilityMeasure.toMeasure_injective
    exact hfst
  map_snd := by
    apply LimitCoupling.extendCouplingLaw_map_snd
    apply ProbabilityMeasure.toMeasure_injective
    exact hsnd
  independent := LimitCoupling.extendCouplingLaw_independent
    a₀ p.domain q.domain C ν hind
  disagreement_le := by
    intro v
    by_cases hvD : v ∈ p.domain
    · by_cases hvE : v ∈ q.domain
      · rw [LimitCoupling.extendCouplingLaw_disagreementReal_of_mem
          a₀ p.domain q.domain ν v hvD hvE]
        exact hbound v hvD hvE
      · exact (extendCouplingLaw_disagreementReal_le_one
          a₀ p.domain q.domain ν v).trans (hlarge v (Or.inr hvE))
    · exact (extendCouplingLaw_disagreementReal_le_one
        a₀ p.domain q.domain ν v).trans (hlarge v (Or.inl hvD))

/-- Extend one exact source-faithful local-mixing coupling to the full-field
coordinate bound required by the ordered-limit mechanism. -/
noncomputable def exteriorCoupling_of_locallyMixing_visibleCoupling
    [Countable V] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ} {n : ℕ}
    (a₀ : A) (p q : M7.FieldLaw V A)
    (hp : (box n : Set V) ⊆ p.domain) (hq : (box n : Set V) ⊆ q.domain)
    (ν : ProbabilityMeasure ((p.domain → A) × (q.domain → A)))
    (hfst : (ν : Measure ((p.domain → A) × (q.domain → A))).map Prod.fst =
      p.law.toMeasure)
    (hsnd : (ν : Measure ((p.domain → A) × (q.domain → A))).map Prod.snd =
      q.law.toMeasure)
    (hind : IndepFun (fun z => p.outsideRestriction (box n) z.1) Prod.snd
      (ν : Measure ((p.domain → A) × (q.domain → A))))
    (hne : ∀ (k : ℕ) (hk : k ≤ n) (v : V) (hv : v ∈ box k),
      (ν : Measure ((p.domain → A) × (q.domain → A))).real
        {z : (p.domain → A) × (q.domain → A) |
          z.1 ⟨v, hp (hbox hk hv)⟩ ≠ z.2 ⟨v, hq (hbox hk hv)⟩} ≤ ρ (n - k)) :
    LimitCoupling.ExteriorCoupling (p.paddedLaw a₀) (q.paddedLaw a₀)
      p.domain (box n : Set V) (boxRate box ρ n) := by
  apply exteriorCoupling_of_visibleCoupling a₀ p q (box n : Set V)
    (boxRate box ρ n) ν hfst hsnd hind
  · intro v hvD hvE
    by_cases h : ∃ k, k ≤ n ∧ v ∈ box k
    · obtain ⟨k, hk, hvk, heq⟩ := exists_boxRate_eq_rate (box := box) (ρ := ρ) h
      rw [heq]
      exact hne k hk v hvk
    · rw [boxRate_eq_one_of_no_cover h]
      exact measureReal_le_one
  · intro v hv
    have hvn : v ∉ box n := by
      intro hvn
      rcases hv with hvD | hvE
      · exact hvD (hp hvn)
      · exact hvE (hq hvn)
    rw [boxRate_eq_one_of_not_mem hbox ρ hvn]

/-- Specialization of reverse transport to the literal M7 local-mixing
predicate at one pair and one `n`.  There is no change of sample space,
symmetrization, or padded-space conclusion in the output. -/
theorem exists_locallyMixingCoupling_of_exteriorCoupling [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ} {n : ℕ}
    (a₀ : A) (p q : M7.FieldLaw V A)
    (hp : (box n : Set V) ⊆ p.domain) (hq : (box n : Set V) ⊆ q.domain)
    (r : V → ℝ)
    (c : LimitCoupling.ExteriorCoupling
      (p.paddedLaw a₀) (q.paddedLaw a₀) p.domain (box n : Set V) r)
    (hr : ∀ (k : ℕ) (_hk : k ≤ n) (v : V) (_hv : v ∈ box k), r v ≤ ρ (n - k)) :
    ∃ ν : ProbabilityMeasure ((p.domain → A) × (q.domain → A)),
      (ν : Measure ((p.domain → A) × (q.domain → A))).map Prod.fst = p.law.toMeasure ∧
      (ν : Measure ((p.domain → A) × (q.domain → A))).map Prod.snd = q.law.toMeasure ∧
      IndepFun (fun z => p.outsideRestriction (box n) z.1) Prod.snd
        (ν : Measure ((p.domain → A) × (q.domain → A))) ∧
      ∀ (k : ℕ) (hk : k ≤ n) (v : V) (hv : v ∈ box k),
        (ν : Measure ((p.domain → A) × (q.domain → A))).real
          {z : (p.domain → A) × (q.domain → A) |
            z.1 ⟨v, hp (hbox hk hv)⟩ ≠ z.2 ⟨v, hq (hbox hk hv)⟩} ≤ ρ (n - k) := by
  obtain ⟨ν, hfst, hsnd, hind, hbound⟩ :=
    exists_visibleCoupling_of_exteriorCoupling a₀ p q (box n : Set V) r c
  refine ⟨ν, hfst, hsnd, hind, ?_⟩
  intro k hk v hv
  change (ν : Measure ((p.domain → A) × (q.domain → A))).real
    (LimitCoupling.domainDisagreementAt (A := A) p.domain q.domain v
      (hp (hbox hk hv)) (hq (hbox hk hv))) ≤ ρ (n - k)
  exact (hbound v _ _).trans (hr k hk v hv)


/-- Keep every law valid at the fixed scale `n`, replacing only invalid indices
by one fixed valid reference law. -/
noncomputable def normalizeAt [MeasurableSpace A] (box : ℕ → Finset V) (n : ℕ)
    (μ : ℕ → M7.FieldLaw V A) (N i : ℕ) : M7.FieldLaw V A := by
  classical
  exact if (box n : Set V) ⊆ (μ i).domain then μ i else μ N

@[simp] theorem normalizeAt_of_valid [MeasurableSpace A]
    {box : ℕ → Finset V} {n : ℕ} {μ : ℕ → M7.FieldLaw V A} {N i : ℕ}
    (hi : (box n : Set V) ⊆ (μ i).domain) : normalizeAt box n μ N i = μ i := by
  classical
  simp [normalizeAt, hi]

@[simp] theorem normalizeAt_of_invalid [MeasurableSpace A]
    {box : ℕ → Finset V} {n : ℕ} {μ : ℕ → M7.FieldLaw V A} {N i : ℕ}
    (hi : ¬ (box n : Set V) ⊆ (μ i).domain) : normalizeAt box n μ N i = μ N := by
  classical
  simp [normalizeAt, hi]

/-- Pointwise eventual domain exhaustion gives eventual validity of each finite
box, with no monotonicity assumption on the domains themselves. -/
theorem eventually_box_domain [MeasurableSpace A] {box : ℕ → Finset V}
    {μ : ℕ → M7.FieldLaw V A} {n : ℕ}
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain) :
    ∀ᶠ i in atTop, (box n : Set V) ⊆ (μ i).domain := by
  filter_upwards [(Finset.eventually_all (box n)).2 (fun v _hv => hD v)] with i hi
  exact fun _v hv => hi _ hv

theorem exists_valid_index [MeasurableSpace A] {box : ℕ → Finset V}
    {μ : ℕ → M7.FieldLaw V A} {n : ℕ}
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain) :
    ∃ i, (box n : Set V) ⊆ (μ i).domain :=
  (eventually_box_domain (box := box) (n := n) hD).exists

/-- Every normalized index is valid, provided the reference index is valid. -/
theorem normalizeAt_domain [MeasurableSpace A] {box : ℕ → Finset V}
    {μ : ℕ → M7.FieldLaw V A} {n N i : ℕ}
    (hN : (box n : Set V) ⊆ (μ N).domain) :
    (box n : Set V) ⊆ (normalizeAt box n μ N i).domain := by
  classical
  by_cases hi : (box n : Set V) ⊆ (μ i).domain
  · rw [normalizeAt_of_valid hi]
    exact hi
  · rw [normalizeAt_of_invalid hi]
    exact hN

/-- Normalization changes only early indices. -/
theorem eventually_normalizeAt_eq [MeasurableSpace A] {box : ℕ → Finset V}
    {μ : ℕ → M7.FieldLaw V A} {n N : ℕ}
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain) :
    (fun i => normalizeAt box n μ N i) =ᶠ[atTop] μ := by
  filter_upwards [eventually_box_domain (box := box) (n := n) hD] with i hi
  exact normalizeAt_of_valid hi

/-- Consequently normalization preserves the padded weak limit. -/
theorem tendsto_paddedLaw_normalizeAt [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] {box : ℕ → Finset V}
    {μ : ℕ → M7.FieldLaw V A} {n N : ℕ} {a₀ : A}
    {π : ProbabilityMeasure (V → A)}
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain)
    (hπ : Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π)) :
    Tendsto (fun i => (normalizeAt box n μ N i).paddedLaw a₀) atTop (𝓝 π) := by
  apply hπ.congr'
  filter_upwards [eventually_normalizeAt_eq (box := box) (n := n) (N := N) hD] with i hi
  rw [hi]

/-- The normalized domains also exhaust pointwise. -/
theorem normalizeAt_exhausts [MeasurableSpace A] {box : ℕ → Finset V}
    {μ : ℕ → M7.FieldLaw V A} {n N : ℕ}
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain) :
    ∀ v : V, ∀ᶠ i in atTop, v ∈ (normalizeAt box n μ N i).domain := by
  intro v
  filter_upwards [eventually_normalizeAt_eq (box := box) (n := n) (N := N) hD,
    hD v] with i hi hvi
  rw [hi]
  exact hvi


/-- Every normalized field is literally one of the original fields, so source
local mixing applies to all normalized pairs. -/
theorem normalizeAt_mem_range [MeasurableSpace A] {box : ℕ → Finset V}
    {μ : ℕ → M7.FieldLaw V A} {n N i : ℕ} :
    normalizeAt box n μ N i ∈ Set.range μ := by
  classical
  by_cases hi : (box n : Set V) ⊆ (μ i).domain
  · exact ⟨i, (normalizeAt_of_valid hi).symm⟩
  · exact ⟨N, (normalizeAt_of_invalid hi).symm⟩

/-- A source-faithful exterior coupling for every normalized pair.  No
coupling is fabricated at an invalid early index: that index was replaced by
the valid reference law. -/
noncomputable def normalizedSourceCoupling [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ}
    {μ : ℕ → M7.FieldLaw V A} {n N : ℕ} (hn : 1 ≤ n)
    (hLM : M7.LocallyMixing box hbox (Set.range μ) ρ)
    (hN : (box n : Set V) ⊆ (μ N).domain) (a₀ : A) (i j : ℕ) :
    LimitCoupling.ExteriorCoupling
      ((normalizeAt box n μ N i).paddedLaw a₀)
      ((normalizeAt box n μ N j).paddedLaw a₀)
      (normalizeAt box n μ N i).domain (box n : Set V) (boxRate box ρ n) := by
  have hp : (box n : Set V) ⊆ (normalizeAt box n μ N i).domain :=
    normalizeAt_domain hN
  have hq : (box n : Set V) ⊆ (normalizeAt box n μ N j).domain :=
    normalizeAt_domain hN
  let h := hLM n hn
    (normalizeAt box n μ N i) (normalizeAt box n μ N j)
    normalizeAt_mem_range normalizeAt_mem_range hp hq
  let ν := Classical.choose h
  have hspec := Classical.choose_spec h
  exact exteriorCoupling_of_locallyMixing_visibleCoupling (hbox := hbox) a₀
    (normalizeAt box n μ N i) (normalizeAt box n μ N j) hp hq
    ν hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2

/-- The accepted ordered weak-limit package, instantiated only through the
normalized source couplings.  This theorem contains no new extraction or
compactness argument. -/
theorem nonempty_orderedLimitCouplings_normalizeAt [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ}
    {μ : ℕ → M7.FieldLaw V A} {n N : ℕ} (hn : 1 ≤ n)
    (hLM : M7.LocallyMixing box hbox (Set.range μ) ρ)
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain)
    (hN : (box n : Set V) ⊆ (μ N).domain) (a₀ : A)
    {π : ProbabilityMeasure (V → A)}
    (hπ : Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π)) :
    Nonempty (LimitCoupling.OrderedLimitCouplings
      (fun i => (normalizeAt box n μ N i).paddedLaw a₀) π
      (fun i => (normalizeAt box n μ N i).domain)
      (box n : Set V) (boxRate box ρ n)) := by
  let Q : ℕ → ℕ → ProbabilityMeasure ((V → A) × (V → A)) := fun i j =>
    (normalizedSourceCoupling hn hLM hN a₀ i j).law
  apply LimitCoupling.nonempty_orderedLimitCouplings
    (Q := Q) (μ := fun i => (normalizeAt box n μ N i).paddedLaw a₀)
    (ν := π) (D := fun i => (normalizeAt box n μ N i).domain)
    (C := (box n : Set V)) (r := boxRate box ρ n)
  · exact tendsto_paddedLaw_normalizeAt hD hπ
  · intro i j
    exact (normalizedSourceCoupling hn hLM hN a₀ i j).map_fst
  · intro i j
    exact (normalizedSourceCoupling hn hLM hN a₀ i j).map_snd
  · exact fun s => normalizeAt_exhausts hD s
  · intro i j
    exact (normalizedSourceCoupling hn hLM hN a₀ i j).independent
  · intro v i j
    exact (normalizedSourceCoupling hn hLM hN a₀ i j).disagreement_le v


/-- The full local-mixing conclusion on the original sequence together with the
full-field limit.  All quantifiers, visible sample types and asymmetric
independence statements are exactly those of M7.Definition 2.1. -/
theorem locallyMixing_range_union_fullFieldLaw [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ}
    (hρ : M7.RateFunction ρ) {μ : ℕ → M7.FieldLaw V A}
    (hLM : M7.LocallyMixing box hbox (Set.range μ) ρ)
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain) (a₀ : A)
    {π : ProbabilityMeasure (V → A)}
    (hπ : Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π)) :
    M7.LocallyMixing box hbox (Set.range μ ∪ {fullFieldLaw π}) ρ := by
  intro n hn p q hpM hqM hp hq
  obtain ⟨N, hN⟩ := exists_valid_index (box := box) (n := n) hD
  obtain ⟨oc⟩ := nonempty_orderedLimitCouplings_normalizeAt hn hLM hD hN a₀ hπ
  have hr : ∀ (k : ℕ) (hk : k ≤ n) (v : V) (_hv : v ∈ box k),
      boxRate box ρ n v ≤ ρ (n - k) := by
    intro k hk v hv
    exact boxRate_le_rate hbox hρ hk hv
  rcases hpM with hpM | hpM
  · obtain ⟨i, rfl⟩ := hpM
    rcases hqM with hqM | hqM
    · obtain ⟨j, rfl⟩ := hqM
      exact hLM n hn (μ i) (μ j) ⟨i, rfl⟩ ⟨j, rfl⟩ hp hq
    · have hq' : q = fullFieldLaw π := by simpa using hqM
      subst q
      have c := oc.approximant_limit i
      rw [normalizeAt_of_valid hp] at c
      exact exists_locallyMixingCoupling_of_exteriorCoupling (hbox := hbox) a₀
        (μ i) (fullFieldLaw π) hp hq (boxRate box ρ n)
        (by simpa only [paddedLaw_fullFieldLaw] using c) hr
  · have hp' : p = fullFieldLaw π := by simpa using hpM
    subst p
    rcases hqM with hqM | hqM
    · obtain ⟨j, rfl⟩ := hqM
      have c := oc.limit_approximant j
      rw [normalizeAt_of_valid hq] at c
      exact exists_locallyMixingCoupling_of_exteriorCoupling (hbox := hbox) a₀
        (fullFieldLaw π) (μ j) hp hq (boxRate box ρ n)
        (by simpa only [paddedLaw_fullFieldLaw, fullFieldLaw_domain] using c) hr
    · have hq' : q = fullFieldLaw π := by simpa using hqM
      subst q
      exact exists_locallyMixingCoupling_of_exteriorCoupling (hbox := hbox) a₀
        (fullFieldLaw π) (fullFieldLaw π) hp hq (boxRate box ρ n)
        (by simpa only [paddedLaw_fullFieldLaw, fullFieldLaw_domain] using oc.limit_limit) hr


/-- Proposition 2.2 for general exhausting boxes, with M7's all-padding weak
convergence retained explicitly in the conclusion. -/
theorem exists_probabilityMeasure_tendsto_all_padding_and_locallyMixing
    [Countable V] [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ}
    (hρ : M7.RateFunction ρ) (hcover : ∀ v : V, ∃ k, v ∈ box k)
    (μ : ℕ → M7.FieldLaw V A)
    (hLM : M7.LocallyMixing box hbox (Set.range μ) ρ)
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain) :
    ∃ π : ProbabilityMeasure (V → A),
      (∀ a₀ : A, Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π)) ∧
      M7.LocallyMixing box hbox (Set.range μ ∪ {fullFieldLaw π}) ρ := by
  classical
  obtain ⟨π, hπ⟩ := M7.exists_probabilityMeasure_tendsto_all_padding
    hρ hcover μ hLM hD
  refine ⟨π, hπ, ?_⟩
  let a₀ : A := Classical.choice (inferInstance : Nonempty A)
  exact locallyMixing_range_union_fullFieldLaw hρ hLM hD a₀ (hπ a₀)

/-- The original integer-box form of Ray–Spinka Proposition 2.2. -/
theorem raySpinka_proposition_2_2 [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {d : ℕ} {ρ : ℕ → ℝ} (hρ : M7.RateFunction ρ)
    (μ : ℕ → M7.FieldLaw (Fin d → ℤ) A)
    (hLM : M7.LocallyMixing (M7.integerBox d) (M7.integerBox_mono d)
      (Set.range μ) ρ)
    (hD : ∀ v : Fin d → ℤ, ∀ᶠ i in atTop, v ∈ (μ i).domain) :
    ∃ π : ProbabilityMeasure ((Fin d → ℤ) → A),
      (∀ a₀ : A, Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π)) ∧
      M7.LocallyMixing (M7.integerBox d) (M7.integerBox_mono d)
        (Set.range μ ∪ {fullFieldLaw π}) ρ := by
  exact exists_probabilityMeasure_tendsto_all_padding_and_locallyMixing
    hρ (M7.exists_integerBox_cover d) μ hLM hD

end
end SquareIce.RaySpinka.VisibleRestriction
