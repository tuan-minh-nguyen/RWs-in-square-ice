import SquareIce.Probability.ContinuousCorrectedNaturalOptionalSampling

/-!
# Finite-grid stopping times of the actual continuous corrected path

The first hitting time of a measurable complex target on an arbitrary finite time
grid is a bounded countable-valued stopping time for the path filtration.  The
terminal value is used when no grid point hits the target.  No right-continuity
of the filtration is needed because only the finite grid is inspected.

We then delay this stopping time by a deterministic nonnegative lag, while
keeping it below a common terminal horizon.  Optional sampling therefore gives
an exact raw stopped-increment second-moment identity for the literal continuous
corrected square-ice trajectory.  Both values contain their unfinished current
correction.  No arrival completion, bracket convergence, Aldous condition or
small-lag statistical estimate is asserted.
-/

open Filter Function MeasurableSpace MeasureTheory Set
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

/-- First grid hitting time of `A`, with terminal fallback `T`.  `Finset.min`
is `⊤` on the empty set, so the outer minimum gives exactly the fallback in
that case. -/
noncomputable def finiteGridHittingTime (X : ℝ≥0 → Ω → ℂ) (A : Set ℂ)
    (T : ℝ≥0) (grid : Finset ℝ≥0) (z : Ω) : WithTop ℝ≥0 := by
  classical
  exact min (T : WithTop ℝ≥0) (grid.filter fun s => X s z ∈ A).min

/-- The grid hitting time is bounded by its terminal fallback. -/
theorem finiteGridHittingTime_le (X : ℝ≥0 → Ω → ℂ) (A : Set ℂ)
    (T : ℝ≥0) (grid : Finset ℝ≥0) (z : Ω) :
    finiteGridHittingTime X A T grid z ≤ (T : WithTop ℝ≥0) :=
  min_le_left _ _

/-- If no grid value hits the target, the hitting time is exactly `T`. -/
theorem finiteGridHittingTime_eq_of_forall_not_mem
    (X : ℝ≥0 → Ω → ℂ) (A : Set ℂ) (T : ℝ≥0) (grid : Finset ℝ≥0) (z : Ω)
    (hz : ∀ s ∈ grid, X s z ∉ A) :
    finiteGridHittingTime X A T grid z = (T : WithTop ℝ≥0) := by
  classical
  have hempty : grid.filter (fun s => X s z ∈ A) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    exact (hz s (Finset.mem_filter.mp hs).1) (Finset.mem_filter.mp hs).2
  rw [finiteGridHittingTime, hempty, Finset.min_empty, min_eq_left le_top]

/-- A hit at a grid point bounds the hitting time by that point. -/
theorem finiteGridHittingTime_le_of_mem
    (X : ℝ≥0 → Ω → ℂ) (A : Set ℂ) (T : ℝ≥0) {grid : Finset ℝ≥0}
    {s : ℝ≥0} (hs : s ∈ grid) {z : Ω} (hz : X s z ∈ A) :
    finiteGridHittingTime X A T grid z ≤ (s : WithTop ℝ≥0) := by
  classical
  exact (min_le_right _ _).trans (Finset.min_le (Finset.mem_filter.mpr ⟨hs, hz⟩))

/-- The construction is genuinely path-dependent whenever one path hits at
`s < T` and another path has no grid hit. -/
theorem finiteGridHittingTime_ne_of_mem_of_forall_not_mem
    (X : ℝ≥0 → Ω → ℂ) (A : Set ℂ) (T : ℝ≥0) {grid : Finset ℝ≥0}
    {s : ℝ≥0} (hs : s ∈ grid) {z w : Ω} (hz : X s z ∈ A)
    (hw : ∀ r ∈ grid, X r w ∉ A) (hsT : s < T) :
    finiteGridHittingTime X A T grid z ≠ finiteGridHittingTime X A T grid w := by
  rw [finiteGridHittingTime_eq_of_forall_not_mem X A T grid w hw]
  exact ne_of_lt ((finiteGridHittingTime_le_of_mem X A T hs hz).trans_lt
    (WithTop.coe_lt_coe.mpr hsT))

/-- The exact order characterization used to prove the stopping property. -/
theorem finiteGridHittingTime_le_iff
    (X : ℝ≥0 → Ω → ℂ) (A : Set ℂ) (T : ℝ≥0) (grid : Finset ℝ≥0)
    (z : Ω) (t : ℝ≥0) :
    finiteGridHittingTime X A T grid z ≤ (t : WithTop ℝ≥0) ↔
      (T : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∨
        ∃ s ∈ grid, (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧ X s z ∈ A := by
  classical
  constructor
  · intro h
    let hits := grid.filter fun s => X s z ∈ A
    change min (T : WithTop ℝ≥0) hits.min ≤ (t : WithTop ℝ≥0) at h
    by_cases hTm : (T : WithTop ℝ≥0) ≤ hits.min
    · apply Or.inl
      rw [min_eq_left hTm] at h
      exact h
    · apply Or.inr
      have hne : hits.Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.min_empty] at hTm
        exact hTm le_top
      obtain ⟨s, hsmin⟩ := Finset.min_of_nonempty hne
      have hsmem : s ∈ hits := Finset.mem_of_min hsmin
      have hmin : hits.min ≤ (t : WithTop ℝ≥0) := by
        rw [min_eq_right (le_of_not_ge hTm)] at h
        exact h
      refine ⟨s, (Finset.mem_filter.mp hsmem).1, ?_, (Finset.mem_filter.mp hsmem).2⟩
      rw [← hsmin]
      exact hmin
  · rintro (hT | ⟨s, hs, hst, hhit⟩)
    · exact (finiteGridHittingTime_le X A T grid z).trans hT
    · exact (finiteGridHittingTime_le_of_mem X A T hs hhit).trans hst

/-- The range is contained in the finite set consisting of `T` and the coerced
grid.  In particular it is countable, as required by continuous-time optional
sampling. -/
theorem countable_range_finiteGridHittingTime
    (X : ℝ≥0 → Ω → ℂ) (A : Set ℂ) (T : ℝ≥0) (grid : Finset ℝ≥0) :
    (Set.range (finiteGridHittingTime X A T grid)).Countable := by
  classical
  let values : Set (WithTop ℝ≥0) :=
    insert (T : WithTop ℝ≥0) ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' (grid : Set ℝ≥0))
  have hvalues : values.Finite :=
    Set.Finite.insert _ (Set.Finite.image _ grid.finite_toSet)
  apply hvalues.countable.mono
  rintro u ⟨z, rfl⟩
  by_cases hT : (T : WithTop ℝ≥0) ≤
      (grid.filter fun s => X s z ∈ A).min
  · left
    simp only [finiteGridHittingTime, min_eq_left hT]
  · right
    have hne : (grid.filter fun s => X s z ∈ A).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.min_empty] at hT
      exact hT le_top
    obtain ⟨s, hsmin⟩ := Finset.min_of_nonempty hne
    have hsmem := Finset.mem_of_min hsmin
    refine ⟨s, (Finset.mem_filter.mp hsmem).1, ?_⟩
    have hst : (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := by
      rw [← hsmin]
      exact le_of_not_ge hT
    simp only [finiteGridHittingTime, hsmin]
    exact (min_eq_right hst).symm

/-- First hitting on a finite grid is a stopping time for any filtration to
which the sampled complex process is strongly adapted. -/
theorem isStoppingTime_finiteGridHittingTime
    {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
    (X : ℝ≥0 → Ω → ℂ) (hX : StronglyAdapted ℱ X)
    (A : Set ℂ) (hA : MeasurableSet A) (T : ℝ≥0) (grid : Finset ℝ≥0) :
    IsStoppingTime ℱ (finiteGridHittingTime X A T grid) := by
  classical
  intro t
  by_cases hT : (T : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)
  · have huniv : {z | finiteGridHittingTime X A T grid z ≤ (t : WithTop ℝ≥0)} =
        Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      exact (finiteGridHittingTime_le X A T grid z).trans hT
    rw [huniv]
    exact MeasurableSet.univ
  · have hset : {z | finiteGridHittingTime X A T grid z ≤ (t : WithTop ℝ≥0)} =
        ⋃ s ∈ grid.filter (fun s => s ≤ t), X s ⁻¹' A := by
      ext z
      rw [Set.mem_ofPred_eq, finiteGridHittingTime_le_iff]
      simp only [Set.mem_iUnion, Finset.mem_filter, Set.mem_preimage]
      constructor
      · rintro (h | ⟨s, hs, hst, hhit⟩)
        · exact (hT h).elim
        · exact ⟨s, ⟨hs, WithTop.coe_le_coe.mp hst⟩, hhit⟩
      · rintro ⟨s, ⟨hs, hst⟩, hhit⟩
        exact Or.inr ⟨s, hs, WithTop.coe_le_coe.mpr hst, hhit⟩
    rw [hset]
    apply MeasurableSet.biUnion (grid.filter fun s => s ≤ t).countable_toSet
    intro s hs
    have hst : s ≤ t := (Finset.mem_filter.mp hs).2
    exact ℱ.mono hst _ ((hX s).measurable hA)

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

/-- A deterministic nonnegative lag preserves the stopping-time property on
`ℝ≥0`.  Mathlib's more general `add_const` requires an additive group and hence
does not apply to nonnegative time. -/
theorem _root_.MeasureTheory.IsStoppingTime.add_nnreal
    {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (δ : ℝ≥0) :
    IsStoppingTime ℱ (fun z => τ z + (δ : WithTop ℝ≥0)) := by
  intro t
  by_cases hδt : δ ≤ t
  · have hset : {z | τ z + (δ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
        {z | τ z ≤ ((t - δ : ℝ≥0) : WithTop ℝ≥0)} := by
      ext z
      cases hz : τ z with
      | top =>
          simp only [hz, Set.mem_ofPred_eq, top_add, top_le_iff, WithTop.coe_ne_top]
      | coe a =>
          simp only [Set.mem_ofPred_eq, hz, ← WithTop.coe_add, WithTop.coe_le_coe]
          constructor
          · intro h
            exact le_tsub_of_add_le_right h
          · intro h
            exact add_le_of_le_tsub_right_of_le hδt h
    rw [hset]
    exact ℱ.mono tsub_le_self _ (hτ (t - δ))
  · have hempty : {z | τ z + (δ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      apply hδt
      have hle : (δ : WithTop ℝ≥0) ≤ τ z + (δ : WithTop ℝ≥0) := by
        exact le_add_of_nonneg_left (by exact zero_le)
      exact WithTop.coe_le_coe.mp (hle.trans hz)
    rw [hempty]
    exact @MeasurableSet.empty Ω (ℱ t)

/-- The finite-grid hitting construction specialized to the literal natural
continuous corrected trajectory. -/
noncomputable def correctedFiniteGridHittingTime
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (T : ℝ≥0) (grid : Finset ℝ≥0) : QuenchedSpace → WithTop ℝ≥0 :=
  finiteGridHittingTime (fun (t : ℝ≥0) (z : QuenchedSpace) =>
    continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ)) A T grid

/-- The specialized grid hitting time is a genuine stopping time of the
corrected trajectory's own coordinate-generated filtration. -/
theorem isStoppingTime_correctedFiniteGridHittingTime
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (T : ℝ≥0) (grid : Finset ℝ≥0) :
    IsStoppingTime (correctedNaturalFiltration i F ω start)
      (correctedFiniteGridHittingTime i F ω start A T grid) := by
  exact isStoppingTime_finiteGridHittingTime _
    (stronglyAdapted_realized_continuousCorrectedProcess i F ω start) A hA T grid

/-- The physical grid stopping time has countable (indeed finite) range. -/
theorem countable_range_correctedFiniteGridHittingTime
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (T : ℝ≥0) (grid : Finset ℝ≥0) :
    (Set.range (correctedFiniteGridHittingTime i F ω start A T grid)).Countable :=
  countable_range_finiteGridHittingTime _ A T grid

/-- The physical grid stopping time is bounded by its terminal fallback. -/
theorem correctedFiniteGridHittingTime_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (T : ℝ≥0) (grid : Finset ℝ≥0) (z : QuenchedSpace) :
    correctedFiniteGridHittingTime i F ω start A T grid z ≤ (T : WithTop ℝ≥0) :=
  finiteGridHittingTime_le _ A T grid z

/-- **Raw nonterminal-lag identity for the actual continuous corrected path.**
If the grid fallback plus the deterministic lag is below `T`, optional sampling
applies to `τ` and `τ + δ`.  This is not a completed-arrival statement. -/
theorem integral_normSq_correctedFiniteGridHitting_add
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0)
    (δ T : ℝ≥0) (hST : S + δ ≤ T) :
    (∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ))
        (fun z => correctedFiniteGridHittingTime i F ω start A S grid z +
          (δ : WithTop ℝ≥0)) z -
      stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ))
        (correctedFiniteGridHittingTime i F ω start A S grid) z)
      ∂independentQuenchedLaw ω start) =
    (∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ))
        (fun z => correctedFiniteGridHittingTime i F ω start A S grid z +
          (δ : WithTop ℝ≥0)) z) ∂independentQuenchedLaw ω start) -
    ∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ))
        (correctedFiniteGridHittingTime i F ω start A S grid) z)
      ∂independentQuenchedLaw ω start := by
  let τ := correctedFiniteGridHittingTime i F ω start A S grid
  have hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ :=
    isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA S grid
  have hτδ : IsStoppingTime (correctedNaturalFiltration i F ω start)
      (fun z => τ z + (δ : WithTop ℝ≥0)) := hτ.add_nnreal δ
  have hτcount : (Set.range τ).Countable :=
    countable_range_correctedFiniteGridHittingTime i F ω start A S grid
  have hτδcount : (Set.range (fun z => τ z + (δ : WithTop ℝ≥0))).Countable := by
    have himage := hτcount.image (fun u => u + (δ : WithTop ℝ≥0))
    simpa only [← Set.range_comp, Function.comp_def] using himage
  have hτδT : ∀ z, τ z + (δ : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := by
    intro z
    calc
      τ z + (δ : WithTop ℝ≥0) ≤ (S : WithTop ℝ≥0) + (δ : WithTop ℝ≥0) :=
        add_le_add_left (correctedFiniteGridHittingTime_le i F ω start A S grid z) _
      _ = ((S + δ : ℝ≥0) : WithTop ℝ≥0) := (WithTop.coe_add S δ).symm
      _ ≤ (T : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hST
  exact integral_normSq_stoppedValue_realizedContinuousCorrectedProcess_sub
    i F ω start hτ hτδ
    (fun z => le_add_of_nonneg_right (by exact zero_le))
    hτδT hτcount hτδcount

/-- The same raw delayed increment has a terminal second-moment envelope.  The
estimate deliberately makes no vanishing-as-`δ ↓ 0` claim: the remaining
Aldous/small-lag statistical input is still open. -/
theorem integral_normSq_correctedFiniteGridHitting_add_le_terminal
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0)
    (δ T : ℝ≥0) (hST : S + δ ≤ T) :
    (∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ))
        (fun z => correctedFiniteGridHittingTime i F ω start A S grid z +
          (δ : WithTop ℝ≥0)) z -
      stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ))
        (correctedFiniteGridHittingTime i F ω start A S grid) z)
      ∂independentQuenchedLaw ω start) ≤
    ∫ z, Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (T : ℝ)) ∂independentQuenchedLaw ω start := by
  let τ := correctedFiniteGridHittingTime i F ω start A S grid
  have hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ :=
    isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA S grid
  have hτδ : IsStoppingTime (correctedNaturalFiltration i F ω start)
      (fun z => τ z + (δ : WithTop ℝ≥0)) := hτ.add_nnreal δ
  have hτcount : (Set.range τ).Countable :=
    countable_range_correctedFiniteGridHittingTime i F ω start A S grid
  have hτδcount : (Set.range (fun z => τ z + (δ : WithTop ℝ≥0))).Countable := by
    have himage := hτcount.image (fun u => u + (δ : WithTop ℝ≥0))
    simpa only [← Set.range_comp, Function.comp_def] using himage
  have hτδT : ∀ z, τ z + (δ : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := by
    intro z
    calc
      τ z + (δ : WithTop ℝ≥0) ≤ (S : WithTop ℝ≥0) + (δ : WithTop ℝ≥0) :=
        add_le_add_left (correctedFiniteGridHittingTime_le i F ω start A S grid z) _
      _ = ((S + δ : ℝ≥0) : WithTop ℝ≥0) := (WithTop.coe_add S δ).symm
      _ ≤ (T : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hST
  calc
    _ = (∫ z, Complex.normSq (stoppedValue
          (fun (t : ℝ≥0) (z : QuenchedSpace) =>
            continuousCorrectedProcess (realizedJumpClock z.1)
              i F ω start z.2 (t : ℝ))
          (fun z => τ z + (δ : WithTop ℝ≥0)) z)
        ∂independentQuenchedLaw ω start) -
      ∫ z, Complex.normSq (stoppedValue
          (fun (t : ℝ≥0) (z : QuenchedSpace) =>
            continuousCorrectedProcess (realizedJumpClock z.1)
              i F ω start z.2 (t : ℝ)) τ z)
        ∂independentQuenchedLaw ω start :=
      integral_normSq_correctedFiniteGridHitting_add
        i F ω start A hA S grid δ T hST
    _ ≤ ∫ z, Complex.normSq (stoppedValue
          (fun (t : ℝ≥0) (z : QuenchedSpace) =>
            continuousCorrectedProcess (realizedJumpClock z.1)
              i F ω start z.2 (t : ℝ))
          (fun z => τ z + (δ : WithTop ℝ≥0)) z)
        ∂independentQuenchedLaw ω start := by
      apply sub_le_self
      exact integral_nonneg (fun z => Complex.normSq_nonneg _)
    _ ≤ _ := integral_normSq_stoppedValue_realizedContinuousCorrectedProcess_le
      i F ω start hτδ hτδT hτδcount

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
