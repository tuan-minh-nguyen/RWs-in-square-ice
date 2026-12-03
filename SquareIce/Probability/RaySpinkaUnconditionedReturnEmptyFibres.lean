import SquareIce.Probability.RaySpinkaUnconditionedStoppedReturn

set_option warningAsError true

/-!
# Empty return fibres in the unconditioned stopped-return estimate

The normalized uniform law and its reflection argument are needed only on a
nonempty surviving fibre.  On an empty fibre the projected history has zero
mass under the complete interior law, so the return inequality is immediate.
This removes the non-source assumption that every corrected return fibre is
nonempty.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.UnconditionedReturnEmptyFibres

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.Cor43GenuineProbability
open SquareIce.RaySpinka.Cor43SourceGeometry
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.UnconditionedStoppedReturn
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- An empty corrected-return fibre has zero projected return-history mass.
The right-hand side needs no nonnegativity or normalization hypothesis beyond
the probability axioms on the complete interior law. -/
theorem probability_returnHistory_mul_le_returnSuccess_of_isEmpty
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (j b : ℕ)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    (hempty : IsEmpty (SurvivingExtension γ a 0 h0
      (2 * zeroHeightReturnIndex j))) :
    (1 / (2 * Real.sqrt (b + 2))) *
        Coupling.probability (interiorUniformLaw γ a 0)
          (returnHistoryEvent B γ a h0 j) ≤
      Coupling.probability (interiorUniformLaw γ a 0)
        (returnSuccessEvent B γ a h0 j) := by
  let _ : Fintype (SurvivingExtension γ a 0 h0
    (2 * zeroHeightReturnIndex j)) :=
    survivingExtensionFintype γ a 0 h0 (2 * zeroHeightReturnIndex j)
  have hhist : returnHistoryEvent B γ a h0 j = ∅ := by
    ext h
    constructor
    · intro hh
      obtain ⟨hs, _hfibre⟩ := hh
      exact (hempty.false ⟨h, hs⟩).elim
    · intro hh
      simp only [Set.mem_empty_iff_false] at hh
  rw [hhist]
  have hzero : Coupling.probability (interiorUniformLaw γ a 0)
      (∅ : Set (InteriorExtension γ a 0)) = 0 := by
    simp [Coupling.probability]
  rw [hzero, mul_zero]
  exact Coupling.probability_nonneg _ _

/-- One projected return-history fibre has the source central-binomial return
factor after exact reweighting, without supposing that the fibre is nonempty.
Reflection geometry is required only in the nonempty case. -/
theorem probability_returnHistory_mul_le_returnSuccess
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (j b : ℕ) (hjb : j ≤ b)
    (hgeom : Nonempty (SurvivingExtension γ a 0 h0
      (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry γ a ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)] :
    (1 / (2 * Real.sqrt (b + 2))) *
        Coupling.probability (interiorUniformLaw γ a 0)
          (returnHistoryEvent B γ a h0 j) ≤
      Coupling.probability (interiorUniformLaw γ a 0)
        (returnSuccessEvent B γ a h0 j) := by
  let _ : Fintype (SurvivingExtension γ a 0 h0
    (2 * zeroHeightReturnIndex j)) :=
    survivingExtensionFintype γ a 0 h0 (2 * zeroHeightReturnIndex j)
  cases isEmpty_or_nonempty (SurvivingExtension γ a 0 h0
      (2 * zeroHeightReturnIndex j)) with
  | inl hempty =>
      exact probability_returnHistory_mul_le_returnSuccess_of_isEmpty
        B γ a h0 j b hempty
  | inr hnonempty =>
      let _ : Nonempty (SurvivingExtension γ a 0 h0
        (2 * zeroHeightReturnIndex j)) := hnonempty
      exact UnconditionedStoppedReturn.probability_returnHistory_mul_le_returnSuccess
        B γ a ha h0 j b hjb (hgeom hnonempty)

/-- **Unconditioned stopped-law global return with literal fibre
applicability.**  Empty corrected-return fibres contribute zero history mass;
only nonempty fibres require reflection geometry.  There is no uniform
nonemptiness assumption and no conditioning of the final law on survival. -/
theorem probability_boundedGood_exactZeroFirstInsideOnInterior_uniform_lower
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n b : ℕ)
    (hdepth : ∀ j ≤ b, 2 * zeroHeightReturnIndex j ≤ n)
    (hgeom : ∀ j ≤ b, Nonempty (SurvivingExtension γ a 0 h0
      (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry γ a ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    (hgood : 1 / 2 ≤ Coupling.probability (interiorUniformLaw γ a 0)
      {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h)}) :
    1 / (4 * Real.sqrt (b + 2)) ≤
      Coupling.probability (interiorUniformLaw γ a 0)
        {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h} := by
  classical
  let μ := interiorUniformLaw γ a 0
  let S : ℕ → Set (InteriorExtension γ a 0) := fun j => returnHistoryEvent B γ a h0 j
  let T : ℕ → Set (InteriorExtension γ a 0) := fun j => returnSuccessEvent B γ a h0 j
  let U : Set (InteriorExtension γ a 0) := {h | ∃ j ≤ b, h ∈ S j}
  let V : Set (InteriorExtension γ a 0) := {h | ∃ j ≤ b, h ∈ T j}
  let G : Set (InteriorExtension γ a 0) :=
    {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h)}
  let Z : Set (InteriorExtension γ a 0) :=
    {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h}
  have hdisjointS (h) (i j : ℕ) (hij : i ≠ j) (hi : h ∈ S i) (hj : h ∈ S j) : False := by
    have hkey : ∀ i' j' : ℕ, i' < j' → h ∈ S i' → h ∈ S j' → False := by
      intro i' j' hlt hi' hj'
      change h ∈ returnHistoryEvent B γ a h0 i' at hi'
      change h ∈ returnHistoryEvent B γ a h0 j' at hj'
      obtain ⟨_, hi'⟩ := hi'
      obtain ⟨_, hj'⟩ := hj'
      let root := interiorRoot γ a 0 h0 h
      let mi := 2 * zeroHeightReturnIndex i'
      let mj := 2 * zeroHeightReturnIndex j'
      let L := genuineEssentialTrace mj root
      change firstInsideIndex? B (essentialDomains
        (genuineEssentialTrace mi root)) = some i' at hi'
      change firstInsideIndex? B (essentialDomains L) = some j' at hj'
      have hm : mi ≤ mj := by
        dsimp [mi, mj]
        rw [two_mul_zeroHeightReturnIndex, two_mul_zeroHeightReturnIndex]
        exact zeroHeightWalkLength_mono hlt
      have htake : L.take mi = genuineEssentialTrace mi root :=
        genuineEssentialTrace_take_of_le hm
      have hp : firstInsideIndex? B ((essentialDomains L).take mi) = some i' := by
        rw [show (essentialDomains L).take mi = essentialDomains (L.take mi) by
          exact List.map_take.symm, htake]
        exact hi'
      have heq : i' = j' := firstInsideIndex?_eq_of_take hj' hp
      exact (Nat.ne_of_lt hlt) heq
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact hkey i j hlt hi hj
    · exact hkey j i hlt hj hi
  have hTS (j : ℕ) : T j ⊆ S j := by
    intro h hh
    change h ∈ returnSuccessEvent B γ a h0 j at hh
    change h ∈ returnHistoryEvent B γ a h0 j
    obtain ⟨hs, hfirst, _hr⟩ := hh
    exact ⟨hs, hfirst⟩
  have hdisjointT (h) (i j : ℕ) (hij : i ≠ j) (hi : h ∈ T i) (hj : h ∈ T j) : False :=
    hdisjointS h i j hij (hTS i hi) (hTS j hj)
  have hsumU : Coupling.probability μ U =
      ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (S j) :=
    probability_eq_sum_of_bounded_partition μ S U b (fun _ => Iff.rfl) hdisjointS
  have hsumV : Coupling.probability μ V =
      ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (T j) :=
    probability_eq_sum_of_bounded_partition μ T V b (fun _ => Iff.rfl) hdisjointT
  have hGU : G ⊆ U := by
    intro h hh
    obtain ⟨j, hjb, hgj⟩ := hh
    exact ⟨j, hjb, mem_returnHistoryEvent_of_good B γ a h0 hgj⟩
  have hVZ : V ⊆ Z := by
    intro h hh
    obtain ⟨j, hjb, hj⟩ := hh
    exact hasExactZeroFirstInsideOnInterior_of_returnSuccessEvent
      B γ a h0 (hdepth j hjb) hj
  have hgood' : 1 / 2 ≤ Coupling.probability μ G := by simpa [G, μ] using hgood
  have hterm (j : ℕ) (hj : j ∈ Finset.range (b + 1)) :
      (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ (S j) ≤
        Coupling.probability μ (T j) := by
    have hjb : j ≤ b := by
      have hlt := Finset.mem_range.mp hj
      omega
    exact probability_returnHistory_mul_le_returnSuccess
      B γ a ha h0 j b hjb (hgeom j hjb)
  have hc : (0 : ℝ) ≤ 1 / (2 * Real.sqrt (b + 2)) := by positivity
  calc
    1 / (4 * Real.sqrt (b + 2)) =
        (1 / (2 * Real.sqrt (b + 2))) * (1 / 2 : ℝ) := by ring
    _ ≤ (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ G :=
      mul_le_mul_of_nonneg_left hgood' hc
    _ ≤ (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ U :=
      mul_le_mul_of_nonneg_left (Coupling.probability_mono hGU) hc
    _ = (1 / (2 * Real.sqrt (b + 2))) *
        ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (S j) := by rw [hsumU]
    _ = ∑ j ∈ Finset.range (b + 1),
        (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ (S j) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (T j) :=
      Finset.sum_le_sum hterm
    _ = Coupling.probability μ V := hsumV.symm
    _ ≤ Coupling.probability μ Z := Coupling.probability_mono hVZ
    _ = Coupling.probability (interiorUniformLaw γ a 0)
        {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h} := rfl

/-- The source's complete stopped loop-count event, written with its actual
`N = insideCount` and `N' = outsideCount`.  In particular this does not assert
`M ≤ b+2`, fixed-fuel survival, enclosure of the test box, or a scale gate. -/
def CompleteSourceLoopCountEvent (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (b : ℕ) (h : InteriorExtension γ a 0) : Prop :=
  ∃ F, IsStoppedTrace F (interiorRoot γ a 0 h0 h) ∧
    2 ≤ insideCount B (genuineDomainTrace F (interiorRoot γ a 0 h0 h)) ∧
    outsideCount B (genuineDomainTrace F (interiorRoot γ a 0 h0 h)) ≤ b

/-- On a stopped nested trace, `{N ≥ 2, N' ≤ b}` is exactly the complete
bounded good history.  The outside count is the first-inside index; no global
bound on `M = N+N'` is imposed. -/
theorem completeSourceLoopCountEvent_iff_completeBoundedGood
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (b : ℕ) (h : InteriorExtension γ a 0) :
    CompleteSourceLoopCountEvent B γ a h0 b h ↔
      CompleteBoundedGoodCor43History B γ a h0 b h := by
  let root := interiorRoot γ a 0 h0 h
  constructor
  · rintro ⟨F, hs, hN, hN'⟩
    let D := genuineDomainTrace F root
    have hn : NestedDomainChain D := genuineDomainTrace_nested F root
    cases hfirst : firstInsideIndex? B D with
    | none =>
        have hzero : insideCount B D = 0 :=
          insideCount_eq_zero_of_firstInsideIndex_none hfirst
        change 2 ≤ insideCount B D at hN
        omega
    | some j =>
        have hout : outsideCount B D = j := outsideCount_eq_firstInsideIndex hn hfirst
        refine ⟨F, hs, j, ?_, ?_⟩
        · change outsideCount B D ≤ b at hN'
          omega
        · change firstInsideIndex? B D = some j ∧ 2 ≤ insideCount B D
          exact ⟨hfirst, hN⟩
  · rintro ⟨F, hs, j, hjb, hgood⟩
    refine ⟨F, hs, hgood.2, ?_⟩
    have hout := outsideCount_eq_firstInsideIndex
      (genuineDomainTrace_nested F root) hgood.1
    change outsideCount B (genuineDomainTrace F root) ≤ b
    omega

/-- Literal `DomainData` consumer at `returnDepth = loopCountBound + 2`.
Its statistical premise is the source's complete stopped `{N ≥ 2, N' ≤ b}`
event.  The former uniform survival-fibre nonemptiness premise is gone, and
reflection geometry is asked only for a nonempty corrected-return fibre. -/
theorem probability_sourceDomain_unconditioned_stopped_returnDepth_exactZeroFirstInside_uniform_lower
    {K a s : ℕ} (G : DomainData v K a s) (C : ℕ)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    (hgeom : ∀ j ≤ loopCountBound G C, Nonempty (SurvivingExtension G.current a0 0 h0
      (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry G.current a0 ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension G.current a0 0)] [Nonempty (InteriorExtension G.current a0 0)]
    (hgood : 1 / 2 ≤ Coupling.probability (interiorUniformLaw G.current a0 0)
      {h | CompleteSourceLoopCountEvent (testBox G) G.current a0 h0
        (loopCountBound G C) h}) :
    1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
      Coupling.probability (interiorUniformLaw G.current a0 0)
        {h | HasExactZeroFirstInsideOnInterior (testBox G) G.current a0 h0
          (returnDepth G C) h} := by
  have hgoodComplete : 1 / 2 ≤ Coupling.probability (interiorUniformLaw G.current a0 0)
      {h | CompleteBoundedGoodCor43History (testBox G) G.current a0 h0
        (loopCountBound G C) h} := by
    apply hgood.trans
    apply Coupling.probability_mono
    intro h hh
    exact (completeSourceLoopCountEvent_iff_completeBoundedGood
      (testBox G) G.current a0 h0 (loopCountBound G C) h).mp hh
  have hgoodB : 1 / 2 ≤ Coupling.probability (interiorUniformLaw G.current a0 0)
      {h | BoundedGoodCor43History (testBox G) (loopCountBound G C)
        (stageHistory (testBox G) G.current a0 0 h0 (returnDepth G C) h)} := by
    apply hgoodComplete.trans
    apply Coupling.probability_mono
    intro h hh
    exact boundedGood_stageHistory_of_completeBoundedGood (testBox G) G.current a0 h0
      (by unfold returnDepth; omega) hh
  apply probability_boundedGood_exactZeroFirstInsideOnInterior_uniform_lower
    (testBox G) G.current a0 ha h0 (returnDepth G C) (loopCountBound G C)
    _ hgeom hgoodB
  intro j hj
  simpa only [two_mul_zeroHeightReturnIndex] using returnDepth_spec G C j hj

/-- The initial alternating-boundary-law client with the source's complete
`N,N'` event.  Both the statistical premise and the conclusion live on the
actual `uniformHeight01Law`; surviving fibres occur only inside the proof. -/
theorem probability_initialHeight01_sourceLoopCount_exactZeroFirstInside_uniform_lower
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (hD : FiniteSimplyConnected γ.enclosed)
    (h0 : (0 : ℤ) % 2 = 0) (n b : ℕ) (hbn : b + 2 ≤ n)
    (hdepth : ∀ j ≤ b, 2 * zeroHeightReturnIndex j ≤ n)
    (hgeom : ∀ j ≤ b, Nonempty (SurvivingExtension γ a 0 h0
      (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry γ a ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    [Fintype (Height01 γ.enclosed)]
    (hgood : 1 / 2 ≤ Coupling.probability (uniformHeight01Law γ.enclosed hD)
      ((initialInteriorEquiv γ a ha hγ) ⁻¹'
        {h | CompleteSourceLoopCountEvent B γ a h0 b h})) :
    1 / (4 * Real.sqrt (b + 2)) ≤
      Coupling.probability (uniformHeight01Law γ.enclosed hD)
        ((initialInteriorEquiv γ a ha hγ) ⁻¹'
          {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h}) := by
  let _ : Nonempty (Height01 γ.enclosed) :=
    ⟨(heightColorEquiv γ.enclosed hD).symm
      (alternatingSquareLatticeColoring γ.enclosed (by decide))⟩
  let e := initialInteriorEquiv γ a ha hγ
  have hmap : (uniformHeight01Law γ.enclosed hD).map e = interiorUniformLaw γ a 0 :=
    uniformHeight01Law_map_initialInteriorEquiv γ a ha hγ hD
  have hprobSource := probability_comp_of_map (uniformHeight01Law γ.enclosed hD)
    (interiorUniformLaw γ a 0) e hmap
    {h | CompleteSourceLoopCountEvent B γ a h0 b h}
  have hgoodSourceI : 1 / 2 ≤ Coupling.probability (interiorUniformLaw γ a 0)
      {h | CompleteSourceLoopCountEvent B γ a h0 b h} := by
    rw [← hprobSource]
    exact hgood
  have hgoodCompleteI : 1 / 2 ≤ Coupling.probability (interiorUniformLaw γ a 0)
      {h | CompleteBoundedGoodCor43History B γ a h0 b h} := by
    apply hgoodSourceI.trans
    apply Coupling.probability_mono
    intro h hh
    exact (completeSourceLoopCountEvent_iff_completeBoundedGood B γ a h0 b h).mp hh
  have hmono : Coupling.probability (interiorUniformLaw γ a 0)
      {h | CompleteBoundedGoodCor43History B γ a h0 b h} ≤
    Coupling.probability (interiorUniformLaw γ a 0)
      {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h)} := by
    apply Coupling.probability_mono
    intro h hh
    exact boundedGood_stageHistory_of_completeBoundedGood B γ a h0 hbn hh
  have hgoodI : 1 / 2 ≤ Coupling.probability (interiorUniformLaw γ a 0)
      {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h)} :=
    hgoodCompleteI.trans hmono
  have hz := probability_boundedGood_exactZeroFirstInsideOnInterior_uniform_lower
    B γ a ha h0 n b hdepth hgeom hgoodI
  have hprobZ := probability_comp_of_map (uniformHeight01Law γ.enclosed hD)
    (interiorUniformLaw γ a 0) e hmap
    {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h}
  rw [hprobZ]
  exact hz

end
end SquareIce.RaySpinka.UnconditionedReturnEmptyFibres
