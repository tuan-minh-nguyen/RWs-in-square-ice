import SquareIce.Probability.RaySpinkaGenuineExplorationLawM2
import SquareIce.Probability.RaySpinkaTwoStep

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.GenuineExplorationLawM2.Client

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open LoopGeometry
open SimpleGraph

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private abbrev DTwo : Set (ℤ × ℤ) := (diamond 2 : Set (ℤ × ℤ))

private lemma origin_mem_two : (0 : ℤ × ℤ) ∈ diamond 2 := by
  norm_num [mem_diamond]

private lemma twoStepTwoReach (a b : ℤ × ℤ)
    (hab : ColoringAdjacent a b) (hb0 : ColoringAdjacent b 0)
    (ha : a ∈ diamond 2) (hb : b ∈ diamond 2) :
    Relation.ReflTransGen
      (fun x y : ℤ × ℤ => ColoringAdjacent x y ∧ x ∈ diamond 2 ∧ y ∈ diamond 2)
      a 0 :=
  Relation.ReflTransGen.head ⟨hab, ha, hb⟩
    (Relation.ReflTransGen.single ⟨hb0, hb, origin_mem_two⟩)

private theorem rawTwoReach (z : ℤ × ℤ) (hz : z ∈ diamond 2) :
    Relation.ReflTransGen
      (fun a b : ℤ × ℤ => ColoringAdjacent a b ∧ a ∈ diamond 2 ∧ b ∈ diamond 2)
      z 0 := by
  rcases inner_diamond_cases hz with rfl | hcross | hcircuit
  · exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    exact ⟨coloringAdjacent_symm (coloringAdjacent_zero_of_mem_unitCross hcross),
      mem_unitCross_diamond_two hcross, origin_mem_two⟩
  · simp only [diamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hcircuit
    rcases hcircuit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact twoStepTwoReach (0, -2) (0, -1)
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))
        (by norm_num [mem_diamond]) (by norm_num [mem_diamond])
    · exact twoStepTwoReach (1, -1) (0, -1)
        (Or.inr (Or.inl (by apply Prod.ext <;> simp [east]))) (Or.inr (Or.inr (Or.inl rfl)))
        (by norm_num [mem_diamond]) (by norm_num [mem_diamond])
    · exact twoStepTwoReach (2, 0) (1, 0)
        (Or.inr (Or.inl (by apply Prod.ext <;> simp [east]))) (Or.inr (Or.inl rfl))
        (by norm_num [mem_diamond]) (by norm_num [mem_diamond])
    · exact twoStepTwoReach (1, 1) (1, 0)
        (Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [north])))) (Or.inr (Or.inl rfl))
        (by norm_num [mem_diamond]) (by norm_num [mem_diamond])
    · exact twoStepTwoReach (0, 2) (0, 1)
        (Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [north])))) (Or.inr (Or.inr (Or.inr rfl)))
        (by norm_num [mem_diamond]) (by norm_num [mem_diamond])
    · exact twoStepTwoReach (-1, 1) (0, 1)
        (Or.inl (by apply Prod.ext <;> simp [east])) (Or.inr (Or.inr (Or.inr rfl)))
        (by norm_num [mem_diamond]) (by norm_num [mem_diamond])
    · exact twoStepTwoReach (-2, 0) (-1, 0)
        (Or.inl (by apply Prod.ext <;> simp [east])) (Or.inl rfl)
        (by norm_num [mem_diamond]) (by norm_num [mem_diamond])
    · exact twoStepTwoReach (-1, -1) (0, -1)
        (Or.inl (by apply Prod.ext <;> simp [east])) (Or.inr (Or.inr (Or.inl rfl)))
        (by norm_num [mem_diamond]) (by norm_num [mem_diamond])

private lemma liftTwoReach {a b : ℤ × ℤ}
    (h : Relation.ReflTransGen
      (fun x y : ℤ × ℤ => ColoringAdjacent x y ∧ x ∈ diamond 2 ∧ y ∈ diamond 2) a b)
    (ha : a ∈ diamond 2) (hb : b ∈ diamond 2) :
    (latticeGraph.induce DTwo).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => simp
  | @head x y hxy hyb ih =>
      have hstep : (latticeGraph.induce DTwo).Adj ⟨x, ha⟩ ⟨y, hxy.2.2⟩ := hxy.1
      exact hstep.reachable.trans (ih hxy.2.2)

private lemma diamondTwo_preconnected : (latticeGraph.induce DTwo).Preconnected := by
  intro z w
  exact (liftTwoReach (rawTwoReach z.1 z.2) z.2 origin_mem_two).trans
    (liftTwoReach (rawTwoReach w.1 w.2) w.2 origin_mem_two).symm

private lemma zeroEven : (0 : ℤ) % 2 = 0 := by decide

private def boundaryAnchor : (diamondParentGeometry.enclosed : Set (ℤ × ℤ)) :=
  ⟨(2, 0), by norm_num [diamondParentGeometry, mem_diamond]⟩

private lemma boundaryAnchor_circuit : (boundaryAnchor : ℤ × ℤ) ∈ diamondCircuit := by
  simp [diamondCircuit, boundaryAnchor]

private def plusInterior : InteriorExtension diamondParentGeometry boundaryAnchor 0 := by
  refine ⟨⟨fun z => diamondPlusHeight z.1, ?_, ?_⟩, ?_⟩
  · intro z w hzw
    exact (isHeight_iff_adjacent diamondPlusHeight).mp diamondPlusHeight_isHeight z.1 w.1 hzw
  · exact diamondPlusHeight_circuit boundaryAnchor_circuit
  · intro z hz
    exact diamondPlusHeight_circuit hz

private def minusInterior : InteriorExtension diamondParentGeometry boundaryAnchor 0 := by
  refine ⟨⟨fun z => diamondMinusHeight z.1, ?_, ?_⟩, ?_⟩
  · intro z w hzw
    exact (isHeight_iff_adjacent diamondMinusHeight).mp diamondMinusHeight_isHeight z.1 w.1 hzw
  · exact diamondMinusHeight_circuit boundaryAnchor_circuit
  · intro z hz
    exact diamondMinusHeight_circuit hz

@[instance_reducible] private noncomputable instance diamondInteriorFintype :
    Fintype (InteriorExtension diamondParentGeometry boundaryAnchor 0) :=
  interiorExtensionFintypeOfPreconnected diamondParentGeometry
    (diamond 2).finite_toSet diamondTwo_preconnected boundaryAnchor 0

private lemma circuit_zero_at_mem (h : InteriorExtension diamondParentGeometry boundaryAnchor 0)
    {z : ℤ × ℤ} (hzD : z ∈ diamond 2) (hz : z ∈ diamondCircuit) :
    h.1.1 ⟨z, hzD⟩ = 0 := h.2 ⟨z, hzD⟩ hz

private lemma abs_two_eq_origin (h : InteriorExtension diamondParentGeometry boundaryAnchor 0)
    {z : ℤ × ℤ} (hz : z ∈ diamond 2)
    (hzabs : |h.1.1 ⟨z, hz⟩| = 2) : z = 0 := by
  rcases inner_diamond_cases hz with rfl | hcross | hcirc
  · rfl
  · simp only [unitCross, Finset.mem_insert, Finset.mem_singleton] at hcross
    rcases hcross with rfl | rfl | rfl | rfl
    · have hb := circuit_zero_at_mem h (z := (2, 0)) (by norm_num [mem_diamond]) (by simp [diamondCircuit])
      have hs := h.1.2.1 (v := ⟨(1, 0), hz⟩) (w := ⟨(2, 0), by norm_num [diamondParentGeometry, mem_diamond]⟩)
        (show ColoringAdjacent (1, 0) (2, 0) from Or.inl rfl)
      change |h.1.1 ⟨(1, 0), hz⟩ - h.1.1 ⟨(2, 0), by norm_num [diamondParentGeometry, mem_diamond]⟩| = 1 at hs
      rw [hb, sub_zero] at hs
      rw [hs] at hzabs
      norm_num at hzabs
    · have hb := circuit_zero_at_mem h (z := (-2, 0)) (by norm_num [mem_diamond]) (by simp [diamondCircuit])
      have hs := h.1.2.1 (v := ⟨(-1, 0), hz⟩) (w := ⟨(-2, 0), by norm_num [diamondParentGeometry, mem_diamond]⟩)
        (show ColoringAdjacent (-1, 0) (-2, 0) from Or.inr (Or.inl rfl))
      change |h.1.1 ⟨(-1, 0), hz⟩ - h.1.1 ⟨(-2, 0), by norm_num [diamondParentGeometry, mem_diamond]⟩| = 1 at hs
      rw [hb, sub_zero] at hs
      rw [hs] at hzabs
      norm_num at hzabs
    · have hb := circuit_zero_at_mem h (z := (0, 2)) (by norm_num [mem_diamond]) (by simp [diamondCircuit])
      have hs := h.1.2.1 (v := ⟨(0, 1), hz⟩) (w := ⟨(0, 2), by norm_num [diamondParentGeometry, mem_diamond]⟩)
        (show ColoringAdjacent (0, 1) (0, 2) from Or.inr (Or.inr (Or.inl rfl)))
      change |h.1.1 ⟨(0, 1), hz⟩ - h.1.1 ⟨(0, 2), by norm_num [diamondParentGeometry, mem_diamond]⟩| = 1 at hs
      rw [hb, sub_zero] at hs
      rw [hs] at hzabs
      norm_num at hzabs
    · have hb := circuit_zero_at_mem h (z := (0, -2)) (by norm_num [mem_diamond]) (by simp [diamondCircuit])
      have hs := h.1.2.1 (v := ⟨(0, -1), hz⟩) (w := ⟨(0, -2), by norm_num [diamondParentGeometry, mem_diamond]⟩)
        (show ColoringAdjacent (0, -1) (0, -2) from Or.inr (Or.inr (Or.inr rfl)))
      change |h.1.1 ⟨(0, -1), hz⟩ - h.1.1 ⟨(0, -2), by norm_num [diamondParentGeometry, mem_diamond]⟩| = 1 at hs
      rw [hb, sub_zero] at hs
      rw [hs] at hzabs
      norm_num at hzabs
  · rw [circuit_zero_at_mem h hz hcirc] at hzabs
    norm_num at hzabs

private lemma eligible_circuit_eq_origin
    (h : InteriorExtension diamondParentGeometry boundaryAnchor 0)
    (δ : LoopGeometry 0)
    (hδ : EssentialChildGeometry δ (interiorRoot diamondParentGeometry boundaryAnchor 0 zeroEven h))
    {z : ℤ × ℤ} (hz : z ∈ δ.circuit) : z = 0 := by
  have hzD : z ∈ diamond 2 := hδ.1 (δ.circuit_subset z hz)
  have hval := hδ.2.2 z hz
  have habs : |h.1.1 ⟨z, hzD⟩| = 2 := by
    have hdiff := hδ.2.1
    change |circuitHeight δ (extendedHeight diamondParentGeometry h) - 0| = 2 at hdiff
    rw [sub_zero, ← hval] at hdiff
    change |extendInterior diamondParentGeometry h.1.1 z| = 2 at hdiff
    simpa [diamondParentGeometry, extendInterior, hzD] using hdiff
  exact abs_two_eq_origin h hzD habs

private lemma eligible_enclosed_eq_singleton
    (h : InteriorExtension diamondParentGeometry boundaryAnchor 0)
    (δ : LoopGeometry 0)
    (hδ : EssentialChildGeometry δ (interiorRoot diamondParentGeometry boundaryAnchor 0 zeroEven h)) :
    δ.enclosed = {0} := by
  apply enclosed_singleton_of_circuit_origin δ
  · have hzhead := List.head_mem δ.circuit_ne
    have hz0 := eligible_circuit_eq_origin h δ hδ hzhead
    simpa [hz0] using hzhead
  · exact fun z hz => eligible_circuit_eq_origin h δ hδ hz

private lemma eligible_height_eq_centre
    (h : InteriorExtension diamondParentGeometry boundaryAnchor 0)
    (δ : LoopGeometry 0)
    (hδ : EssentialChildGeometry δ (interiorRoot diamondParentGeometry boundaryAnchor 0 zeroEven h)) :
    circuitHeight δ (extendedHeight diamondParentGeometry h) =
      extendedHeight diamondParentGeometry h 0 := by
  have hz := List.head_mem δ.circuit_ne
  have heq := eligible_circuit_eq_origin h δ hδ hz
  simp only [circuitHeight, heq]

private lemma diamondInteriorTraceGeometry :
    InteriorTraceGeometry diamondParentGeometry boundaryAnchor 0 zeroEven := by
  intro h
  constructor
  · intro γ δ hγ hδ
    exact ⟨γ, hγ, by rw [eligible_enclosed_eq_singleton h γ hγ,
      eligible_enclosed_eq_singleton h δ hδ]; simp⟩
  · intro γ δ hγ hδ _hdom
    rw [eligible_height_eq_centre h γ hγ, eligible_height_eq_centre h δ hδ]

private lemma centre_plus :
    EssentialChildGeometry diamondCentreGeometry
      (interiorRoot diamondParentGeometry boundaryAnchor 0 zeroEven plusInterior) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [diamondCentreGeometry, Finset.mem_singleton] at hz
    subst z
    exact origin_mem_two
  · change |extendedHeight diamondParentGeometry plusInterior 0 - 0| = 2
    rw [sub_zero]
    change |extendInterior diamondParentGeometry plusInterior.1.1 0| = 2
    rw [extendInterior_of_mem diamondParentGeometry plusInterior.1.1 origin_mem_two]
    change |diamondPlusHeight 0| = 2
    norm_num [diamondPlusHeight_zero]
  · intro z hz
    simp only [diamondCentreGeometry, List.mem_singleton] at hz
    subst z
    rfl

private lemma exists_plus_child :
    (firstEssentialSign? diamondParentGeometry boundaryAnchor 0 zeroEven plusInterior).isSome = true := by
  cases hnext : genuineOutermostEssentialGeometry?
      (interiorRoot diamondParentGeometry boundaryAnchor 0 zeroEven plusInterior) with
  | none =>
      have hno := (genuineOutermostEssentialGeometry?_none_iff _).mp hnext
      exact (hno diamondCentreGeometry centre_plus).elim
  | some γ =>
      have hγ := genuineOutermostEssentialGeometry?_eligible hnext
      have hs := eligible_enclosed_eq_singleton plusInterior γ hγ
      have ht : genuineEssentialTrace 1
          (interiorRoot diamondParentGeometry boundaryAnchor 0 zeroEven plusInterior) = [
          EssentialLoopDatum.ofGeometry γ _ hγ] := by
        simpa using genuineEssentialTrace_eq_cons (fuel := 0) hnext
      simp [firstEssentialSign?, ht]

private noncomputable def plusNonterminal : NonterminalExtension diamondParentGeometry
    boundaryAnchor 0 zeroEven := ⟨plusInterior, exists_plus_child⟩

@[instance_reducible] private noncomputable instance diamondNonterminalFintype :
    Fintype (NonterminalExtension diamondParentGeometry boundaryAnchor 0 zeroEven) := by
  letI := diamondInteriorFintype
  exact nonterminalExtensionFintype diamondParentGeometry boundaryAnchor 0 zeroEven

private noncomputable instance : Nonempty (NonterminalExtension diamondParentGeometry
    boundaryAnchor 0 zeroEven) := ⟨plusNonterminal⟩

/-- The concrete diamond discharges every geometric premise of the general
normalized history/sign factorization. -/
theorem diamond_nonterminal_factorization (G : EssentialHistory ∅ → ℝ) (F : Bool → ℝ) :
    Coupling.expect (nonterminalUniformLaw diamondParentGeometry boundaryAnchor 0 zeroEven)
      (fun h => G (nonterminalHistory ∅ diamondParentGeometry boundaryAnchor 0 zeroEven h) *
        F (nonterminalSign diamondParentGeometry boundaryAnchor 0 zeroEven h)) =
      Coupling.expect (nonterminalUniformLaw diamondParentGeometry boundaryAnchor 0 zeroEven)
        (fun h => G (nonterminalHistory ∅ diamondParentGeometry boundaryAnchor 0 zeroEven h)) *
          ((F false + F true) / 2) := by
  exact nonterminalUniformLaw_expect_history_mul_sign ∅ diamondParentGeometry
    boundaryAnchor boundaryAnchor_circuit 0 zeroEven diamondInteriorTraceGeometry G F

end
end SquareIce.RaySpinka.GenuineExplorationLawM2.Client

namespace SquareIce.RaySpinka.GenuineExplorationLawM2.Client

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The first sign on the concrete plus sample is positive. -/
theorem plus_firstSign_true :
    firstEssentialSign? diamondParentGeometry boundaryAnchor 0 zeroEven plusInterior =
      some true := by
  cases hnext : genuineOutermostEssentialGeometry?
      (interiorRoot diamondParentGeometry boundaryAnchor 0 zeroEven plusInterior) with
  | none =>
      have hno := (genuineOutermostEssentialGeometry?_none_iff _).mp hnext
      exact (hno diamondCentreGeometry centre_plus).elim
  | some γ =>
      have hγ := genuineOutermostEssentialGeometry?_eligible hnext
      have ht : genuineEssentialTrace 1
          (interiorRoot diamondParentGeometry boundaryAnchor 0 zeroEven plusInterior) = [
          EssentialLoopDatum.ofGeometry γ _ hγ] := by
        simpa using genuineEssentialTrace_eq_cons (fuel := 0) hnext
      have hh := eligible_height_eq_centre plusInterior γ hγ
      have hzero : extendedHeight diamondParentGeometry plusInterior 0 = 2 := by
        change extendInterior diamondParentGeometry plusInterior.1.1 0 = 2
        rw [extendInterior_of_mem diamondParentGeometry plusInterior.1.1 origin_mem_two]
        exact diamondPlusHeight_zero
      simp [firstEssentialSign?, ht, essentialIncrementSign,
        EssentialLoopDatum.ofGeometry_height, hh, hzero]

private lemma centre_minus :
    EssentialChildGeometry diamondCentreGeometry
      (interiorRoot diamondParentGeometry boundaryAnchor 0 zeroEven minusInterior) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [diamondCentreGeometry, Finset.mem_singleton] at hz
    subst z
    exact origin_mem_two
  · change |extendedHeight diamondParentGeometry minusInterior 0 - 0| = 2
    rw [sub_zero]
    change |extendInterior diamondParentGeometry minusInterior.1.1 0| = 2
    rw [extendInterior_of_mem diamondParentGeometry minusInterior.1.1 origin_mem_two]
    change |diamondMinusHeight 0| = 2
    norm_num [diamondMinusHeight_zero]
  · intro z hz
    simp only [diamondCentreGeometry, List.mem_singleton] at hz
    subst z
    rfl

/-- The first sign on the concrete minus sample is negative. -/
theorem minus_firstSign_false :
    firstEssentialSign? diamondParentGeometry boundaryAnchor 0 zeroEven minusInterior =
      some false := by
  cases hnext : genuineOutermostEssentialGeometry?
      (interiorRoot diamondParentGeometry boundaryAnchor 0 zeroEven minusInterior) with
  | none =>
      have hno := (genuineOutermostEssentialGeometry?_none_iff _).mp hnext
      exact (hno diamondCentreGeometry centre_minus).elim
  | some γ =>
      have hγ := genuineOutermostEssentialGeometry?_eligible hnext
      have ht : genuineEssentialTrace 1
          (interiorRoot diamondParentGeometry boundaryAnchor 0 zeroEven minusInterior) = [
          EssentialLoopDatum.ofGeometry γ _ hγ] := by
        simpa using genuineEssentialTrace_eq_cons (fuel := 0) hnext
      have hh := eligible_height_eq_centre minusInterior γ hγ
      have hzero : extendedHeight diamondParentGeometry minusInterior 0 = -2 := by
        change extendInterior diamondParentGeometry minusInterior.1.1 0 = -2
        rw [extendInterior_of_mem diamondParentGeometry minusInterior.1.1 origin_mem_two]
        exact diamondMinusHeight_zero
      simp [firstEssentialSign?, ht, essentialIncrementSign,
        EssentialLoopDatum.ofGeometry_height, hh, hzero]

/-- The fair average under the concrete normalized law, including its exact
actual law and all geometric premises discharged locally. -/
theorem diamond_nonterminal_sign_average (F : Bool → ℝ) :
    Coupling.expect (nonterminalUniformLaw diamondParentGeometry boundaryAnchor 0 zeroEven)
      (fun h => F (nonterminalSign diamondParentGeometry boundaryAnchor 0 zeroEven h)) =
        (F false + F true) / 2 := by
  exact nonterminalUniformLaw_sign_average diamondParentGeometry boundaryAnchor
    boundaryAnchor_circuit 0 zeroEven diamondInteriorTraceGeometry F

/-- The concrete conditional positive-increment probability is exactly `1/2`. -/
theorem diamond_nonterminal_positive_probability :
    (𝔼 h : NonterminalExtension diamondParentGeometry boundaryAnchor 0 zeroEven,
      if nonterminalSign diamondParentGeometry boundaryAnchor 0 zeroEven h then
        (1 : ℝ) else 0) = 1 / 2 := by
  exact nonterminal_positive_sign_probability diamondParentGeometry boundaryAnchor
    boundaryAnchor_circuit 0 zeroEven diamondInteriorTraceGeometry

end
end SquareIce.RaySpinka.GenuineExplorationLawM2.Client

namespace SquareIce.RaySpinka.GenuineExplorationLawM2.Client

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open LoopGeometry
open SimpleGraph

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private def centreAnchor : (diamondCentreGeometry.enclosed : Set (ℤ × ℤ)) :=
  ⟨0, by simp [diamondCentreGeometry]⟩

private lemma centreAnchor_circuit : centreAnchor.1 ∈ diamondCentreGeometry.circuit := by
  change (0 : ℤ × ℤ) ∈ diamondCentreGeometry.circuit
  simp [diamondCentreGeometry]

private lemma centre_preconnected :
    (latticeGraph.induce (diamondCentreGeometry.enclosed : Set (ℤ × ℤ))).Preconnected := by
  intro z w
  have hz : z.1 = 0 := by simpa [diamondCentreGeometry] using z.2
  have hw : w.1 = 0 := by simpa [diamondCentreGeometry] using w.2
  have heq : z = w := Subtype.ext (hz.trans hw.symm)
  subst w
  exact SimpleGraph.Reachable.refl z

@[instance_reducible] private noncomputable instance diamondCentreFintype :
    Fintype (InteriorExtension diamondCentreGeometry centreAnchor
      (childLevel diamondParentGeometry diamondCentreGeometry zeroEven plusInterior centre_plus)) :=
  interiorExtensionFintypeOfPreconnected diamondCentreGeometry
    (by simp [diamondCentreGeometry]) centre_preconnected centreAnchor _

private lemma boundaryAnchor_not_centre : boundaryAnchor.1 ∉ diamondCentreGeometry.enclosed := by
  simp [boundaryAnchor, diamondCentreGeometry]

private lemma centre_strict : ∀ z ∈ diamondParentGeometry.circuit,
    z ∉ diamondCentreGeometry.enclosed := by
  intro z hz
  simp only [diamondCentreGeometry, Finset.mem_singleton]
  intro hzero
  subst z
  norm_num [diamondParentGeometry, diamondCircuit, Prod.ext_iff] at hz

@[instance_reducible] private noncomputable instance diamondShellFintype :
    Fintype (ShellFiber diamondParentGeometry diamondCentreGeometry boundaryAnchor 0
      zeroEven plusInterior centre_plus) := by
  letI := diamondInteriorFintype
  exact Subtype.fintype _

private noncomputable instance : Nonempty
    (ShellFiber diamondParentGeometry diamondCentreGeometry boundaryAnchor 0
      zeroEven plusInterior centre_plus) :=
  ⟨shellFiberSelf diamondParentGeometry diamondCentreGeometry boundaryAnchor 0
    zeroEven plusInterior centre_plus⟩

private noncomputable instance : Nonempty
    (InteriorExtension diamondCentreGeometry centreAnchor
      (childLevel diamondParentGeometry diamondCentreGeometry zeroEven plusInterior centre_plus)) :=
  ⟨childOfShell diamondParentGeometry diamondCentreGeometry boundaryAnchor 0
    zeroEven plusInterior centre_plus centreAnchor centreAnchor_circuit
    (shellFiberSelf diamondParentGeometry diamondCentreGeometry boundaryAnchor 0
      zeroEven plusInterior centre_plus)⟩

/-- On the concrete positive diamond, the normalized shell posterior is
exactly the uniform singleton-interior law at the actual child level `2`. -/
theorem diamond_domainMarkovPosterior :
    (shellUniformLaw diamondParentGeometry diamondCentreGeometry boundaryAnchor 0
      zeroEven plusInterior centre_plus).map
      (shellChildEquiv diamondParentGeometry diamondCentreGeometry boundaryAnchor 0
        zeroEven plusInterior centre_plus centreAnchor centreAnchor_circuit
        boundaryAnchor_not_centre centre_strict) =
      interiorUniformLaw diamondCentreGeometry centreAnchor
        (childLevel diamondParentGeometry diamondCentreGeometry zeroEven plusInterior centre_plus) := by
  exact domainMarkovPosterior_eq_interiorUniformLaw diamondParentGeometry
    diamondCentreGeometry boundaryAnchor boundaryAnchor_circuit 0 zeroEven plusInterior centre_plus
    centreAnchor centreAnchor_circuit boundaryAnchor_not_centre centre_strict

/-- The actual level appearing in the concrete posterior is `2`. -/
theorem diamond_childLevel_eq_two :
    childLevel diamondParentGeometry diamondCentreGeometry zeroEven plusInterior centre_plus = 2 := by
  change extendedHeight diamondParentGeometry plusInterior 0 = 2
  change extendInterior diamondParentGeometry plusInterior.1.1 0 = 2
  rw [extendInterior_of_mem diamondParentGeometry plusInterior.1.1 origin_mem_two]
  exact diamondPlusHeight_zero

end
end SquareIce.RaySpinka.GenuineExplorationLawM2.Client
