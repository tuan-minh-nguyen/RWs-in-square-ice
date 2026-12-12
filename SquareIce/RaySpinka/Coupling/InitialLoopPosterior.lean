import SquareIce.RaySpinka.Exploration.GenuineExplorationLawM2
import SquareIce.RaySpinka.Exploration.PositiveSecondChildTrace
import SquareIce.RaySpinka.FiniteAlternating

/-!
# Initial-domain conditioning for a genuine revealed outermost loop

This module identifies Ray--Spinka's finite alternating-boundary height law
with the uniform interior law on a source boundary circuit.  It then
conditions that actual initial law on the complete observation consisting of
an outermost eligible circuit, its integer level, and the fixed remaining
shell.  Restriction to the free child interior uses the existing
`shellChildEquiv` without modification.

A fibre-stability hypothesis is kept explicit: after arbitrary admissible
resampling of the child interior, the specified circuit must remain an
outermost eligible child at the same level.  No reflection argument is used to
justify it.  The companion client proves this hypothesis for a nontrivial
radius-six/radius-four source configuration.

Primary source: Ray--Spinka, arXiv:2004.00028v1, Section 3.1
(`3color_bernoulli.tex`, lines 465--471) and Section 4.1 (lines 553--565).
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.InitialLoopPosterior

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

lemma zero_even : (0 : ℤ) % 2 = 0 := by decide

/-- An even source circuit is precisely the internal boundary on which the
initial alternating height is zero. -/
def InitialBoundaryCircuit (γ : LoopGeometry v) : Prop :=
  (∀ z : (γ.enclosed : Set (ℤ × ℤ)),
      z.1 ∈ γ.circuit ↔ z ∈ internalBoundary γ.enclosed) ∧
    ∀ z ∈ γ.circuit, EvenVertex z

lemma parityHeight_eq_zero_of_circuit {γ : LoopGeometry v}
    (hγ : InitialBoundaryCircuit γ) {z : ℤ × ℤ} (hz : z ∈ γ.circuit) :
    parityHeight z = 0 := by
  simp [parityHeight, hγ.2 z hz]

/-- Forget the redundant anchor in an initial alternating-boundary height and
regard it as an interior extension of the source boundary loop. -/
def initialToInterior (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∈ γ.circuit) (hγ : InitialBoundaryCircuit γ)
    (h : Height01 γ.enclosed) : InteriorExtension γ a 0 := by
  refine ⟨⟨fun z => h.1 ⟨z.1, z.2⟩, h.2.1, ?_⟩, ?_⟩
  · change h.1 ⟨a.1, a.2⟩ = 0
    rw [h.2.2 ⟨a.1, a.2⟩ ((hγ.1 a).mp ha),
      parityHeight_eq_zero_of_circuit hγ ha]
  · intro z hz
    change h.1 ⟨z.1, z.2⟩ = 0
    rw [h.2.2 ⟨z.1, z.2⟩ ((hγ.1 ⟨z.1, z.2⟩).mp hz),
      parityHeight_eq_zero_of_circuit hγ hz]

/-- Regard an interior extension on an initial source boundary circuit as an
exact alternating-boundary height. -/
def interiorToInitial (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (hγ : InitialBoundaryCircuit γ) (h : InteriorExtension γ a 0) :
    Height01 γ.enclosed := by
  refine ⟨fun z => h.1.1 ⟨z.1, z.2⟩, h.1.2.1, ?_⟩
  intro z hz
  have hzc : z.1 ∈ γ.circuit := (hγ.1 z).mpr hz
  change h.1.1 ⟨z.1, z.2⟩ = parityHeight z.1
  rw [h.2 ⟨z.1, z.2⟩ hzc, parityHeight_eq_zero_of_circuit hγ hzc]

/-- The initial source carrier and the uniform-interior carrier are exactly
isomorphic; this is not an auxiliary Hom model. -/
def initialInteriorEquiv (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) :
    Height01 γ.enclosed ≃ InteriorExtension γ a 0 where
  toFun := initialToInterior γ a ha hγ
  invFun := interiorToInitial γ a hγ
  left_inv h := by apply Subtype.ext; rfl
  right_inv h := by apply Subtype.ext; apply Subtype.ext; rfl

@[simp] lemma initialInteriorEquiv_apply (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h : Height01 γ.enclosed) :
    initialInteriorEquiv γ a ha hγ h = initialToInterior γ a ha hγ h := rfl

/-- The true initial finite uniform law is carried exactly to the existing
uniform interior law. -/
theorem uniformHeight01Law_map_initialInteriorEquiv
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∈ γ.circuit) (hγ : InitialBoundaryCircuit γ)
    (hD : FiniteSimplyConnected γ.enclosed)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)] :
    (uniformHeight01Law γ.enclosed hD).map (initialInteriorEquiv γ a ha hγ) =
      interiorUniformLaw γ a 0 := by
  letI := height01Fintype γ.enclosed hD
  letI : Nonempty (Height01 γ.enclosed) :=
    ⟨(heightColorEquiv γ.enclosed hD).symm
      (alternatingSquareLatticeColoring γ.enclosed (by decide))⟩
  let e := initialInteriorEquiv γ a ha hγ
  change (PMF.uniformOfFintype (Height01 γ.enclosed)).map e =
    PMF.uniformOfFintype (InteriorExtension γ a 0)
  apply PMF.ext
  intro b
  rw [PMF.map_apply]
  conv_lhs => rw [← e.apply_symm_apply b]
  simp only [Equiv.apply_eq_iff_eq, PMF.uniformOfFintype_apply]
  rw [tsum_ite_eq' (e.symm b), Fintype.card_congr e]

/-- The initial source height recertifies the boundary parent for the genuine
fresh-catalogue exploration. -/
def initialParent (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∈ γ.circuit) (hγ : InitialBoundaryCircuit γ)
    (h : Height01 γ.enclosed) : EssentialLoopDatum
      (extendedHeight γ (initialInteriorEquiv γ a ha hγ h)) v :=
  interiorRoot γ a 0 zero_even (initialInteriorEquiv γ a ha hγ h)

/-- A fixed source-faithful outermost child: it is eligible and its enclosed
domain contains the domain of every eligible competitor.  This quantifies
over the complete geometry catalogue, not over a finite preferred list. -/
def SourceOutermostChild {h : ℤ × ℤ → ℤ}
    (δ : LoopGeometry v) (parent : EssentialLoopDatum h v) : Prop :=
  EssentialChildGeometry δ parent ∧
    ∀ η : LoopGeometry v, EssentialChildGeometry η parent →
      η.enclosed ⊆ δ.enclosed

/-- The part of the observation which fixes all values outside the free child
interior and fixes the exact integer level on the revealed circuit. -/
def RemainingShell (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (h : Height01 γ.enclosed) : Prop :=
  (∀ z : (γ.enclosed : Set (ℤ × ℤ)), z.1 ∉ δ.enclosed →
      h.1 ⟨z.1, z.2⟩ = h₀.1 ⟨z.1, z.2⟩) ∧
    ∀ z : (γ.enclosed : Set (ℤ × ℤ)), z.1 ∈ δ.circuit →
      h.1 ⟨z.1, z.2⟩ = childLevel γ δ zero_even
        (initialInteriorEquiv γ a ha hγ h₀) hδ

/-- The complete genuine loop observation.  It contains the fixed revealed
circuit, its exact integer height, the remaining shell and the assertion that
this circuit is outermost among all eligible competitors. -/
def RevealedOuterLoop (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (h : Height01 γ.enclosed) : Prop :=
  RemainingShell γ δ a ha hγ h₀ hδ h ∧
    SourceOutermostChild δ (initialParent γ a ha hγ h) ∧
    circuitHeight δ (extendedHeight γ (initialInteriorEquiv γ a ha hγ h)) =
      childLevel γ δ zero_even (initialInteriorEquiv γ a ha hγ h₀) hδ

/-- The missing deterministic saturation operation, stated on the actual
source fibre rather than inferred from sign reflection. -/
def RevealedFiberStable (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀)) : Prop :=
  ∀ h : Height01 γ.enclosed, RemainingShell γ δ a ha hγ h₀ hδ h →
    SourceOutermostChild δ (initialParent γ a ha hγ h) ∧
      circuitHeight δ (extendedHeight γ (initialInteriorEquiv γ a ha hγ h)) =
        childLevel γ δ zero_even (initialInteriorEquiv γ a ha hγ h₀) hδ

/-- The reference observation belongs to its own shell fibre. -/
lemma remainingShell_self (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀)) :
    RemainingShell γ δ a ha hγ h₀ hδ h₀ := by
  constructor
  · intro z _hz; rfl
  · intro z hz
    change h₀.1 ⟨z.1, z.2⟩ = childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ
    have hlevel := hδ.2.2 z.1 hz
    change extendedHeight γ (initialInteriorEquiv γ a ha hγ h₀) z.1 =
      childLevel γ δ zero_even (initialInteriorEquiv γ a ha hγ h₀) hδ at hlevel
    have hext : extendedHeight γ (initialInteriorEquiv γ a ha hγ h₀) z.1 =
        h₀.1 ⟨z.1, z.2⟩ := by
      change extendInterior γ (initialToInterior γ a ha hγ h₀).1.1 z.1 =
        h₀.1 ⟨z.1, z.2⟩
      rw [extendInterior_of_mem γ _ z.2]
      rfl
    rw [hext] at hlevel
    exact hlevel

/-- Convert between the source-law shell predicate and the existing interior
shell carrier. -/
lemma remainingShell_iff_mem_shellFiber (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (h : Height01 γ.enclosed) :
    RemainingShell γ δ a ha hγ h₀ hδ h ↔
      ((∀ z : (γ.enclosed : Set (ℤ × ℤ)), z.1 ∉ δ.enclosed →
        (initialInteriorEquiv γ a ha hγ h).1.1 z =
          (initialInteriorEquiv γ a ha hγ h₀).1.1 z) ∧
        ∀ z : (γ.enclosed : Set (ℤ × ℤ)), z.1 ∈ δ.circuit →
          (initialInteriorEquiv γ a ha hγ h).1.1 z = childLevel γ δ zero_even
            (initialInteriorEquiv γ a ha hγ h₀) hδ) := by
  constructor
  · intro hh
    exact ⟨fun z hz => hh.1 z hz, fun z hz => hh.2 z hz⟩
  · intro hh
    exact ⟨fun z hz => hh.1 z hz, fun z hz => hh.2 z hz⟩

/-- The realized observation fibre in the actual initial source carrier. -/
abbrev RevealedFiber (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀)) :=
  {h : Height01 γ.enclosed // RevealedOuterLoop γ δ a ha hγ h₀ hδ h}

/-- Under proved fibre stability, the genuine observed fibre is exactly the
existing fixed-shell fibre. -/
def revealedFiberEquivShell (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ) :
    RevealedFiber γ δ a ha hγ h₀ hδ ≃
      ShellFiber γ δ a 0 zero_even (initialInteriorEquiv γ a ha hγ h₀) hδ where
  toFun h := ⟨initialInteriorEquiv γ a ha hγ h.1,
    (remainingShell_iff_mem_shellFiber γ δ a ha hγ h₀ hδ h.1).mp h.2.1⟩
  invFun h := by
    let h0 := (initialInteriorEquiv γ a ha hγ).symm h.1
    have hs : RemainingShell γ δ a ha hγ h₀ hδ h0 := by
      apply (remainingShell_iff_mem_shellFiber γ δ a ha hγ h₀ hδ h0).mpr
      simpa [h0] using h.2
    have ht := hstable h0 hs
    exact ⟨h0, hs, ht.1, ht.2⟩
  left_inv h := by
    apply Subtype.ext
    exact (initialInteriorEquiv γ a ha hγ).symm_apply_apply h.1
  right_inv h := by
    apply Subtype.ext
    exact (initialInteriorEquiv γ a ha hγ).apply_symm_apply h.1

/-- The complete map from an initially conditioned source configuration to its
unexplored child interior. -/
def revealedLoopChildEquiv (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (haδ : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ) :
    RevealedFiber γ δ a ha hγ h₀ hδ ≃
      InteriorExtension δ b (childLevel γ δ zero_even
        (initialInteriorEquiv γ a ha hγ h₀) hδ) :=
  (revealedFiberEquivShell γ δ a ha hγ h₀ hδ hstable).trans
    (shellChildEquiv γ δ a 0 zero_even (initialInteriorEquiv γ a ha hγ h₀)
      hδ b hb haδ hstrict)

/-- The reference sample realizes the revealed event whenever the fibre is
proved stable. -/
lemma revealedOuterLoop_self (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ) :
    RevealedOuterLoop γ δ a ha hγ h₀ hδ h₀ := by
  have hs := remainingShell_self γ δ a ha hγ h₀ hδ
  have ht := hstable h₀ hs
  exact ⟨hs, ht.1, ht.2⟩

/-- Uniform posterior on the free child interior, obtained by conditioning the
actual initial law and then restricting through the full observation fibre. -/
noncomputable def revealedLoopPosterior (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (haδ : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    [Fintype (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Nonempty (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Fintype (InteriorExtension δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ))]
    [Nonempty (InteriorExtension δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ))] :
    PMF (InteriorExtension δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ)) :=
  (PMF.uniformOfFintype (RevealedFiber γ δ a ha hγ h₀ hδ)).map
    (revealedLoopChildEquiv γ δ a ha hγ h₀ hδ b hb haδ hstrict hstable)

/-- The conditioned initial loop posterior is exactly the existing normalized
uniform interior law, with the exact revealed integer child level. -/
theorem revealedLoopPosterior_eq_interiorUniformLaw
    (γ δ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∈ γ.circuit) (hγ : InitialBoundaryCircuit γ)
    (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (haδ : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    [Fintype (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Nonempty (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Fintype (InteriorExtension δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ))]
    [Nonempty (InteriorExtension δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ))] :
    revealedLoopPosterior γ δ a ha hγ h₀ hδ b hb haδ hstrict hstable =
      interiorUniformLaw δ b (childLevel γ δ zero_even
        (initialInteriorEquiv γ a ha hγ h₀) hδ) := by
  let e := revealedLoopChildEquiv γ δ a ha hγ h₀ hδ b hb haδ hstrict hstable
  change (PMF.uniformOfFintype (RevealedFiber γ δ a ha hγ h₀ hδ)).map e =
    PMF.uniformOfFintype (InteriorExtension δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ))
  apply PMF.ext
  intro c
  rw [PMF.map_apply]
  conv_lhs => rw [← e.apply_symm_apply c]
  simp only [Equiv.apply_eq_iff_eq, PMF.uniformOfFintype_apply]
  rw [tsum_ite_eq' (e.symm c), Fintype.card_congr e]

/-- The actual initial configuration distributed according to the uniform law
conditioned on its genuine revealed outermost-loop observation. -/
noncomputable def revealedLoopConditionedLaw (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    [Fintype (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Nonempty (RevealedFiber γ δ a ha hγ h₀ hδ)] : PMF (Height01 γ.enclosed) :=
  (PMF.uniformOfFintype (RevealedFiber γ δ a ha hγ h₀ hδ)).map Subtype.val

/-- A normalized uniform law on a nonempty finite subtype is precisely the
ambient normalized uniform law conditioned on that subtype. -/
lemma uniformPmfMeasure_map_subtype_condition
    {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : α → Prop) [Fintype (Subtype p)] [Nonempty (Subtype p)]
    [MeasurableSpace (Subtype p)] [MeasurableSingletonClass (Subtype p)]
    (hval : Measurable (Subtype.val : Subtype p → α))
    (hp : MeasurableSet {x | p x}) :
    Measure.map Subtype.val (PMF.uniformOfFintype (Subtype p)).toMeasure =
      (PMF.uniformOfFintype α).toMeasure[|{x | p x}] := by
  classical
  ext s hs
  letI := Fintype.ofFinite (Subtype.val ⁻¹' s : Set (Subtype p))
  letI := Fintype.ofFinite (({x | p x} ∩ s : Set α))
  rw [Measure.map_apply hval hs]
  rw [PMF.toMeasure_uniformOfFintype_apply _ (hs.preimage hval)]
  rw [ProbabilityTheory.cond_apply hp]
  rw [PMF.toMeasure_uniformOfFintype_apply _ hp]
  rw [PMF.toMeasure_uniformOfFintype_apply _ (hp.inter hs)]
  have he : (Subtype.val ⁻¹' s : Set (Subtype p)) ≃
      ({x | p x} ∩ s : Set α) :=
    Equiv.subtypeSubtypeEquivSubtypeInter p (fun x => x ∈ s)
  rw [Fintype.card_congr he]
  have hApos : 0 < Fintype.card α := Fintype.card_pos
  have hA : (Fintype.card α : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hApos)
  have hA' : (Fintype.card α : ℝ≥0∞) ≠ ∞ := by simp
  rw [ENNReal.inv_div (Or.inl hA') (Or.inl hA)]
  have hcard : Fintype.card ({x | p x} : Set α) = Fintype.card (Subtype p) :=
    Fintype.card_congr (Equiv.refl _)
  simp only [div_eq_mul_inv, hcard]
  calc
    (Fintype.card ({x | p x} ∩ s : Set α) : ℝ≥0∞) *
          (Fintype.card (Subtype p) : ℝ≥0∞)⁻¹ =
        1 * ((Fintype.card ({x | p x} ∩ s : Set α) : ℝ≥0∞) *
          (Fintype.card (Subtype p) : ℝ≥0∞)⁻¹) := (one_mul _).symm
    _ = ((Fintype.card α : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) *
          ((Fintype.card ({x | p x} ∩ s : Set α) : ℝ≥0∞) *
            (Fintype.card (Subtype p) : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hA hA']
    _ = ((Fintype.card α : ℝ≥0∞) * (Fintype.card (Subtype p) : ℝ≥0∞)⁻¹) *
          ((Fintype.card ({x | p x} ∩ s : Set α) : ℝ≥0∞) *
            (Fintype.card α : ℝ≥0∞)⁻¹) := by ac_rfl

/-- The initial configuration obtained from the uniform observation fibre is
literally Ray--Spinka's initial uniform height law conditioned on the genuine
outermost-loop event. -/
theorem revealedLoopConditionedLaw_toMeasure
    (γ δ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∈ γ.circuit) (hγ : InitialBoundaryCircuit γ)
    (hD : FiniteSimplyConnected γ.enclosed) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    [Fintype (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Nonempty (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [MeasurableSpace (Height01 γ.enclosed)]
    [MeasurableSingletonClass (Height01 γ.enclosed)]
    [MeasurableSpace (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [MeasurableSingletonClass (RevealedFiber γ δ a ha hγ h₀ hδ)] :
    (revealedLoopConditionedLaw γ δ a ha hγ h₀ hδ).toMeasure =
      (uniformHeight01Law γ.enclosed hD).toMeasure[|
        {h | RevealedOuterLoop γ δ a ha hγ h₀ hδ h}] := by
  letI := height01Fintype γ.enclosed hD
  letI : Nonempty (Height01 γ.enclosed) :=
    ⟨(heightColorEquiv γ.enclosed hD).symm
      (alternatingSquareLatticeColoring γ.enclosed (by decide))⟩
  have hval : Measurable (Subtype.val : RevealedFiber γ δ a ha hγ h₀ hδ →
      Height01 γ.enclosed) := Measurable.of_discrete
  have hp : MeasurableSet {h : Height01 γ.enclosed |
      RevealedOuterLoop γ δ a ha hγ h₀ hδ h} := MeasurableSet.of_discrete
  change (PMF.map Subtype.val
      (PMF.uniformOfFintype (RevealedFiber γ δ a ha hγ h₀ hδ))).toMeasure =
    (PMF.uniformOfFintype (Height01 γ.enclosed)).toMeasure[|
      {h | RevealedOuterLoop γ δ a ha hγ h₀ hδ h}]
  rw [← PMF.toMeasure_map Subtype.val _ hval]
  exact uniformPmfMeasure_map_subtype_condition
    (fun h : Height01 γ.enclosed => RevealedOuterLoop γ δ a ha hγ h₀ hδ h) hval hp

end
end SquareIce.RaySpinka.InitialLoopPosterior
