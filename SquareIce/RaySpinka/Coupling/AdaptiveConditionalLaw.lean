import SquareIce.RaySpinka.Exploration.PairedAdaptiveRecursion

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Conditional disintegration of the actual stopped next-state law

The source-next construction has two coordinates after a stable observation:
the normalized values on the complement of the new enclosed domain, and the
still unexplored zero-boundary interior.  On the genuine revealed fibre the
first coordinate is deterministic and the second has the exact uniform law.
We prove the stronger *joint* product formula, rather than inferring it from
the interior marginal alone.

The source clause is Ray--Spinka, arXiv:2004.00028v1, Section 4.2: the
filtration contains the revealed loops and the values on and outside them,
while the conditional law in the unexplored enclosed domain is the uniform
zero-boundary law.  No product predecessor or independence of the full
current height from its own interior is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.AdaptiveConditionalLaw

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.AdaptiveShellSaturation
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw
open SquareIce.RaySpinka.PairedAdaptiveRecursion
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Product with a point mass is obtained by pairing every sample with the
point.  This is stated separately to make the later history/interior formula
an exact PMF identity. -/
theorem pmfProduct_pure_left {X Y : Type*} (x : X) (ν : PMF Y) :
    pmfProduct (PMF.pure x) ν = ν.map (fun y => (x, y)) := by
  simp [pmfProduct]

/-- A deterministic first coordinate and an arbitrary second coordinate give
the product of the point mass and the second-coordinate law. -/
theorem map_pair_left_eq_product {X Y Z : Type*} (μ : PMF X) (z : Z) (f : X → Y) :
    μ.map (fun x => (z, f x)) = pmfProduct (PMF.pure z) (μ.map f) := by
  rw [pmfProduct_pure_left, PMF.map_comp]
  rfl

/-- The normalized height on the complement of the selected child, determined
entirely by the fixed revealed reference history. -/
def stoppedReferenceExterior (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀)) :
    {z : ℤ × ℤ // z ∉ δ.enclosed} → ℤ :=
  fun z => extendedHeight γ (initialInteriorEquiv γ a ha hγ h₀) z.1 -
    childLevel γ δ zero_even (initialInteriorEquiv γ a ha hγ h₀) hδ

/-- The retained complement of an actual next state is exactly the fixed
reference exterior.  This includes both the old shell and the ambient region
outside the old parent, not just an initial marginal. -/
theorem stoppedNextState_retainedExterior_eq_reference (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (haδ : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    (hδs : SimpleDiagonalLoop δ)
    (h : RevealedFiber γ δ a ha hγ h₀ hδ) :
    retainedExterior δ b
      (stoppedNextStateOnRevealedFiber γ δ a ha hγ h₀ hδ b hb haδ hstrict
        hstable hδs h) = stoppedReferenceExterior γ δ a ha hγ h₀ hδ := by
  funext z
  rcases z with ⟨z, hzδ⟩
  change (stoppedNextStateOnRevealedFiber γ δ a ha hγ h₀ hδ b hb haδ hstrict
    hstable hδs h).current.currentHeight z =
    extendedHeight γ (initialInteriorEquiv γ a ha hγ h₀) z -
      childLevel γ δ zero_even (initialInteriorEquiv γ a ha hγ h₀) hδ
  by_cases hzγ : z ∈ γ.enclosed
  · rw [stoppedNextState_retained_exterior γ δ a ha hγ h₀ hδ b hb haδ hstrict
      hstable hδs h hzγ hzδ]
    simp only [extendedHeight, extendInterior_of_mem _ _ hzγ]
    rfl
  · change (shiftedCurrentOfSelection
      (initialSourceCurrent γ a ha hγ h.1)
      (selectedOnRevealedFiber γ δ a ha hγ h₀ hδ hstable hδs h)).currentHeight z = _
    rw [shiftedCurrentOfSelection_apply]
    have hlevel : (selectedChild (initialSourceCurrent γ a ha hγ h.1)
        (selectedOnRevealedFiber γ δ a ha hγ h₀ hδ hstable hδs h)).height =
        childLevel γ δ zero_even (initialInteriorEquiv γ a ha hγ h₀) hδ :=
      (selectedOnRevealedFiber_spec γ δ a ha hγ h₀ hδ hstable hδs h).2.2
    rw [hlevel]
    have hzero : (initialSourceCurrent γ a ha hγ h.1).currentHeight z = 0 := by
      simp [initialSourceCurrent, extendedHeight, extendInterior, hzγ]
    rw [hzero]
    simp [extendedHeight, extendInterior, hzγ]

/-- Pointwise transition into the unexplored region.  The complete shifted
height is the splice of its normalized child interior and the fixed revealed
exterior. -/
theorem stoppedNextState_currentHeight_eq_splice (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (haδ : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    (hδs : SimpleDiagonalLoop δ)
    (h : RevealedFiber γ δ a ha hγ h₀ hδ) (z : ℤ × ℤ) :
    (stoppedNextStateOnRevealedFiber γ δ a ha hγ h₀ hδ b hb haδ hstrict
      hstable hδs h).current.currentHeight z =
    if hz : z ∈ δ.enclosed then
      (stoppedNextStateOnRevealedFiber γ δ a ha hγ h₀ hδ b hb haδ hstrict
        hstable hδs h).interior.1.1 ⟨z, hz⟩
    else stoppedReferenceExterior γ δ a ha hγ h₀ hδ ⟨z, hz⟩ := by
  by_cases hz : z ∈ δ.enclosed
  · simp only [dif_pos hz]
    exact (stoppedNextStateOnRevealedFiber γ δ a ha hγ h₀ hδ b hb haδ hstrict
      hstable hδs h).values ⟨z, hz⟩
  · simp only [dif_neg hz]
    have he := congrFun (stoppedNextState_retainedExterior_eq_reference
      γ δ a ha hγ h₀ hδ b hb haδ hstrict hstable hδs h) ⟨z, hz⟩
    exact he

/-- The joint retained-history/unexplored-interior law on the actual stopped
next-state fibre. -/
noncomputable def stoppedConditionalObservationLaw (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (haδ : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    (hδs : SimpleDiagonalLoop δ)
    [Fintype (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Nonempty (RevealedFiber γ δ a ha hγ h₀ hδ)] :
    PMF (({z : ℤ × ℤ // z ∉ δ.enclosed} → ℤ) × InteriorExtension δ b 0) :=
  (stoppedNextStateLaw γ δ a ha hγ h₀ hδ b hb haδ hstrict hstable hδs).map
    (fun s => (retainedExterior δ b s, s.interior))

/-- Exact domain--Markov/stable-fibre disintegration of the genuine stopped
next law.  The retained complement is the point mass determined by the
observation, and the fresh zero-normalized interior is uniform. -/
theorem stoppedConditionalObservationLaw_eq_product (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (haδ : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    (hδs : SimpleDiagonalLoop δ)
    [Fintype (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Nonempty (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Fintype (InteriorExtension δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ))]
    [Nonempty (InteriorExtension δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ))]
    [Fintype (InteriorExtension δ b 0)] [Nonempty (InteriorExtension δ b 0)] :
    stoppedConditionalObservationLaw γ δ a ha hγ h₀ hδ b hb haδ hstrict
      hstable hδs =
    pmfProduct (PMF.pure (stoppedReferenceExterior γ δ a ha hγ h₀ hδ))
      (interiorUniformLaw δ b 0) := by
  let μ := PMF.uniformOfFintype (RevealedFiber γ δ a ha hγ h₀ hδ)
  let F := stoppedNextStateOnRevealedFiber γ δ a ha hγ h₀ hδ b hb haδ hstrict
    hstable hδs
  let c := stoppedReferenceExterior γ δ a ha hγ h₀ hδ
  calc
    stoppedConditionalObservationLaw γ δ a ha hγ h₀ hδ b hb haδ hstrict
        hstable hδs =
        μ.map (fun h => (retainedExterior δ b (F h), (F h).interior)) := by
      rw [stoppedConditionalObservationLaw, stoppedNextStateLaw, PMF.map_comp]
      rfl
    _ = μ.map (fun h => (c, (F h).interior)) := by
      apply congrArg (fun f => μ.map f)
      funext h
      rw [stoppedNextState_retainedExterior_eq_reference]
    _ = pmfProduct (PMF.pure c) (μ.map (fun h => (F h).interior)) :=
      map_pair_left_eq_product μ c (fun h => (F h).interior)
    _ = pmfProduct (PMF.pure c)
        ((stoppedNextStateLaw γ δ a ha hγ h₀ hδ b hb haδ hstrict
          hstable hδs).map ShiftedCurrentWithInterior.interior) := by
      rw [stoppedNextStateLaw, PMF.map_comp]
      rfl
    _ = pmfProduct (PMF.pure c) (interiorUniformLaw δ b 0) := by
      rw [stoppedNextStateLaw_interior_eq_uniform]

@[simp] theorem stoppedConditionalObservationLaw_map_exterior (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (haδ : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    (hδs : SimpleDiagonalLoop δ)
    [Fintype (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Nonempty (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Fintype (InteriorExtension δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ))]
    [Nonempty (InteriorExtension δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ))]
    [Fintype (InteriorExtension δ b 0)] [Nonempty (InteriorExtension δ b 0)] :
    (stoppedConditionalObservationLaw γ δ a ha hγ h₀ hδ b hb haδ hstrict
      hstable hδs).map Prod.fst =
      PMF.pure (stoppedReferenceExterior γ δ a ha hγ h₀ hδ) := by
  rw [stoppedConditionalObservationLaw_eq_product, pmfProduct_map_fst]

@[simp] theorem stoppedConditionalObservationLaw_map_interior (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (haδ : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    (hδs : SimpleDiagonalLoop δ)
    [Fintype (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Nonempty (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Fintype (InteriorExtension δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ))]
    [Nonempty (InteriorExtension δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ))]
    [Fintype (InteriorExtension δ b 0)] [Nonempty (InteriorExtension δ b 0)] :
    (stoppedConditionalObservationLaw γ δ a ha hγ h₀ hδ b hb haδ hstrict
      hstable hδs).map Prod.snd = interiorUniformLaw δ b 0 := by
  rw [stoppedConditionalObservationLaw_eq_product, pmfProduct_map_snd]

/-- Allowed-interior stability at an arbitrary zero-normalized parent.  A
source-simple circuit which is raw outermost at the fixed reference parent
remains source-simple outermost, with the same exact level, after every
admissible resampling of its child interior.  This is the geometric certificate
needed before the same disintegration can be applied at a later current. -/
theorem sourceSimpleObservation_stable_of_allowedInteriorResampling
    (γ δ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (h₀ : InteriorExtension γ a 0)
    (houter : SourceOutermostChild δ (interiorRoot γ a 0 zero_even h₀))
    (hδs : SimpleDiagonalLoop δ)
    (h : ShellFiber γ δ a 0 zero_even h₀ houter.1) :
    SourceSimpleOutermostChild δ (interiorRoot γ a 0 zero_even h.1) ∧
      circuitHeight δ (extendedHeight γ h.1) =
        childLevel γ δ zero_even h₀ houter.1 := by
  have hR : ShellResampling δ (extendedHeight γ h₀) (extendedHeight γ h.1) :=
    shellResampling_of_shellFiber a 0 zero_even h₀ houter.1 h
  refine ⟨SourceSimpleSaturation.sourceSimpleOutermostChild_shellResampling
    houter hδs rfl rfl rfl hR, ?_⟩
  exact hR.2 (δ.circuit.head δ.circuit_ne) (List.head_mem δ.circuit_ne)

end
end SquareIce.RaySpinka.AdaptiveConditionalLaw
