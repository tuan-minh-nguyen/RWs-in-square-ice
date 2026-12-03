import SquareIce.Probability.RaySpinkaSourceSimpleRecursion
import SquareIce.Probability.RaySpinkaInitialLoopPosterior

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Exact shifted current laws for the source-simple next step

The source-simple recursion normalizes every newly selected circuit by a
constant shift.  Here that shift is implemented on the actual finite
`InteriorExtension` carrier and on its uniform domain--Markov posterior.  The
normalization map is an explicit equivalence, not a change of boundary data or
a newly assumed law.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleRecursion
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Translate an actual anchored interior height from boundary level `H` to
boundary level `K`, without changing its domain or law carrier geometry. -/
def translateInterior (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H K : ℤ)
    (h : InteriorExtension γ a H) : InteriorExtension γ a K where
  val :=
    { val := fun z => h.1.1 z + (K - H)
      property := by
        refine ⟨?_, ?_⟩
        · intro z w hzw
          rw [show (h.1.1 z + (K - H)) - (h.1.1 w + (K - H)) =
            h.1.1 z - h.1.1 w by ring]
          exact h.1.2.1 hzw
        · have ha := h.1.2.2
          dsimp only
          omega }
  property := by
    intro z hz
    have hb := h.2 z hz
    dsimp only
    omega

@[simp] lemma translateInterior_apply (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H K : ℤ)
    (h : InteriorExtension γ a H) (z : (γ.enclosed : Set (ℤ × ℤ))) :
    (translateInterior γ a H K h).1.1 z = h.1.1 z + (K - H) := rfl

/-- Translation as a self-contained equivalence of the two exact finite
interior fibres. -/
def interiorTranslateEquiv (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H K : ℤ) :
    InteriorExtension γ a H ≃ InteriorExtension γ a K where
  toFun := translateInterior γ a H K
  invFun := translateInterior γ a K H
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    simp only [translateInterior_apply]
    ring
  right_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    simp only [translateInterior_apply]
    ring

/-- The particular translation which implements the source's next-iteration
height shift at the currently revealed child. -/
def interiorNormalizeEquiv (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) :
    InteriorExtension γ a H ≃ InteriorExtension γ a 0 :=
  interiorTranslateEquiv γ a H 0

@[simp] lemma interiorNormalizeEquiv_apply (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ)
    (h : InteriorExtension γ a H) (z : (γ.enclosed : Set (ℤ × ℤ))) :
    (interiorNormalizeEquiv γ a H h).1.1 z = h.1.1 z - H := by
  change h.1.1 z + (0 - H) = h.1.1 z - H
  ring

/-- The exact uniform law is transported by boundary-level translation. -/
theorem interiorUniformLaw_map_translate (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H K : ℤ)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    [Fintype (InteriorExtension γ a K)] [Nonempty (InteriorExtension γ a K)] :
    (interiorUniformLaw γ a H).map (interiorTranslateEquiv γ a H K) =
      interiorUniformLaw γ a K := by
  let e := interiorTranslateEquiv γ a H K
  change (PMF.uniformOfFintype (InteriorExtension γ a H)).map e =
    PMF.uniformOfFintype (InteriorExtension γ a K)
  apply PMF.ext
  intro c
  rw [PMF.map_apply]
  conv_lhs => rw [← e.apply_symm_apply c]
  simp only [Equiv.apply_eq_iff_eq, PMF.uniformOfFintype_apply]
  rw [tsum_ite_eq' (e.symm c), Fintype.card_congr e]

/-- Zero-height normalization of the genuine revealed-child posterior. -/
noncomputable def normalizedRevealedLoopPosterior (γ δ : LoopGeometry v)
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
      (initialInteriorEquiv γ a ha hγ h₀) hδ))]
    [Fintype (InteriorExtension δ b 0)] [Nonempty (InteriorExtension δ b 0)] :
    PMF (InteriorExtension δ b 0) :=
  (revealedLoopPosterior γ δ a ha hγ h₀ hδ b hb haδ hstrict hstable).map
    (interiorNormalizeEquiv δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ))

/-- The shifted next-state marginal is exactly the zero-boundary uniform law
on the same source child, with no surviving-depth conditioning. -/
theorem normalizedRevealedLoopPosterior_eq_interiorUniformLaw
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
      (initialInteriorEquiv γ a ha hγ h₀) hδ))]
    [Fintype (InteriorExtension δ b 0)] [Nonempty (InteriorExtension δ b 0)] :
    normalizedRevealedLoopPosterior γ δ a ha hγ h₀ hδ b hb haδ hstrict hstable =
      interiorUniformLaw δ b 0 := by
  rw [normalizedRevealedLoopPosterior,
    revealedLoopPosterior_eq_interiorUniformLaw]
  unfold interiorNormalizeEquiv
  apply interiorUniformLaw_map_translate

/-- The zero-normalized current associated to an actual initial source
configuration. -/
noncomputable def initialSourceCurrent (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h : Height01 γ.enclosed) : ShiftedCurrent v where
  currentHeight := extendedHeight γ (initialInteriorEquiv γ a ha hγ h)
  root := initialParent γ a ha hγ h
  root_height := rfl

@[simp] theorem initialSourceCurrent_apply_of_mem (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h : Height01 γ.enclosed)
    {z : ℤ × ℤ} (hz : z ∈ γ.enclosed) :
    (initialSourceCurrent γ a ha hγ h).currentHeight z = h.1 ⟨z, hz⟩ := by
  simp [initialSourceCurrent, extendedHeight, extendInterior, hz]
  rfl

/-- On a proved source-stable revealed fibre, the restricted selector chooses
exactly the revealed domain and level. -/
theorem exists_sourceSimpleSelection_onRevealedFiber (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    (hδs : SimpleDiagonalLoop δ)
    (h : RevealedFiber γ δ a ha hγ h₀ hδ) :
    ∃ ε : SourceSimpleEligibleChild (initialSourceCurrent γ a ha hγ h.1).root,
      sourceSimpleOutermostChild?
        (initialSourceCurrent γ a ha hγ h.1).root = some ε ∧
      ε.1.enclosed = δ.enclosed ∧
      circuitHeight ε.1 (initialSourceCurrent γ a ha hγ h.1).currentHeight =
        childLevel γ δ zero_even (initialInteriorEquiv γ a ha hγ h₀) hδ := by
  have href : SourceOutermostChild δ (initialParent γ a ha hγ h₀) :=
    (hstable h₀ (remainingShell_self γ δ a ha hγ h₀ hδ)).1
  let hs : ShellFiber γ δ a 0 zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ :=
    ⟨initialInteriorEquiv γ a ha hγ h.1,
      (remainingShell_iff_mem_shellFiber γ δ a ha hγ h₀ hδ h.1).mp h.2.1⟩
  obtain ⟨ε, hselect, hdom, hlevel⟩ :=
    SourceSimpleSaturation.exists_sourceSimpleOutermost_shellFiber
      (γ := γ) (δ := δ) a 0 zero_even
      (initialInteriorEquiv γ a ha hγ h₀) href hδs hs
  exact ⟨ε, hselect, hdom, hlevel⟩

/-- The actual selected representative on each revealed-fibre sample. -/
noncomputable def selectedOnRevealedFiber (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    (hδs : SimpleDiagonalLoop δ)
    (h : RevealedFiber γ δ a ha hγ h₀ hδ) :
    SourceSimpleEligibleChild (initialSourceCurrent γ a ha hγ h.1).root :=
  Classical.choose (exists_sourceSimpleSelection_onRevealedFiber
    γ δ a ha hγ h₀ hδ hstable hδs h)

theorem selectedOnRevealedFiber_spec (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    (hδs : SimpleDiagonalLoop δ)
    (h : RevealedFiber γ δ a ha hγ h₀ hδ) :
    sourceSimpleOutermostChild?
        (initialSourceCurrent γ a ha hγ h.1).root =
          some (selectedOnRevealedFiber γ δ a ha hγ h₀ hδ hstable hδs h) ∧
      (selectedOnRevealedFiber γ δ a ha hγ h₀ hδ hstable hδs h).1.enclosed =
        δ.enclosed ∧
      circuitHeight
          (selectedOnRevealedFiber γ δ a ha hγ h₀ hδ hstable hδs h).1
          (initialSourceCurrent γ a ha hγ h.1).currentHeight =
        childLevel γ δ zero_even (initialInteriorEquiv γ a ha hγ h₀) hδ :=
  Classical.choose_spec (exists_sourceSimpleSelection_onRevealedFiber
    γ δ a ha hγ h₀ hδ hstable hδs h)

/-- A next state contains both the full shifted current height (and hence the
retained exterior history) and its unexplored zero-boundary child interior. -/
structure ShiftedCurrentWithInterior (δ : LoopGeometry v)
    (b : (δ.enclosed : Set (ℤ × ℤ))) where
  current : ShiftedCurrent v
  interior : InteriorExtension δ b 0
  domain : current.root.certificate.enclosed = δ.enclosed
  values : ∀ z : (δ.enclosed : Set (ℤ × ℤ)),
    current.currentHeight z.1 = interior.1.1 z

/-- The actual full shifted next state after running the source selector on a
conditioned revealed-fibre sample. -/
noncomputable def stoppedNextStateOnRevealedFiber (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (haδ : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    (hδs : SimpleDiagonalLoop δ)
    (h : RevealedFiber γ δ a ha hγ h₀ hδ) :
    ShiftedCurrentWithInterior δ b where
  current := shiftedCurrentOfSelection
    (initialSourceCurrent γ a ha hγ h.1)
    (selectedOnRevealedFiber γ δ a ha hγ h₀ hδ hstable hδs h)
  interior := interiorNormalizeEquiv δ b (childLevel γ δ zero_even
      (initialInteriorEquiv γ a ha hγ h₀) hδ)
    (revealedLoopChildEquiv γ δ a ha hγ h₀ hδ b hb haδ hstrict hstable h)
  domain := (selectedOnRevealedFiber_spec
    γ δ a ha hγ h₀ hδ hstable hδs h).2.1
  values := by
    intro z
    rw [shiftedCurrentOfSelection_apply, interiorNormalizeEquiv_apply]
    have hlevel : (selectedChild (initialSourceCurrent γ a ha hγ h.1)
        (selectedOnRevealedFiber γ δ a ha hγ h₀ hδ hstable hδs h)).height =
        childLevel γ δ zero_even (initialInteriorEquiv γ a ha hγ h₀) hδ :=
      (selectedOnRevealedFiber_spec
        γ δ a ha hγ h₀ hδ hstable hδs h).2.2
    rw [hlevel]
    congr 1
    rw [initialSourceCurrent_apply_of_mem γ a ha hγ h.1 (hδ.1 z.2)]
    rfl

/-- The full state is literally the output of the catalogue-driven next
operation, not a candidate supplied independently of the selector. -/
theorem sourceSimpleNext?_onRevealedFiber (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (haδ : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    (hδs : SimpleDiagonalLoop δ)
    (h : RevealedFiber γ δ a ha hγ h₀ hδ) :
    sourceSimpleNext? (initialSourceCurrent γ a ha hγ h.1) =
      some (stoppedNextStateOnRevealedFiber γ δ a ha hγ h₀ hδ b hb haδ hstrict
        hstable hδs h).current := by
  rw [sourceSimpleNext?, (selectedOnRevealedFiber_spec
    γ δ a ha hγ h₀ hδ hstable hδs h).1]
  rfl

/-- Values in the retained parent exterior are unchanged before the common
normalization shift, so the full next state retains the exact exterior
history together with its newly revealed boundary level. -/
theorem stoppedNextState_retained_exterior (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (haδ : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    (hδs : SimpleDiagonalLoop δ)
    (h : RevealedFiber γ δ a ha hγ h₀ hδ)
    {z : ℤ × ℤ} (hzγ : z ∈ γ.enclosed) (hzδ : z ∉ δ.enclosed) :
    (stoppedNextStateOnRevealedFiber γ δ a ha hγ h₀ hδ b hb haδ hstrict
      hstable hδs h).current.currentHeight z =
      h₀.1 ⟨z, hzγ⟩ - childLevel γ δ zero_even
        (initialInteriorEquiv γ a ha hγ h₀) hδ := by
  change (shiftedCurrentOfSelection (initialSourceCurrent γ a ha hγ h.1)
    (selectedOnRevealedFiber γ δ a ha hγ h₀ hδ hstable hδs h)).currentHeight z = _
  rw [shiftedCurrentOfSelection_apply]
  have hlevel : (selectedChild (initialSourceCurrent γ a ha hγ h.1)
      (selectedOnRevealedFiber γ δ a ha hγ h₀ hδ hstable hδs h)).height =
      childLevel γ δ zero_even (initialInteriorEquiv γ a ha hγ h₀) hδ :=
    (selectedOnRevealedFiber_spec γ δ a ha hγ h₀ hδ hstable hδs h).2.2
  rw [hlevel, initialSourceCurrent_apply_of_mem γ a ha hγ h.1 hzγ,
    h.2.1.1 ⟨z, hzγ⟩ hzδ]

/-- The executable stopped nonterminal next-state law on the actual source
observation fibre.  The no-child stop is the separate exact `none` branch of
`sourceSimpleNext?`; no artificial continuation is used on either branch. -/
noncomputable def stoppedNextStateLaw (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (haδ : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ)
    (hδs : SimpleDiagonalLoop δ)
    [Fintype (RevealedFiber γ δ a ha hγ h₀ hδ)]
    [Nonempty (RevealedFiber γ δ a ha hγ h₀ hδ)] :
    PMF (ShiftedCurrentWithInterior δ b) :=
  (PMF.uniformOfFintype (RevealedFiber γ δ a ha hγ h₀ hδ)).map
    (stoppedNextStateOnRevealedFiber γ δ a ha hγ h₀ hδ b hb haδ hstrict
      hstable hδs)

/-- The unobserved-interior marginal of the full next state is exactly the
normalized revealed-child posterior. -/
theorem stoppedNextStateLaw_map_interior (γ δ : LoopGeometry v)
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
    (stoppedNextStateLaw γ δ a ha hγ h₀ hδ b hb haδ hstrict hstable hδs).map
      ShiftedCurrentWithInterior.interior =
      normalizedRevealedLoopPosterior γ δ a ha hγ h₀ hδ b hb haδ hstrict hstable := by
  rw [stoppedNextStateLaw, normalizedRevealedLoopPosterior,
    revealedLoopPosterior, PMF.map_comp, PMF.map_comp]
  rfl

/-- Literal downstream next-state marginal: the full shifted current state has
exactly the uniform zero-boundary law on its unexplored child interior. -/
theorem stoppedNextStateLaw_interior_eq_uniform (γ δ : LoopGeometry v)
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
    (stoppedNextStateLaw γ δ a ha hγ h₀ hδ b hb haδ hstrict hstable hδs).map
      ShiftedCurrentWithInterior.interior = interiorUniformLaw δ b 0 := by
  rw [stoppedNextStateLaw_map_interior,
    normalizedRevealedLoopPosterior_eq_interiorUniformLaw]

end
end SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw
