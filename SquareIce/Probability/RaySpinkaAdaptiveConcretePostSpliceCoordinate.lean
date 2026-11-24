import SquareIce.Probability.RaySpinkaAdaptiveConcreteLoopProbability

/-!
# Finite post-splice height coordinates

Two deliberately finite coordinate computations supplement the adaptive splice.
First, ordered pairs sampled independently from the explicit diamond adaptive
fibre all satisfy its common-zero-loop predicate. At the centre, the first
spliced height is the second donor height. Reflecting only that donor is an
involution which preserves the pair law and negates this coordinate. Since the
constructed centre height is `2` or `-2`, every real observable of the first
post-splice centre coordinate consequently has the exact fair two-point mean.
This is a coordinate law on the explicit finite fibre, not a random law for all
original colourings.

Second, for the original adaptive common-zero splice, every coordinate outside
all possible splice enclosures is exactly the original first height. The first
mixed marginal therefore gives an exact first-post-splice coordinate marginal.
The empty-observation diamond instance retains the finite uniform colouring law.
No all-region output law, loop estimate at other scales, coupling, mixing,
bracket, or QIP assertion is made.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {V H K : Type*} [Fintype V] [Fintype K]

/-- Independent ordered pairs from the explicit finite adaptive fibre. -/
noncomputable def diamondAdaptiveFiberPairLaw :
    PMF (DiamondAdaptiveFiber × DiamondAdaptiveFiber) :=
  diamondAdaptiveUniformLaw.bind fun c =>
    diamondAdaptiveUniformLaw.map fun d => (c, d)

private def diamondFiberLoopCertificate (c : DiamondAdaptiveFiber) :
    CertifiedLevelLoop (diamondHeight c) 0 6 where
  circuit := diamondCircuit
  enclosed := diamond 2
  exterior := diamondParentGeometry.exterior
  target_mem := diamondParentGeometry.target_mem
  circuit_subset := diamondParentGeometry.circuit_subset
  exterior_not_mem := diamondParentGeometry.exterior_not_mem
  exterior_not_circuit := diamondParentGeometry.exterior_not_circuit
  separates := diamondParentGeometry.separates
  level z hz := by rw [diamondHeight_circuit c hz]; norm_num
  circuit_ne := diamondParentGeometry.circuit_ne

/-- Every ordered pair from the explicit finite adaptive fibre has the actual
common-zero loop used by the splice. -/
theorem diamondAdaptiveFiberCommonZeroLoop (c d : DiamondAdaptiveFiber) :
    CommonZeroHeightLoop DiamondLoopSuccessState (diamondHeight c) (diamondHeight d) := by
  let γ := diamondFiberLoopCertificate c
  let C : Finset (CertifiedLevelLoop (diamondHeight c) 0 6) := {γ}
  have hC : C.Nonempty := Finset.singleton_nonempty γ
  have houter : outermostEnclosedLoop C hC = γ := by
    have hm := outermostEnclosedLoop_mem C hC
    simpa [C] using hm
  refine ⟨C, hC, ?_⟩
  dsimp only
  rw [houter]
  refine ⟨(outermostLoop?_eq_some C hC).trans (congrArg some houter), ?_, rfl, rfl, ?_⟩
  · rfl
  · intro z hz
    change z ∈ diamondCircuit at hz
    exact ⟨diamondHeight_circuit c hz, diamondHeight_circuit d hz⟩

/-- The first common-interior-spliced height, evaluated at one lattice point. -/
noncomputable def diamondAdaptiveFirstPostSpliceCoordinate
    (p : DiamondAdaptiveFiber × DiamondAdaptiveFiber) (z : ℤ × ℤ) : ℤ :=
  (commonZeroHeightPair DiamondLoopSuccessState
    (diamondHeight p.1) (diamondHeight p.2)).1 z

/-- Reflect the second, donor fibre and leave the first fibre fixed. -/
noncomputable def diamondAdaptiveSecondReflection :
    (DiamondAdaptiveFiber × DiamondAdaptiveFiber) ≃
      (DiamondAdaptiveFiber × DiamondAdaptiveFiber) :=
  Equiv.prodCongr (Equiv.refl _) diamondFiberReflection

private lemma diamondAdaptiveFiberPairLaw_snd :
    diamondAdaptiveFiberPairLaw.map Prod.snd = diamondAdaptiveUniformLaw := by
  simp [diamondAdaptiveFiberPairLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  exact PMF.map_id _

private lemma diamondAdaptiveFirstPostSpliceCoordinate_of_mem
    (p : DiamondAdaptiveFiber × DiamondAdaptiveFiber) {z : ℤ × ℤ}
    (hz : z ∈ diamond 2) :
    diamondAdaptiveFirstPostSpliceCoordinate p z = diamondHeight p.2 z := by
  simp [diamondAdaptiveFirstPostSpliceCoordinate, commonZeroHeightPair,
    commonInteriorHeightPair, spliceHeightWithin, DiamondLoopSuccessState, hz]

private lemma diamondAdaptiveFirstPostSpliceCoordinate_zero
    (p : DiamondAdaptiveFiber × DiamondAdaptiveFiber) :
    diamondAdaptiveFirstPostSpliceCoordinate p 0 = diamondHeight p.2 0 :=
  diamondAdaptiveFirstPostSpliceCoordinate_of_mem p (by norm_num [mem_diamond])

/-- Donor reflection negates the actual first post-splice centre height. -/
theorem diamondAdaptiveFirstPostSpliceCoordinate_reflection
    (p : DiamondAdaptiveFiber × DiamondAdaptiveFiber) :
    diamondAdaptiveFirstPostSpliceCoordinate (diamondAdaptiveSecondReflection p) 0 =
      -diamondAdaptiveFirstPostSpliceCoordinate p 0 := by
  change diamondAdaptiveFirstPostSpliceCoordinate
    (p.1, diamondFiberReflection p.2) 0 = _
  rw [diamondAdaptiveFirstPostSpliceCoordinate_zero,
    diamondAdaptiveFirstPostSpliceCoordinate_zero, diamondHeight_zero,
    diamondHeight_zero, diamondAnchor_reflection]

/-- The independent finite-fibre pair law is invariant under donor reflection. -/
theorem diamondAdaptiveFiberPairLaw_map_reflection :
    diamondAdaptiveFiberPairLaw.map diamondAdaptiveSecondReflection =
      diamondAdaptiveFiberPairLaw := by
  change diamondAdaptiveFiberPairLaw.map
    (fun p => (p.1, diamondFiberReflection p.2)) = _
  unfold diamondAdaptiveFiberPairLaw
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  apply congrArg (PMF.bind diamondAdaptiveUniformLaw)
  funext c
  calc
    diamondAdaptiveUniformLaw.map (fun d => (c, diamondFiberReflection d)) =
        (diamondAdaptiveUniformLaw.map diamondFiberReflection).map
          (fun d => (c, d)) := by rw [PMF.map_comp]; rfl
    _ = diamondAdaptiveUniformLaw.map (fun d => (c, d)) := by
      rw [diamondAdaptiveUniformLaw_map_reflection]

/-- The exact nonconstant two-point law of the first post-splice centre height
on the explicit finite adaptive fibre. The pair is successful by
`diamondAdaptiveFiberCommonZeroLoop`; no wider original-colouring marginal is
asserted. -/
theorem diamondAdaptiveFirstPostSpliceCoordinate_expect (F : ℤ → ℝ) :
    Coupling.expect diamondAdaptiveFiberPairLaw
      (fun p => F (diamondAdaptiveFirstPostSpliceCoordinate p 0)) =
        (F 2 + F (-2)) / 2 := by
  have hcomp := Coupling.expect_comp_of_map diamondAdaptiveFiberPairLaw
    diamondAdaptiveUniformLaw Prod.snd diamondAdaptiveFiberPairLaw_snd
    (fun c => F (diamondHeight c 0))
  have hleft : Coupling.expect diamondAdaptiveFiberPairLaw
      (fun p => F (diamondAdaptiveFirstPostSpliceCoordinate p 0)) =
      Coupling.expect diamondAdaptiveFiberPairLaw
        (fun p => F (diamondHeight p.2 0)) := by
    apply congrArg
    funext p
    rw [diamondAdaptiveFirstPostSpliceCoordinate_zero]
  rw [hleft, hcomp]
  change Coupling.expect (PMF.uniformOfFintype DiamondAdaptiveFiber) _ = _
  rw [expect_uniformOfFintype]
  let sign : DiamondAdaptiveFiber → Bool := fun c => decide (0 < diamondAnchor c)
  have hflip : ∀ c, sign (diamondFiberReflection c) = !sign c := by
    intro c
    dsimp [sign]
    rw [diamondAnchor_reflection]
    rcases abs_two_cases (diamondAnchor_abs c) with h | h <;> simp [h]
  have hfair := fair_sign_average sign diamondFiberReflection hflip
    (fun b => if b then F 2 else F (-2))
  rw [show (𝔼 c : DiamondAdaptiveFiber, F (diamondHeight c 0)) =
      (𝔼 c : DiamondAdaptiveFiber,
        (fun b => if b then F 2 else F (-2)) (sign c)) by
    apply Finset.expect_congr rfl
    intro c _hc
    rw [diamondHeight_zero]
    rcases abs_two_cases (diamondAnchor_abs c) with h | h <;> simp [sign, h]]
  simpa [add_comm] using hfair

/-- Outside every possible enclosure, the first post-splice coordinate has the
exact original first-height marginal. Success and failure branches are both
retained; the second height is irrelevant to this coordinate computation. -/
theorem adaptiveCommonZeroHeightSplice_first_exteriorCoordinate
    {v : ℤ × ℤ} (M : FiniteColoringModel V) (ι : H → K → V)
    (τ : Coloring M → H) [Nonempty (Coloring M)]
    (hτ : AdaptiveObservationRule ι τ) (new : H → AdaptiveLoopState v)
    (height height' : Coloring M → ℤ × ℤ → ℤ) {z : ℤ × ℤ}
    (hz : ∀ h, z ∉ (new h).unprimed) :
    (adaptiveCommonZeroHeightSplice M ι τ new height height').map
      (fun q => q.2.2.1 z) =
        (PMF.uniformOfFintype (Coloring M)).map (fun c => height c z) := by
  classical
  have h := congrArg (PMF.map (fun c : Coloring M => height c z))
    (adaptiveCommonInteriorCoupling_fst M ι τ hτ)
  rw [PMF.map_comp] at h
  rw [adaptiveCommonZeroHeightSplice, PMF.map_comp]
  convert h using 1
  congr 1
  funext q
  by_cases hs : CommonZeroHeightLoop (new q.1) (height q.2.1) (height' q.2.2)
  · simp only [Function.comp_apply, if_pos hs]
    exact (commonZeroHeightPair_eq_exterior_of_not_mem (hz q.1)).1
  · simp [hs]

local instance diamondPostSpliceColoringNonempty : Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- On the original reveal-empty diamond splice, the first post-splice height
at any coordinate outside the radius-two diamond has exactly the uniform
mixture of the genuinely assigned sampled heights. -/
theorem adaptiveDiamondFirstPostSplice_exteriorCoordinateLaw
    {z : ℤ × ℤ} (hz : z ∉ diamond 2) :
    (adaptiveCommonZeroHeightSplice diamondModel
      (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())
      (fun _ => DiamondLoopSuccessState) diamondSampledHeight diamondSampledHeight).map
      (fun q => q.2.2.1 z) =
    (PMF.uniformOfFintype (Coloring diamondModel)).map
      (fun c => diamondSampledHeight c z) := by
  apply adaptiveCommonZeroHeightSplice_first_exteriorCoordinate diamondModel
    (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())
    (by intro c d _hcd; rfl)
  intro h
  exact hz

end

end SquareIce.RaySpinka
