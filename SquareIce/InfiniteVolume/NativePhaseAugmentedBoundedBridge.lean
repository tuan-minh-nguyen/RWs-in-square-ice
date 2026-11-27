/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativePhaseCumulativeN2Bridge

/-!
# A bounded covariant cumulative cutoff on the actual augmented carrier

An `AugmentedBoundedCovariantFaceField` lives on `Environment × Phase` and
covaries under `augTranslate`; it is not a scalar field on `Environment` and
has no finite-range premise. The canonical native finite dyadic sum gives
such a field. Its three native gradient identities hold on one common event
of the product law `D.π.prod phaseLaw`.

For the response interface, one product-law gradient premise directly
represents the literal full-height-minus-cutoff increment by the existing
native `L²` tail. No unphased promotion, odd-covariance inference, or
multiplicity/fairness estimate is used.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativeSpectralGradient

noncomputable section

/-- If every right-hand section holds almost everywhere, the predicate holds
for the product measure. Countability replaces joint measurability: the
exceptional set is covered by countably many null rectangles. -/
lemma ae_prod_of_forall_right
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] [Countable β]
    {p : α × β → Prop} (h : ∀ y, ∀ᵐ x ∂μ, p (x, y)) :
    ∀ᵐ z ∂μ.prod ν, p z := by
  let bad : β → Set (α × β) := fun y => {x | ¬p (x, y)} ×ˢ {y}
  have hbad : (μ.prod ν) (⋃ y, bad y) = 0 := by
    apply measure_iUnion_null
    intro y
    dsimp [bad]
    rw [Measure.prod_prod]
    have hy : μ {x | ¬p (x, y)} = 0 := h y
    rw [hy, zero_mul]
  apply measure_mono_null (t := ⋃ y, bad y) ?_ hbad
  intro z hz
  refine Set.mem_iUnion.mpr ⟨z.2, ?_⟩
  exact ⟨hz, rfl⟩

/-- Bounded covariant real face data on the exact phase-augmented carrier.
Covariance includes the phase change under odd translations. -/
structure AugmentedBoundedCovariantFaceField where
  toFun : Ω → Lattice → ℝ
  measurable_toFun : ∀ x, Measurable (fun a => toFun a x)
  bound : ℝ
  norm_le : ∀ a x, ‖toFun a x‖ ≤ bound
  covariant : ∀ z a x, toFun (augTranslate z a) x = toFun a (x + z)

/-- Reindex a two-phase field on the product carrier without averaging or
restricting to phase zero. -/
noncomputable def toAugmentedBoundedCovariantFaceField
    (F : BoundedCovariantPhaseFaceField) : AugmentedBoundedCovariantFaceField where
  toFun a x := F.toFun a.2 a.1 x
  measurable_toFun x := by
    have h0 : Measurable (fun a : Ω => F.toFun 0 a.1 x) :=
      (F.measurable_toFun 0 x).comp measurable_fst
    have h1 : Measurable (fun a : Ω => F.toFun 1 a.1 x) :=
      (F.measurable_toFun 1 x).comp measurable_fst
    have hs : MeasurableSet {a : Ω | a.2 = 0} :=
      measurable_snd (MeasurableSet.singleton 0)
    have heq : (fun a : Ω => F.toFun a.2 a.1 x) =
        (fun a : Ω => if a.2 = 0 then F.toFun 0 a.1 x else F.toFun 1 a.1 x) := by
      funext a
      rcases phase_eq_zero_or_one a.2 with ha | ha
      · simp [ha]
      · simp [ha]
    rw [heq]
    exact Measurable.ite hs h0 h1
  bound := F.bound
  norm_le a x := F.norm_le a.2 a.1 x
  covariant z a x := by
    change F.toFun (phaseIncrement z + a.2) (translate z a.1) x = F.toFun a.2 a.1 (x + z)
    rw [add_comm, F.covariant]

@[simp] theorem toAugmentedBoundedCovariantFaceField_apply
    (F : BoundedCovariantPhaseFaceField) (a : Ω) (x : Lattice) :
    (toAugmentedBoundedCovariantFaceField F).toFun a x = F.toFun a.2 a.1 x := rfl

/-- The three-path dictionary on one product law, rather than a family of
sectionwise statements on `D.π`. -/
structure AugmentedCumulativeCutoffDictionary
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (N : ℕ) where
  negYPath : ComponentFacePath 0 (-step 1)
  negXPath : ComponentFacePath 0 (-step 0)
  negDiagonalPath : ComponentFacePath 0 (-(step 0 + step 1))
  negY_gradient : ∀ᵐ a ∂law D,
    G.toFun a (-step 1) - G.toFun a 0 =
      cumulativePhasePathSum D N a.2 a.1 negYPath
  negX_gradient : ∀ᵐ a ∂law D,
    G.toFun a (-step 0) - G.toFun a 0 =
      cumulativePhasePathSum D N a.2 a.1 negXPath
  negDiagonal_gradient : ∀ᵐ a ∂law D,
    G.toFun a (-(step 0 + step 1)) - G.toFun a 0 =
      cumulativePhasePathSum D N a.2 a.1 negDiagonalPath

/-- Lift every phase section of the old dictionary to the product carrier. -/
noncomputable def PhaseCumulativeCutoffDictionary.toAugmented
    {D : StationaryModel} {F : BoundedCovariantPhaseFaceField} {N : ℕ}
    (C : PhaseCumulativeCutoffDictionary D F N) :
    AugmentedCumulativeCutoffDictionary D
      (toAugmentedBoundedCovariantFaceField F) N where
  negYPath := C.negYPath
  negXPath := C.negXPath
  negDiagonalPath := C.negDiagonalPath
  negY_gradient := ae_prod_of_forall_right C.negY_gradient
  negX_gradient := ae_prod_of_forall_right C.negX_gradient
  negDiagonal_gradient := ae_prod_of_forall_right C.negDiagonal_gradient

/-- The literal native cumulative finite dyadic sum on `Environment × Phase`. -/
noncomputable def cumulativeAugmentedFaceField (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) : AugmentedBoundedCovariantFaceField :=
  toAugmentedBoundedCovariantFaceField (cumulativeNormalizedPhaseField D hfinite N)

@[simp] theorem cumulativeAugmentedFaceField_apply (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (a : Ω) (x : Lattice) :
    (cumulativeAugmentedFaceField D hfinite N).toFun a x =
      (cumulativeNormalizedPhaseField D hfinite N).toFun a.2 a.1 x := rfl

/-- Full native covariance, including the independent phase coordinate. -/
theorem cumulativeAugmentedFaceField_covariant (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (z : Lattice) (a : Ω) (x : Lattice) :
    (cumulativeAugmentedFaceField D hfinite N).toFun (augTranslate z a) x =
      (cumulativeAugmentedFaceField D hfinite N).toFun a (x + z) :=
  (cumulativeAugmentedFaceField D hfinite N).covariant z a x

/-- The canonical native three-path dictionary for the augmented field. -/
noncomputable def nativeAugmentedCumulativeCutoffDictionary (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) :
    AugmentedCumulativeCutoffDictionary D (cumulativeAugmentedFaceField D hfinite N) N :=
  PhaseCumulativeCutoffDictionary.toAugmented
    (nativePhaseCumulativeCutoffDictionary D hfinite N)

/-- All three native gradients hold simultaneously on one event of `law D`. -/
theorem nativeAugmentedCumulativeCutoffDictionary_all_three (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) :
    let G := cumulativeAugmentedFaceField D hfinite N
    let C := nativeAugmentedCumulativeCutoffDictionary D hfinite N
    ∀ᵐ a ∂law D,
      (G.toFun a (-step 1) - G.toFun a 0 =
          cumulativePhasePathSum D N a.2 a.1 C.negYPath) ∧
      (G.toFun a (-step 0) - G.toFun a 0 =
          cumulativePhasePathSum D N a.2 a.1 C.negXPath) ∧
      (G.toFun a (-(step 0 + step 1)) - G.toFun a 0 =
          cumulativePhasePathSum D N a.2 a.1 C.negDiagonalPath) := by
  dsimp only
  filter_upwards [(nativeAugmentedCumulativeCutoffDictionary D hfinite N).negY_gradient,
    (nativeAugmentedCumulativeCutoffDictionary D hfinite N).negX_gradient,
    (nativeAugmentedCumulativeCutoffDictionary D hfinite N).negDiagonal_gradient]
    with a hY hX hD
  exact ⟨hY, hX, hD⟩

/-- The literal full-height-minus-cutoff increment of an augmented field. -/
noncomputable def augmentedOmittedIncrement
    (G : AugmentedBoundedCovariantFaceField) (x : Lattice) (a : Ω) : ℂ :=
  (((normalizedHeight a.1 x - normalizedHeight a.1 0 : ℤ) : ℝ) : ℂ) -
    ((G.toFun a x - G.toFun a 0 : ℝ) : ℂ)

/-- Reindexing preserves the response integrand exactly. -/
theorem augmentedOmittedIncrement_toAugmented
    (F : BoundedCovariantPhaseFaceField) (x : Lattice) (a : Ω) :
    augmentedOmittedIncrement (toAugmentedBoundedCovariantFaceField F) x a =
      phaseOmittedIncrement F x a := rfl

/-- A joint-law gradient identifies the native residual with the literal
omitted increment, without a sectionwise premise. -/
theorem nativePhaseResidual_eq_augmentedOmittedIncrement
    (D : StationaryModel) (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    {x : Lattice} (p : ComponentFacePath 0 x)
    (hgradient : ∀ᵐ a ∂law D,
      G.toFun a x - G.toFun a 0 = cumulativePhasePathSum D N a.2 a.1 p) :
    ∀ᵐ a ∂law D, nativePhaseResidual D N a.2 p a.1 =
      augmentedOmittedIncrement G x a := by
  filter_upwards [hgradient] with a ha
  simp only [nativePhaseResidual, augmentedOmittedIncrement, ha]
  push_cast
  ring

/-- The omitted increment as an `L²` element, directly from a joint gradient. -/
noncomputable def augmentedOmittedIncrementLp
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ᵐ a ∂law D,
      G.toFun a x - G.toFun a 0 = cumulativePhasePathSum D N a.2 a.1 p) : phaseH D :=
  ((Lp.memLp (nativePhaseComplexTail D E hradius N x)).ae_eq
    ((coeFn_nativePhaseComplexTail D E hradius hβ N p).trans
      (nativePhaseResidual_eq_augmentedOmittedIncrement D N G p hgradient))).toLp
    (augmentedOmittedIncrement G x)

/-- The constructed `L²` element retains the literal augmented integrand. -/
theorem coeFn_augmentedOmittedIncrementLp
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ᵐ a ∂law D,
      G.toFun a x - G.toFun a 0 = cumulativePhasePathSum D N a.2 a.1 p) :
    augmentedOmittedIncrementLp D E hradius hβ N G p hgradient =ᵐ[law D]
      augmentedOmittedIncrement G x := by
  unfold augmentedOmittedIncrementLp
  exact MemLp.coeFn_toLp _

/-- Path independence and identification with the existing native tail. -/
theorem augmentedOmittedIncrementLp_eq_nativePhaseComplexTail
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ᵐ a ∂law D,
      G.toFun a x - G.toFun a 0 = cumulativePhasePathSum D N a.2 a.1 p) :
    augmentedOmittedIncrementLp D E hradius hβ N G p hgradient =
      nativePhaseComplexTail D E hradius N x := by
  apply Lp.ext
  filter_upwards [coeFn_augmentedOmittedIncrementLp D E hradius hβ N G p hgradient,
    coeFn_nativePhaseComplexTail D E hradius hβ N p,
    nativePhaseResidual_eq_augmentedOmittedIncrement D N G p hgradient]
    with a hlit htail homitted
  rw [hlit, htail, homitted]

/-- Negative-`y` response element consumed by the joint dictionary. -/
noncomputable def augmentedOmittedNegYLp
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) : phaseH D :=
  augmentedOmittedIncrementLp D E hradius hβ N G C.negYPath C.negY_gradient

/-- Negative-`x` response element consumed by the joint dictionary. -/
noncomputable def augmentedOmittedNegXLp
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) : phaseH D :=
  augmentedOmittedIncrementLp D E hradius hβ N G C.negXPath C.negX_gradient

/-- Negative-diagonal response element; the native two-edge path is retained. -/
noncomputable def augmentedOmittedNegDiagonalLp
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) : phaseH D :=
  augmentedOmittedIncrementLp D E hradius hβ N G C.negDiagonalPath C.negDiagonal_gradient

theorem augmentedOmittedNegYLp_eq_native
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) :
    augmentedOmittedNegYLp D E hradius hβ N G C =
      nativePhaseComplexTail D E hradius N (-step 1) :=
  augmentedOmittedIncrementLp_eq_nativePhaseComplexTail
    D E hradius hβ N G C.negYPath C.negY_gradient

theorem augmentedOmittedNegXLp_eq_native
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) :
    augmentedOmittedNegXLp D E hradius hβ N G C =
      nativePhaseComplexTail D E hradius N (-step 0) :=
  augmentedOmittedIncrementLp_eq_nativePhaseComplexTail
    D E hradius hβ N G C.negXPath C.negX_gradient

theorem augmentedOmittedNegDiagonalLp_eq_native
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) :
    augmentedOmittedNegDiagonalLp D E hradius hβ N G C =
      nativePhaseComplexTail D E hradius N (-(step 0 + step 1)) :=
  augmentedOmittedIncrementLp_eq_nativePhaseComplexTail
    D E hradius hβ N G C.negDiagonalPath C.negDiagonal_gradient

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier

#check @ae_prod_of_forall_right
#check @AugmentedBoundedCovariantFaceField
#check @toAugmentedBoundedCovariantFaceField
#check @toAugmentedBoundedCovariantFaceField_apply
#check @AugmentedCumulativeCutoffDictionary
#check @PhaseCumulativeCutoffDictionary.toAugmented
#check @cumulativeAugmentedFaceField
#check @cumulativeAugmentedFaceField_apply
#check @cumulativeAugmentedFaceField_covariant
#check @nativeAugmentedCumulativeCutoffDictionary
#check @nativeAugmentedCumulativeCutoffDictionary_all_three
#check @augmentedOmittedIncrement
#check @augmentedOmittedIncrement_toAugmented
#check @nativePhaseResidual_eq_augmentedOmittedIncrement
#check @augmentedOmittedIncrementLp
#check @coeFn_augmentedOmittedIncrementLp
#check @augmentedOmittedIncrementLp_eq_nativePhaseComplexTail
#check @augmentedOmittedNegYLp
#check @augmentedOmittedNegXLp
#check @augmentedOmittedNegDiagonalLp
#check @augmentedOmittedNegYLp_eq_native
#check @augmentedOmittedNegXLp_eq_native
#check @augmentedOmittedNegDiagonalLp_eq_native

#print axioms ae_prod_of_forall_right
#print axioms AugmentedBoundedCovariantFaceField
#print axioms toAugmentedBoundedCovariantFaceField
#print axioms toAugmentedBoundedCovariantFaceField_apply
#print axioms AugmentedCumulativeCutoffDictionary
#print axioms PhaseCumulativeCutoffDictionary.toAugmented
#print axioms cumulativeAugmentedFaceField
#print axioms cumulativeAugmentedFaceField_apply
#print axioms cumulativeAugmentedFaceField_covariant
#print axioms nativeAugmentedCumulativeCutoffDictionary
#print axioms nativeAugmentedCumulativeCutoffDictionary_all_three
#print axioms augmentedOmittedIncrement
#print axioms augmentedOmittedIncrement_toAugmented
#print axioms nativePhaseResidual_eq_augmentedOmittedIncrement
#print axioms augmentedOmittedIncrementLp
#print axioms coeFn_augmentedOmittedIncrementLp
#print axioms augmentedOmittedIncrementLp_eq_nativePhaseComplexTail
#print axioms augmentedOmittedNegYLp
#print axioms augmentedOmittedNegXLp
#print axioms augmentedOmittedNegDiagonalLp
#print axioms augmentedOmittedNegYLp_eq_native
#print axioms augmentedOmittedNegXLp_eq_native
#print axioms augmentedOmittedNegDiagonalLp_eq_native
