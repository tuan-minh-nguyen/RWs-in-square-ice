import SquareIce.TorusLimit.BalancedArrowOrientationLaw
import SquareIce.Components.Bands.ActualBandReflection

/-!
# One full-plane balanced square-ice law from the diagonal E1 input

This module separates the cited statistical input from its native transports.
`BalancedPlaneLimit` asks for full convergence of the existing positive-even
square balanced-torus sequence (not merely a weak cluster subsequence), and
for the transposition and reflection symmetries of its limit. These are the
square-diagonal specialization of DKKLM Theorem 2.2 and its lattice-isometry
statement, specialized further to square ice (`a = b = 1`, `c = 1`).

From one such input we form one `StationaryModel`. Reversal, the fair arrow
marginal, arbitrary generated lattice-isometry invariance, normalized-height
reconstruction and the checkerboard-phase transports are proved below. The
rectangular iterated limit, its diagonal reduction, ergodicity, DLR uniqueness
and all component/sign/radius inputs remain outside this module.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.E1

open InfiniteVolume EnvironmentCompact
open SquareIce.CelisoReflection

noncomputable section

/-- The diagonal square-ice specialization of DKKLM E1.

`limit` is full sequence convergence, unlike `exists_balanced_cluster`.
The two symmetry fields are inputs from invariance under the automorphism group
of `Z²`; they are not asserted for the finite balanced measures. -/
structure BalancedPlaneLimit where
  law : ProbabilityMeasure Environment
  limit : Tendsto balancedProbability atTop (𝓝 law)
  transpose_invariant : MeasurePreserving transposeEnvironment
    (law : Measure Environment) (law : Measure Environment)
  reflect_invariant : MeasurePreserving reflectEnvironment
    (law : Measure Environment) (law : Measure Environment)

namespace BalancedPlaneLimit

variable (E : BalancedPlaneLimit)

/-- The single stationary model used by every conclusion in this module. -/
noncomputable def model : StationaryModel where
  π := (E.law : Measure Environment)
  probability := inferInstance
  stationary z := measurePreserving_translate_of_balanced_cluster E.limit z

@[simp] theorem model_pi : E.model.π = (E.law : Measure Environment) := rfl

/-- The full diagonal limit determines its probability law uniquely. -/
theorem law_unique {ν : ProbabilityMeasure Environment}
    (hν : Tendsto balancedProbability atTop (𝓝 ν)) : E.law = ν :=
  tendsto_nhds_unique E.limit hν

/-- The defining full-sequence limit is retained by the actual model. -/
theorem balanced_tendsto : Tendsto balancedProbability atTop (𝓝 E.law) := E.limit

/-- Every bounded continuous cylinder observable converges along the complete
balanced sequence, with its limit taken under the one model used below. -/
theorem tendsto_integral_boundedContinuous
    (F : BoundedContinuousFunction Environment ℝ) :
    Tendsto (fun k => ∫ ω, F ω ∂(balancedProbability k : Measure Environment))
      atTop (𝓝 (∫ ω, F ω ∂E.model.π)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp E.limit) F

/-- Exact normalized-height second moments converge on the full diagonal
sequence. This is a transfer identity, not a logarithmic bound. -/
theorem tendsto_balancedHeightSecondMoment (x y : Lattice) :
    Tendsto (fun k => balancedHeightSecondMoment k x y) atTop
      (𝓝 (heightSecondMoment E.model.π x y)) := by
  have h := TorusLimit.tendsto_balancedHeightSecondMoment
    (π := E.law) (φ := id) (by simpa using E.limit) x y
  simpa only [Function.id_def, model_pi] using h

/-- Reversal symmetry is transported natively through the balanced limit. -/
theorem measurePreserving_reverse : MeasurePreserving SquareIce.reverse
    E.model.π E.model.π :=
  measurePreserving_reverse_of_balanced_cluster E.limit

/-- Every one-arrow law is the fair law on `{-1,1}`. Quantifying over all
real test functions states the complete marginal, not merely centering. -/
theorem integral_arrow_test (i : Axis) (x : Lattice) (F : ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) ∂E.model.π) = (F 1 + F (-1)) / 2 :=
  integral_arrow_test_of_reversal E.measurePreserving_reverse i x F

/-- In particular, the literal oriented arrow is centered. -/
theorem integral_arrow_eq_zero (i : Axis) (x : Lattice) :
    (∫ ω, (arrow i ω x : ℝ) ∂E.model.π) = 0 :=
  integral_arrow_eq_zero_of_reversal E.measurePreserving_reverse i x

/-- The complete two-arrow marginal is parameterized by the literal native
covariance. This formula does not assert independence of distinct arrows. -/
theorem integral_arrow_test₂ (i j : Axis) (x y : Lattice) (F : ℤ → ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) (arrow j ω y) ∂E.model.π) =
      (F 1 1 + F 1 (-1) + F (-1) 1 + F (-1) (-1)) / 4 +
      ((F 1 1 - F 1 (-1) - F (-1) 1 + F (-1) (-1)) / 4) *
        arrowCovariance E.model.π i j x y :=
  integral_arrow_test₂_of_reversal E.measurePreserving_reverse i j x y F

/-- Transposition symmetry in the one fixed model, with no torus substitution. -/
theorem measurePreserving_transpose : MeasurePreserving transposeEnvironment
    E.model.π E.model.π := E.transpose_invariant

/-- Reflection symmetry in the same fixed model. -/
theorem measurePreserving_reflect : MeasurePreserving reflectEnvironment
    E.model.π E.model.π := E.reflect_invariant

/-- Literal arrow covariance under the transposed lattice isometry. -/
theorem arrowCovariance_transpose (i j : Axis) (x y : Lattice) :
    arrowCovariance E.model.π i j x y =
      arrowCovariance E.model.π (axisSwap i) (axisSwap j)
        (swapPoint x) (swapPoint y) :=
  TorusLimit.arrowCovariance_transpose E.measurePreserving_transpose i j x y

/-- The two generators of the lattice isometry group used here. -/
inductive IsometryGenerator where
  | reflect
  | transpose
  deriving DecidableEq

/-- The native oriented action of one generator on arrow environments. -/
def generatorMap : IsometryGenerator → Environment → Environment
  | .reflect => reflectEnvironment
  | .transpose => transposeEnvironment

/-- Any finite word in the lattice-isometry generators. -/
def generatedIsometry (w : List IsometryGenerator) : Environment → Environment :=
  w.foldr (fun g f => generatorMap g ∘ f) id

@[simp] theorem generatedIsometry_nil : generatedIsometry [] = id := rfl

@[simp] theorem generatedIsometry_cons (g : IsometryGenerator)
    (w : List IsometryGenerator) :
    generatedIsometry (g :: w) = generatorMap g ∘ generatedIsometry w := rfl

/-- Each generator preserves the one limiting law. -/
theorem measurePreserving_generator (g : IsometryGenerator) :
    MeasurePreserving (generatorMap g) E.model.π E.model.π := by
  cases g
  · exact E.measurePreserving_reflect
  · exact E.measurePreserving_transpose

/-- Every generated lattice isometry preserves the same limiting law. -/
theorem measurePreserving_generatedIsometry (w : List IsometryGenerator) :
    MeasurePreserving (generatedIsometry w) E.model.π E.model.π := by
  induction w with
  | nil => exact MeasurePreserving.id E.model.π
  | cons g w ih => exact (E.measurePreserving_generator g).comp ih

/-- Translation and generated isometries are kept in one common invariance
statement. This covers the translation/dihedral form of every lattice
automorphism without replacing the supplied law by a dihedral average. -/
theorem measurePreserving_translate_generatedIsometry
    (z : Lattice) (w : List IsometryGenerator) :
    MeasurePreserving (generatedIsometry w ∘ translate z) E.model.π E.model.π :=
  (E.measurePreserving_generatedIsometry w).comp (E.model.stationary z)

/-- The canonical two-phase law attached to the same model. -/
noncomputable abbrev phaseLaw : Measure PhaseAugmented.Ω :=
  PhaseAugmented.law E.model

/-- The phase-augmented checkerboard translation is stationary. -/
theorem measurePreserving_phaseTranslate (z : Lattice) :
    MeasurePreserving (PhaseAugmented.augTranslate z) E.phaseLaw E.phaseLaw :=
  PhaseAugmented.measurePreserving_augTranslate E.model z

/-- Reversal extended to the independent checkerboard phase, which is unchanged. -/
def phaseReverse : PhaseAugmented.Ω → PhaseAugmented.Ω :=
  Prod.map SquareIce.reverse id

/-- Reversal also preserves the canonical phase product law. -/
theorem measurePreserving_phaseReverse :
    MeasurePreserving phaseReverse E.phaseLaw E.phaseLaw :=
  E.measurePreserving_reverse.prod (MeasurePreserving.id PhaseAugmented.phaseLaw)

/-- A generated isometry extended trivially to the independent phase fibre. -/
def phaseGeneratedIsometry (w : List IsometryGenerator) :
    PhaseAugmented.Ω → PhaseAugmented.Ω :=
  Prod.map (generatedIsometry w) id

/-- The full generated lattice symmetry also holds on the phase product law. -/
theorem measurePreserving_phaseGeneratedIsometry (w : List IsometryGenerator) :
    MeasurePreserving (phaseGeneratedIsometry w) E.phaseLaw E.phaseLaw :=
  (E.measurePreserving_generatedIsometry w).prod
    (MeasurePreserving.id PhaseAugmented.phaseLaw)

/-- Projection from the augmented space to the arrows has exactly the law of
`E.model`; this is the common bridge for later AE component packages. -/
theorem measurePreserving_phaseFst :
    MeasurePreserving Prod.fst E.phaseLaw E.model.π :=
  MeasureTheory.measurePreserving_fst

/-- Every base AE event lifts to one common event on all phase fibres. -/
theorem ae_phase_of_ae {P : Environment → Prop}
    (h : ∀ᵐ ω ∂E.model.π, P ω) : ∀ᵐ a ∂E.phaseLaw, P a.1 :=
  PhaseAugmented.ae_comp E.measurePreserving_phaseFst h

/-- The arrow-to-height map used downstream is the actual native equivalence,
not a Gaussian or independently signed replacement. -/
def normalizedHeightEquiv (_E : BalancedPlaneLimit) : Environment ≃ NormalizedHeight :=
  environmentHeightEquiv

/-- Reconstructing arrows from their normalized height is exact. -/
theorem normalizedHeight_reconstruction (ω : Environment) :
    (normalizedHeightEquiv E).symm (normalizedHeightEquiv E ω) = ω :=
  Equiv.symm_apply_apply (normalizedHeightEquiv E) ω

/-- Translation of the actual normalized height, retaining the anchoring term. -/
theorem normalizedHeight_translate (ω : Environment) (z : Lattice) :
    normalizedHeight (translate z ω) =
      fun x => normalizedHeight ω (x + z) - normalizedHeight ω z :=
  SquareIce.normalizedHeight_translate ω z

/-- Reversal of the actual normalized height is global negation. -/
theorem normalizedHeight_reverse (ω : Environment) :
    normalizedHeight (SquareIce.reverse ω) = fun x => -normalizedHeight ω x :=
  SquareIce.normalizedHeight_reverse ω

/-- Reflection fixes the normalized height at the reflected face. -/
theorem normalizedHeight_reflect (ω : Environment) (x : Lattice) :
    normalizedHeight (reflectEnvironment ω) x =
      normalizedHeight ω (reflectPoint x) :=
  CelisoReflection.normalizedHeight_reflectEnvironment ω x

/-- Transposition swaps the face and negates the oriented normalized height. -/
theorem normalizedHeight_transpose (ω : Environment) (x : Lattice) :
    normalizedHeight (transposeEnvironment ω) x =
      -normalizedHeight ω (swapPoint x) :=
  CelisoSymmetry.normalizedHeight_transpose ω x

/-- Exact height-gradient transposition covariance at the limiting law. -/
theorem heightGradientProductMoment_transpose (i j : Axis) (x y : Lattice) :
    CelisoSymmetry.heightGradientProductMoment E.model.π i j x y =
      CelisoSymmetry.heightGradientProductMoment E.model.π
        (axisSwap i) (axisSwap j) (swapPoint x) (swapPoint y) :=
  CelisoSymmetry.heightGradientProductMoment_transpose
    E.measurePreserving_transpose i j x y

end BalancedPlaneLimit

end

end SquareIce.TorusLimit.E1
