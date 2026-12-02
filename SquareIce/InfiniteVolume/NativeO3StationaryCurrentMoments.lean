import SquareIce.InfiniteVolume.NativeO3WeakQlocal

/-!
# Stationary moments of the native `qlocal` divergence currents

The weighted native edge extension is covariant under simultaneous translation
of the environment, checkerboard phase and grid offset. Consequently its
literal backward divergence has zero mean. We also prove the fixed-point
second-moment estimate with constant eight, retaining all four predecessor and
current terms and using no independence or mixed-moment hypothesis.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeO3StationaryCurrentMoments

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.StationaryCellTrial.MinimizerDivergence
open SquareIce.InfiniteVolume.NativeO3AdjointExtension
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance stationaryCurrentNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance stationaryCurrentNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance stationaryCurrentOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The physical weighted edge value is a finite-range observable of its two
incident cell configurations and the offset. No lattice-wide finite-range
claim is made. -/
noncomputable def augmentedLocalEdgeFiniteMapOfFiniteRange
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (i : Axis) (x : Lattice) :
    FiniteRangeMap (Ω × GridOffset U) ℝ :=
  (augmentedCellPairMapOfFiniteRange G hrange U (transversePredecessor i x) x).prodSnd.map
    (fun gθ => gluedCellData U
      (fun _ y => Φ (if y = x then gθ.1.1 else gθ.1.2)) i gθ.2 x)

@[simp] theorem augmentedLocalEdgeFiniteMapOfFiniteRange_apply
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (i : Axis) (x : Lattice)
    (a : Ω × GridOffset U) :
    (augmentedLocalEdgeFiniteMapOfFiniteRange G hrange U Φ i x).toFun a =
      augmentedLocalEdgeValue G U Φ i a x := by
  fin_cases i <;>
    simp [augmentedLocalEdgeFiniteMapOfFiniteRange, FiniteRangeMap.map,
      FiniteRangeMap.prodSnd, augmentedCellPairMapOfFiniteRange,
      transversePredecessor, augmentedLocalEdgeValue, gluedCellData,
      gluedCellHorizontalData, gluedCellVerticalData, step]

/-- Every real function of a fixed physical edge value is integrable under a
finite measure; measurability comes from the finite-range representative, not
from an unstated continuity assumption on the local observable. -/
theorem integrable_augmentedLocalEdgeValue_comp
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (i : Axis) (x : Lattice)
    {μ : Measure (Ω × GridOffset U)} [IsFiniteMeasure μ] (f : ℝ → ℝ) :
    Integrable (fun a => f (augmentedLocalEdgeValue G U Φ i a x)) μ := by
  have hi := (augmentedLocalEdgeFiniteMapOfFiniteRange G hrange U Φ i x).integrable_comp
    (μ := μ) f
  simpa only [augmentedLocalEdgeFiniteMapOfFiniteRange_apply] using hi

/-- Joint stationarity transports every fixed-point observable of the native
current from a predecessor edge to the current edge. -/
theorem integral_augmentedLocalEdgeValue_backward
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (i : Axis) (x : Lattice)
    (f : ℝ → ℝ) :
    (∫ a, f (augmentedLocalEdgeValue G U Φ i a (x - step i))
        ∂(law D).prod (offsetLaw U)) =
      ∫ a, f (augmentedLocalEdgeValue G U Φ i a x) ∂(law D).prod (offsetLaw U) := by
  let e : (Ω × GridOffset U) ≃ᵐ (Ω × GridOffset U) :=
    { toFun := augmentedJointTranslate U (-step i)
      invFun := augmentedJointTranslate U (step i)
      left_inv := fun a => by
        rcases a with ⟨a, θ⟩
        apply Prod.ext
        · change augTranslate (step i) (augTranslate (-step i) a) = a
          rw [← augTranslate_add]
          simp
        · change θ - offsetCast U (-step i) - offsetCast U (step i) = θ
          rw [show offsetCast U (-step i) = -offsetCast U (step i) by
            ext <;> simp [offsetCast]]
          abel
      right_inv := fun a => by
        rcases a with ⟨a, θ⟩
        apply Prod.ext
        · change augTranslate (-step i) (augTranslate (step i) a) = a
          rw [← augTranslate_add]
          simp
        · change θ - offsetCast U (step i) - offsetCast U (-step i) = θ
          rw [show offsetCast U (-step i) = -offsetCast U (step i) by
            ext <;> simp [offsetCast]]
          abel
      measurable_toFun :=
        (measurePreserving_augmentedCellJointTranslate D U (-step i)).measurable
      measurable_invFun :=
        (measurePreserving_augmentedCellJointTranslate D U (step i)).measurable }
  calc
    _ = ∫ a, f (augmentedLocalEdgeValue G U Φ i
        (augmentedJointTranslate U (-step i) a) x) ∂(law D).prod (offsetLaw U) := by
      apply integral_congr_ae
      filter_upwards with a
      congr 1
      have h := augmentedLocalEdgeValue_translate G U Φ i (-step i) (x - step i) a
      simpa only [sub_neg_eq_add, sub_add_cancel] using h.symm
    _ = _ := MeasurePreserving.integral_comp' (G := ℝ) (f := e)
      (measurePreserving_augmentedCellJointTranslate D U (-step i))
      (fun a => f (augmentedLocalEdgeValue G U Φ i a x))

/-- The literal full-lattice backward divergence of every finite-range native
weighted current has zero stationary mean. -/
theorem integral_augmentedLocalEdgeDivergence
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (x : Lattice) :
    (∫ a, MinimizerDivergence.currentDivergenceData
      (fun i y => augmentedLocalEdgeValue G U Φ i a y) x
      ∂(law D).prod (offsetLaw U)) = 0 := by
  let μ := (law D).prod (offsetLaw U)
  let V (i : Axis) (a : Ω × GridOffset U) (y : Lattice) :=
    augmentedLocalEdgeValue G U Φ i a y
  have hi (i : Axis) (y : Lattice) :
      Integrable (fun a => V i a y) μ := by
    dsimp only [V]
    exact integrable_augmentedLocalEdgeValue_comp G hrange U Φ i y (fun z => z)
  have hback (i : Axis) :
      (∫ a, V i a (x - step i) ∂μ) = ∫ a, V i a x ∂μ := by
    dsimp only [V, μ]
    exact integral_augmentedLocalEdgeValue_backward D G U Φ i x (fun z => z)
  have h0 : Integrable (fun a =>
      V 0 a (x - step 0) - V 0 a x) μ :=
    (hi 0 (x - step 0)).sub (hi 0 x)
  have h1 : Integrable (fun a =>
      V 1 a (x - step 1) - V 1 a x) μ :=
    (hi 1 (x - step 1)).sub (hi 1 x)
  change (∫ a, MinimizerDivergence.currentDivergenceData
    (fun i y => V i a y) x ∂μ) = 0
  simp only [MinimizerDivergence.currentDivergenceData]
  rw [integral_add h0 h1,
    integral_sub (hi 0 (x - step 0)) (hi 0 x),
    integral_sub (hi 1 (x - step 1)) (hi 1 x), hback 0, hback 1]
  ring

/-- The four edge evaluations occurring in the literal backward divergence,
packaged as one finite-range observable. -/
noncomputable def augmentedLocalEdgeDivergenceFiniteMapOfFiniteRange
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (x : Lattice) :
    FiniteRangeMap (Ω × GridOffset U) ℝ :=
  (((augmentedLocalEdgeFiniteMapOfFiniteRange G hrange U Φ 0 (x - step 0)).pair
      (augmentedLocalEdgeFiniteMapOfFiniteRange G hrange U Φ 0 x)).pair
    ((augmentedLocalEdgeFiniteMapOfFiniteRange G hrange U Φ 1 (x - step 1)).pair
      (augmentedLocalEdgeFiniteMapOfFiniteRange G hrange U Φ 1 x))).map
    (fun z => (z.1.1 - z.1.2) + (z.2.1 - z.2.2))

@[simp] theorem augmentedLocalEdgeDivergenceFiniteMapOfFiniteRange_apply
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (x : Lattice)
    (a : Ω × GridOffset U) :
    (augmentedLocalEdgeDivergenceFiniteMapOfFiniteRange G hrange U Φ x).toFun a =
      MinimizerDivergence.currentDivergenceData (fun i y => augmentedLocalEdgeValue G U Φ i a y) x := by
  simp [augmentedLocalEdgeDivergenceFiniteMapOfFiniteRange, FiniteRangeMap.map,
    MinimizerDivergence.currentDivergenceData]

/-- Fixed-point second-moment control of the actual native divergence. The
constant is eight after stationarity; before using stationarity the exact
Cauchy majorant is four times the sum of all four squared edge values. -/
theorem integral_augmentedLocalEdgeDivergence_sq_le
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (x : Lattice) :
    (∫ a, (MinimizerDivergence.currentDivergenceData
        (fun i y => augmentedLocalEdgeValue G U Φ i a y) x) ^ 2
        ∂(law D).prod (offsetLaw U)) ≤
      8 * ((∫ a, augmentedLocalEdgeValue G U Φ 0 a x ^ 2
          ∂(law D).prod (offsetLaw U)) +
        ∫ a, augmentedLocalEdgeValue G U Φ 1 a x ^ 2
          ∂(law D).prod (offsetLaw U)) := by
  let μ := (law D).prod (offsetLaw U)
  let V (i : Axis) (a : Ω × GridOffset U) (y : Lattice) :=
    augmentedLocalEdgeValue G U Φ i a y
  have hi (i : Axis) (y : Lattice) : Integrable (fun a => V i a y ^ 2) μ :=
    integrable_augmentedLocalEdgeValue_comp G hrange U Φ i y (fun z => z ^ 2)
  have hiDiv : Integrable (fun a => (MinimizerDivergence.currentDivergenceData
      (fun i y => V i a y) x) ^ 2) μ := by
    have h := (augmentedLocalEdgeDivergenceFiniteMapOfFiniteRange
      G hrange U Φ x).integrable_comp (μ := μ) (fun z : ℝ => z ^ 2)
    simpa only [augmentedLocalEdgeDivergenceFiniteMapOfFiniteRange_apply] using h
  have hiMajor : Integrable (fun a => 4 *
      (V 0 a (x - step 0) ^ 2 + V 0 a x ^ 2 +
        V 1 a (x - step 1) ^ 2 + V 1 a x ^ 2)) μ :=
    ((((hi 0 (x - step 0)).add (hi 0 x)).add (hi 1 (x - step 1))).add
      (hi 1 x)).const_mul 4
  have hpoint (a : Ω × GridOffset U) :
      (MinimizerDivergence.currentDivergenceData (fun i y => V i a y) x) ^ 2 ≤
        4 * (V 0 a (x - step 0) ^ 2 + V 0 a x ^ 2 +
          V 1 a (x - step 1) ^ 2 + V 1 a x ^ 2) := by
    simp only [MinimizerDivergence.currentDivergenceData]
    nlinarith [sq_nonneg
      ((V 0 a (x - step 0) - V 0 a x) - (V 1 a (x - step 1) - V 1 a x)),
      sq_nonneg (V 0 a (x - step 0) + V 0 a x),
      sq_nonneg (V 1 a (x - step 1) + V 1 a x)]
  have hback (i : Axis) := integral_augmentedLocalEdgeValue_backward
    D G U Φ i x (fun z => z ^ 2)
  calc
    _ ≤ ∫ a, 4 * (V 0 a (x - step 0) ^ 2 + V 0 a x ^ 2 +
        V 1 a (x - step 1) ^ 2 + V 1 a x ^ 2) ∂μ :=
      integral_mono hiDiv hiMajor hpoint
    _ = 4 * ((∫ a, V 0 a (x - step 0) ^ 2 ∂μ) + (∫ a, V 0 a x ^ 2 ∂μ) +
        (∫ a, V 1 a (x - step 1) ^ 2 ∂μ) + ∫ a, V 1 a x ^ 2 ∂μ) := by
      rw [integral_const_mul]
      have h3 :
          (∫ a, V 0 a (x - step 0) ^ 2 + V 0 a x ^ 2 +
              V 1 a (x - step 1) ^ 2 + V 1 a x ^ 2 ∂μ) =
            (∫ a, V 0 a (x - step 0) ^ 2 + V 0 a x ^ 2 +
              V 1 a (x - step 1) ^ 2 ∂μ) + ∫ a, V 1 a x ^ 2 ∂μ :=
        integral_add (((hi 0 (x - step 0)).add (hi 0 x)).add (hi 1 (x - step 1)))
          (hi 1 x)
      have h2 :
          (∫ a, V 0 a (x - step 0) ^ 2 + V 0 a x ^ 2 +
              V 1 a (x - step 1) ^ 2 ∂μ) =
            (∫ a, V 0 a (x - step 0) ^ 2 + V 0 a x ^ 2 ∂μ) +
              ∫ a, V 1 a (x - step 1) ^ 2 ∂μ :=
        integral_add ((hi 0 (x - step 0)).add (hi 0 x)) (hi 1 (x - step 1))
      have h1 :
          (∫ a, V 0 a (x - step 0) ^ 2 + V 0 a x ^ 2 ∂μ) =
            (∫ a, V 0 a (x - step 0) ^ 2 ∂μ) + ∫ a, V 0 a x ^ 2 ∂μ :=
        integral_add (hi 0 (x - step 0)) (hi 0 x)
      rw [h3, h2, h1]
    _ = _ := by
      dsimp only [V, μ]
      rw [hback 0, hback 1]
      ring

/-- Both actual `qdens` currents have zero-mean full-lattice divergence. In
particular the second statement uses `canonicalResidualCurrent U g P s`, whose
literal `s⁻¹` normalization is unchanged. -/
theorem integral_canonicalExtendedCurrentDivergence
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (P : Datum2) (s : ℝ) (x : Lattice) :
    ((∫ a, MinimizerDivergence.currentDivergenceData (fun i y => augmentedLocalEdgeValue G U
        (fun g => canonicalEnergyCurrent U g P) i a y) x
        ∂(law D).prod (offsetLaw U)) = 0) ∧
    ((∫ a, MinimizerDivergence.currentDivergenceData (fun i y => augmentedLocalEdgeValue G U
        (fun g => canonicalResidualCurrent U g P s) i a y) x
        ∂(law D).prod (offsetLaw U)) = 0) := by
  exact ⟨integral_augmentedLocalEdgeDivergence D G hrange U _ x,
    integral_augmentedLocalEdgeDivergence D G hrange U _ x⟩

/-- Fixed-point integrability of the weighted vertex extension.  Every
incident-cell term, including every corner weight, is retained. -/
theorem integrable_augmentedLocalVertexValue
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → Vertex U → ℝ) (x : Lattice)
    {μ : Measure (Ω × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => augmentedLocalVertexValue G U Φ a x) μ := by
  unfold augmentedLocalVertexValue
  apply integrable_finsetSum
  intro v _
  exact ((augmentedJointCellDataMapOfFiniteRange G hrange U
    (x - localVertexDisplacement U v)).prodSnd).integrable_comp
      (fun gθ => vertexIncidenceWeight U gθ.2 x v * Φ gθ.1 v)

/-- Taking stationary means in any pointwise native density/base/divergence
identity kills exactly the divergence term.  No independence or current decay
assumption is used; integrability comes from finite range. -/
theorem integral_augmentedLocalDensity_eq_base
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect)
    (d b : (Face U → ℝ) → Vertex U → ℝ) (V : (Face U → ℝ) → EdgeField U)
    (h : ∀ (a : Ω × GridOffset U) (x : Lattice),
      augmentedLocalVertexValue G U d a x = augmentedLocalVertexValue G U b a x +
        MinimizerDivergence.currentDivergenceData
          (fun i y => augmentedLocalEdgeValue G U V i a y) x)
    (x : Lattice) :
    (∫ a, augmentedLocalVertexValue G U d a x ∂(law D).prod (offsetLaw U)) =
      ∫ a, augmentedLocalVertexValue G U b a x ∂(law D).prod (offsetLaw U) := by
  let μ := (law D).prod (offsetLaw U)
  have hd : Integrable (fun a => augmentedLocalVertexValue G U d a x) μ :=
    integrable_augmentedLocalVertexValue G hrange U d x
  have hb : Integrable (fun a => augmentedLocalVertexValue G U b a x) μ :=
    integrable_augmentedLocalVertexValue G hrange U b x
  have hdiv : Integrable (fun a => MinimizerDivergence.currentDivergenceData
      (fun i y => augmentedLocalEdgeValue G U V i a y) x) μ := by
    have hi := (augmentedLocalEdgeDivergenceFiniteMapOfFiniteRange
      G hrange U V x).integrable_comp (μ := μ) (fun z : ℝ => z)
    simpa only [augmentedLocalEdgeDivergenceFiniteMapOfFiniteRange_apply] using hi
  calc
    _ = ∫ a, (augmentedLocalVertexValue G U b a x +
        MinimizerDivergence.currentDivergenceData
          (fun i y => augmentedLocalEdgeValue G U V i a y) x) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => h a x)
    _ = (∫ a, augmentedLocalVertexValue G U b a x ∂μ) +
        ∫ a, MinimizerDivergence.currentDivergenceData
          (fun i y => augmentedLocalEdgeValue G U V i a y) x ∂μ :=
      integral_add hb hdiv
    _ = _ := by rw [integral_augmentedLocalEdgeDivergence D G hrange U V x, add_zero]

/-- The stationary means of the two actual extended `qdens` densities equal
those of their respective base densities at every lattice point. -/
theorem integral_canonicalExtendedDensity_eq_base
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (hU : U.m = U.n) (P : Datum2) (s : ℝ) (x : Lattice) :
    ((∫ a, augmentedLocalVertexValue G U
        (fun g => canonicalEnergyDensity U g P) a x ∂(law D).prod (offsetLaw U)) =
      ∫ a, augmentedLocalVertexValue G U
        (fun g => cellBaseEnergyDensity U g P) a x ∂(law D).prod (offsetLaw U)) ∧
    ((∫ a, augmentedLocalVertexValue G U
        (fun g => canonicalDifferenceDensity U g P s) a x ∂(law D).prod (offsetLaw U)) =
      ∫ a, augmentedLocalVertexValue G U
        (fun g => cellBaseResidualDensity U g P s) a x ∂(law D).prod (offsetLaw U)) := by
  constructor
  · exact integral_augmentedLocalDensity_eq_base D G hrange U
      (fun g => canonicalEnergyDensity U g P) (fun g => cellBaseEnergyDensity U g P)
      (fun g => canonicalEnergyCurrent U g P)
      (fun a y => (canonicalExtendedDensity_eq_base_add_divergence G U hU P s a y).1) x
  · exact integral_augmentedLocalDensity_eq_base D G hrange U
      (fun g => canonicalDifferenceDensity U g P s)
      (fun g => cellBaseResidualDensity U g P s)
      (fun g => canonicalResidualCurrent U g P s)
      (fun a y => (canonicalExtendedDensity_eq_base_add_divergence G U hU P s a y).2) x

end

end SquareIce.InfiniteVolume.NativeO3StationaryCurrentMoments
