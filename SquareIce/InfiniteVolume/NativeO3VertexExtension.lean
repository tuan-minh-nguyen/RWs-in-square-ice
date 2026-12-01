import SquareIce.InfiniteVolume.NativeO3EdgeExtension

/-!
# Weighted vertex extension on the actual offset grid

At a fixed vertex every local vertex copy selects exactly one possible
offset. Summing over local copies retains the quarter weights at corners.
The exact residue identity is reused rather than assuming stationarity of
a separately constructed field.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeO3VertexExtension

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

open SquareIce.InfiniteVolume.NativeO3MaximumMoments

open SquareIce.InfiniteVolume.NativeO3PotentialMoments

noncomputable section

local instance o3NeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance o3NeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance o3OffsetProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

open SquareIce.InfiniteVolume.NativeO3EdgeExtension

/-- Displacement of a local vertex from the southwest anchor. -/
def localVertexDisplacement (U : Rect) (v : Vertex U) : Lattice :=
  ((v.1.val : ℤ),(v.2.val : ℤ))

/-- Weight of the cell incident at the given local vertex. -/
def vertexIncidenceWeight (U : Rect) (θ : GridOffset U) (x : Lattice)
    (v : Vertex U) : ℝ :=
  if θ = offsetCast U x + FiniteRangeJointField.vertexResidue U v
  then vertexWeight U v else 0

theorem vertexIncidenceWeight_nonneg (U : Rect) (θ : GridOffset U)
    (x : Lattice) (v : Vertex U) :
    0 ≤ vertexIncidenceWeight U θ x v := by
  unfold vertexIncidenceWeight
  split
  · exact (vertexWeight_pos U v).le
  · exact le_rfl

/-- The vertex weights sum to one at every lattice point, including
intersections of grid lines. -/
theorem sum_vertexIncidenceWeight (U : Rect) (θ : GridOffset U) (x : Lattice) :
    (∑ v : Vertex U, vertexIncidenceWeight U θ x v) = 1 := by
  classical
  let Φ : GridOffset U → ℝ := fun z => if θ = offsetCast U x+z then 1 else 0
  have h := FiniteRangeJointField.sum_vertexWeight_vertexResidue U Φ
  have hleft : (∑ v : Vertex U, vertexWeight U v *
      Φ (FiniteRangeJointField.vertexResidue U v)) =
      ∑ v : Vertex U, vertexIncidenceWeight U θ x v := by
    apply Finset.sum_congr rfl
    intro v _
    simp only [Φ,vertexIncidenceWeight]
    split <;> ring
  rw [hleft] at h
  calc
    _ = ∑ i : ZMod U.m, ∑ j : ZMod U.n, Φ (-i,-j) := h
    _ = ∑ z : GridOffset U, Φ (-z) :=
      (Fintype.sum_prod_type (fun z : GridOffset U => Φ (-z))).symm
    _ = ∑ z : GridOffset U, Φ z := Equiv.sum_comp (Equiv.neg (GridOffset U)) Φ
    _ = 1 := by
      have he (z : GridOffset U) : θ = offsetCast U x+z ↔
          z = θ-offsetCast U x := by
        constructor <;> intro hz
        · rw [hz]; abel
        · rw [hz]; abel
      simp [Φ,he]

/-- The selected anchor is exactly x minus the local vertex displacement. -/
theorem cellAnchor_at_incidentVertex (U : Rect) (θ : GridOffset U)
    (x : Lattice) (v : Vertex U)
    (h : θ = offsetCast U x+FiniteRangeJointField.vertexResidue U v) :
    cellAnchor U θ (x-localVertexDisplacement U v) =
      x-localVertexDisplacement U v := by
  have he : offsetCast U (x-localVertexDisplacement U v) = θ := by
    rw [h]
    apply Prod.ext <;>
      simp [offsetCast,localVertexDisplacement,FiniteRangeJointField.vertexResidue,
        sub_eq_add_neg]
  have h0 : localCoordinate θ.1 (x-localVertexDisplacement U v).1 = 0 := by
    change (((x-localVertexDisplacement U v).1 : ZMod U.m)-θ.1).val = 0
    rw [show ((x-localVertexDisplacement U v).1 : ZMod U.m) = θ.1 from congrArg Prod.fst he,
      sub_self,ZMod.val_zero]
  have h1 : localCoordinate θ.2 (x-localVertexDisplacement U v).2 = 0 := by
    change (((x-localVertexDisplacement U v).2 : ZMod U.n)-θ.2).val = 0
    rw [show ((x-localVertexDisplacement U v).2 : ZMod U.n) = θ.2 from congrArg Prod.snd he,
      sub_self,ZMod.val_zero]
  apply Prod.ext
  · change (x-localVertexDisplacement U v).1 -
      (localCoordinate θ.1 (x-localVertexDisplacement U v).1 : ℤ) =
        (x-localVertexDisplacement U v).1
    rw [h0,Nat.cast_zero,sub_zero]
  · change (x-localVertexDisplacement U v).2 -
      (localCoordinate θ.2 (x-localVertexDisplacement U v).2 : ℤ) =
        (x-localVertexDisplacement U v).2
    rw [h1,Nat.cast_zero,sub_zero]

/-- Every term selects the original local data at the incident cell.
This is the weighted extension, not the evaluation in the single
southwest cell containing x. -/
def augmentedLocalVertexValue (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → Vertex U → ℝ) (a : Ω × GridOffset U)
    (x : Lattice) : ℝ :=
  ∑ v : Vertex U, vertexIncidenceWeight U a.2 x v *
    Φ (augmentedCellFaceData G U a (x-localVertexDisplacement U v)) v

/-- Exact finite weighted Jensen inequality. -/
theorem augmentedLocalVertexValue_sq_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → Vertex U → ℝ) (a : Ω × GridOffset U)
    (x : Lattice) :
    augmentedLocalVertexValue G U Φ a x ^ 2 ≤
      augmentedLocalVertexValue G U (fun g v => (Φ g v)^2) a x := by
  let w := vertexIncidenceWeight U a.2 x
  let f : Vertex U → ℝ := fun v =>
    Φ (augmentedCellFaceData G U a (x-localVertexDisplacement U v)) v
  let m := ∑ v : Vertex U, w v*f v
  have hw : (∑ v : Vertex U, w v) = 1 := sum_vertexIncidenceWeight U a.2 x
  have hnon : 0 ≤ ∑ v : Vertex U, w v*(f v-m)^2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (vertexIncidenceWeight_nonneg U a.2 x v) (sq_nonneg _)
  have he : (∑ v : Vertex U, w v*(f v-m)^2) =
      (∑ v : Vertex U, w v*(f v)^2)-m^2 := by
    calc
      _ = ∑ v : Vertex U, (w v*(f v)^2-2*m*(w v*f v)+m^2*w v) := by
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
        change (∑ v : Vertex U, w v*(f v)^2)-2*m*m+m^2*(∑ v : Vertex U,w v) = _
        rw [hw]
        ring
  rw [he] at hnon
  change m^2 ≤ ∑ v : Vertex U, w v*(f v)^2
  linarith only [hnon]

/-- Exact mean of the physical vertex extension, for an arbitrary observable
of the local face data. The proof averages the uniform offset after
stationarity in the environment and phase, retaining all boundary copies. -/
theorem integral_augmentedLocalVertexValue
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → Vertex U → ℝ) (x : Lattice) :
    (∫ a, augmentedLocalVertexValue G U Φ a x ∂(law D).prod (offsetLaw U)) =
      ∫ a, (area U)⁻¹*∑ v : Vertex U,
        vertexWeight U v*Φ (augmentedCellFaceData G U a 0) v
          ∂(law D).prod (offsetLaw U) := by
  classical
  let μ := (law D).prod (offsetLaw U)
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  let T := augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0
  let f (v : Vertex U) (a : Ω × GridOffset U) :=
    vertexIncidenceWeight U a.2 x v *
      Φ (augmentedCellFaceData G U a (x-localVertexDisplacement U v)) v
  let I (v : Vertex U) := ∫ a, Φ (T.toFun a) v ∂law D
  have hf (v : Vertex U) : Integrable (f v) μ :=
    ((augmentedJointCellDataMapOfFiniteRange G hrange U
      (x-localVertexDisplacement U v)).prodSnd).integrable_comp
        (fun gθ => vertexIncidenceWeight U gθ.2 x v*Φ gθ.1 v)
  have hterm (v : Vertex U) :
      (∫ a, f v a ∂μ) = (area U)⁻¹*(vertexWeight U v*I v) := by
    rw [integral_prod_symm _ (hf v)]
    have hθ (θ : GridOffset U) :
        (∫ a, f v (a,θ) ∂law D) = vertexIncidenceWeight U θ x v*I v := by
      change (∫ a, vertexIncidenceWeight U θ x v*
        Φ (augmentedCellFaceData G U (a,θ) (x-localVertexDisplacement U v)) v ∂law D) = _
      rw [integral_const_mul,integral_augmentedCellObservable_fixedOffset D G U
        (fun g => Φ g v)]
      rfl
    simp_rw [hθ]
    rw [integral_offset_eq_area_inv_sum,← Fintype.sum_prod_type
      (fun θ : GridOffset U => vertexIncidenceWeight U θ x v*I v)]
    congr 1
    have he (θ : GridOffset U) : vertexIncidenceWeight U θ x v*I v =
        if θ = offsetCast U x+FiniteRangeJointField.vertexResidue U v then
          vertexWeight U v*I v else 0 := by
      unfold vertexIncidenceWeight
      split
      · simp_all
      · simp_all
    simp_rw [he]
    simp
  change (∫ a, ∑ v : Vertex U, f v a ∂μ) = _
  calc
    _ = ∑ v : Vertex U, ∫ a, f v a ∂μ := by
      rw [integral_finsetSum]
      intro v _
      exact hf v
    _ = (area U)⁻¹*∑ v : Vertex U, vertexWeight U v*I v := by
      simp_rw [hterm,Finset.mul_sum]
    _ = ∫ a, (area U)⁻¹*∑ v : Vertex U, vertexWeight U v*Φ (T.toFun a) v ∂law D := by
      rw [integral_const_mul,integral_finsetSum]
      · simp_rw [integral_const_mul]
        rfl
      · intro v _
        exact (T.integrable_comp (fun g => Φ g v)).const_mul _
    _ = _ := (integral_augmentedCellObservable_atZero_eq_fixedOffset D G hrange U
      (fun g => (area U)⁻¹*∑ v : Vertex U, vertexWeight U v*Φ g v)).symm

/-- Transport the finite-cell vertex norm estimate to the actual extension. -/
theorem integral_augmentedLocalVertexValue_sq_le
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → Vertex U → ℝ) (x : Lattice) :
    (∫ a, augmentedLocalVertexValue G U Φ a x ^ 2 ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, vertexInner U (Φ (augmentedCellFaceData G U a 0))
        (Φ (augmentedCellFaceData G U a 0)) ∂(law D).prod (offsetLaw U) := by
  let μ := (law D).prod (offsetLaw U)
  have hi : Integrable (fun a => augmentedLocalVertexValue G U
      (fun g v => (Φ g v)^2) a x) μ := by
    unfold augmentedLocalVertexValue
    apply integrable_finsetSum
    intro v _
    exact ((augmentedJointCellDataMapOfFiniteRange G hrange U
      (x-localVertexDisplacement U v)).prodSnd).integrable_comp
        (fun gθ => vertexIncidenceWeight U gθ.2 x v*(Φ gθ.1 v)^2)
  calc
    _ ≤ ∫ a, augmentedLocalVertexValue G U (fun g v => (Φ g v)^2) a x ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ (fun a => sq_nonneg _)) hi
        (ae_of_all _ (fun a => augmentedLocalVertexValue_sq_le G U Φ a x))
    _ = _ := by
      rw [integral_augmentedLocalVertexValue D G hrange U]
      apply integral_congr_ae
      exact ae_of_all _ (fun a => by
        dsimp only
        unfold vertexInner
        congr 1
        apply Finset.sum_congr rfl
        intro v _
        ring)


/-- Translation covariance of the same weighted vertex extension. -/
theorem augmentedLocalVertexValue_translate
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → Vertex U → ℝ) (z x : Lattice)
    (a : Ω × GridOffset U) :
    augmentedLocalVertexValue G U Φ (augmentedJointTranslate U z a) (x-z) =
      augmentedLocalVertexValue G U Φ a x := by
  classical
  unfold augmentedLocalVertexValue
  apply Finset.sum_congr rfl
  intro v _
  have hw : vertexIncidenceWeight U (a.2-offsetCast U z) (x-z) v =
      vertexIncidenceWeight U a.2 x v := by
    unfold vertexIncidenceWeight
    have he : offsetCast U (x-z) = offsetCast U x-offsetCast U z := by
      apply Prod.ext <;> simp [offsetCast,Int.cast_sub]
    rw [he]
    have hiff : a.2-offsetCast U z =
        offsetCast U x-offsetCast U z+FiniteRangeJointField.vertexResidue U v ↔
        a.2 = offsetCast U x+FiniteRangeJointField.vertexResidue U v := by
      constructor <;> intro h
      · calc
          a.2 = (a.2-offsetCast U z)+offsetCast U z := by abel
          _ = _ := by rw [h]; abel
      · rw [h]; abel
    simp only [hiff]
  have hg := augmentedCellFaceData_translate G U z (x-localVertexDisplacement U v) a
  have hy : x-z-localVertexDisplacement U v =
      x-localVertexDisplacement U v-z := by abel
  change vertexIncidenceWeight U (a.2-offsetCast U z) (x-z) v *
      Φ (augmentedCellFaceData G U (augmentedJointTranslate U z a)
        (x-z-localVertexDisplacement U v)) v = _
  rw [hw,hy,hg]

/-- The base-density moment bound of qmom on the physical vertex extension. -/
theorem exists_nativeExtendedBaseDensitySq_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ) (x : Lattice),
      (Fintype.card (Face U) : ℝ) ≤ 4^N →
      1 ≤ s → (N+1 : ℝ) ≤ L*s^2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2*s →
      let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
      let μ := (law D).prod (offsetLaw U)
      (∫ a, augmentedLocalVertexValue G U (fun g => cellBaseEnergyDensity U g P)
        a x ^ 2 ∂μ) +
      (∫ a, augmentedLocalVertexValue G U (fun g => cellBaseResidualDensity U g P s)
        a x ^ 2 ∂μ) ≤ C*s^8 := by
  obtain ⟨C,hC,hbound⟩ := exists_nativeCellBaseDensities_sq_bound D E hradius hcross S L hL
  refine ⟨C,hC,?_⟩
  intro N U P s x hcard hs hN hp hq
  dsimp only
  let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let μ := (law D).prod (offsetLaw U)
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D (actualOddFiniteField D E hradius) N
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  let d := fun g => cellBaseEnergyDensity U g P
  let q := fun g => cellBaseResidualDensity U g P s
  have hd := integral_augmentedLocalVertexValue_sq_le D G hrange U d x
  have hq' := integral_augmentedLocalVertexValue_sq_le D G hrange U q x
  calc
    _ ≤ (∫ a, vertexInner U (d (A.toFun a)) (d (A.toFun a)) ∂μ) +
      (∫ a, vertexInner U (q (A.toFun a)) (q (A.toFun a)) ∂μ) := add_le_add hd hq'
    _ = ∫ a, vertexInner U (d (A.toFun a)) (d (A.toFun a)) +
      vertexInner U (q (A.toFun a)) (q (A.toFun a)) ∂μ := by
      rw [integral_add
        (A.integrable_comp (fun g => vertexInner U (d g) (d g)))
        (A.integrable_comp (fun g => vertexInner U (q g) (q g)))]
    _ ≤ _ := hbound N U P s hcard hs hN hp hq

/-- The literal local vertex energy and normalized difference densities. -/
def canonicalEnergyDensity (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    Vertex U → ℝ :=
  let F := localGradient U 1 one_pos g P
  let R := localResidual U 1 one_pos g P
  fun v => cellProductDensity U F F v + cellProductDensity U R R v

def canonicalDifferenceDensity (U : Rect) (g : Face U → ℝ) (P : Datum2)
    (s : ℝ) : Vertex U → ℝ :=
  let Z := localGradient U 1 one_pos g P-localResidual U 1 one_pos g P
  fun v => s⁻¹*cellProductDensity U Z Z v

/-- The exact mean energy identity on the full weighted vertex extension. -/
theorem integral_augmentedEnergyDensity_eq_coarse
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite)
    (U : Rect) (P : Datum2) (x : Lattice) :
    (∫ a, augmentedLocalVertexValue G U (fun g => canonicalEnergyDensity U g P)
      a x ∂(law D).prod (offsetLaw U)) =
      ∫ a, inner ℝ P (CelisoDuality.cellCoarse U
        (augmentedCellFaceData G U a 0) 1 one_pos P) ∂(law D).prod (offsetLaw U) := by
  rw [integral_augmentedLocalVertexValue D G hrange U]
  apply integral_congr_ae
  exact ae_of_all _ (fun a => by
    let g := augmentedCellFaceData G U a 0
    let F := localGradient U 1 one_pos g P
    let R := localResidual U 1 one_pos g P
    change (area U)⁻¹*∑ v : Vertex U, vertexWeight U v*
      (cellProductDensity U F F v+cellProductDensity U R R v) = _
    simp only [mul_add,Finset.sum_add_distrib]
    rw [cellProductDensity_mean_eq_inner,cellProductDensity_mean_eq_inner,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    simpa only [one_mul,F,R,g,localGradient,localResidual,localPrimalMinimizer,
      FiniteCell.Response.Grid.celmassF,FiniteCell.Response.Grid.celmassR,
      FiniteCell.Response.Grid.celmassX,CelisoDuality.cellCoarse] using
      (FiniteCell.Response.Grid.celmass_coarseEnergy U g 1 one_pos P).symm)

/-- Exact normalized residual-density mean: retain the original datum
subtraction, with no rate assumption. -/
theorem mul_integral_augmentedDifferenceDensity_eq_sub
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite)
    (U : Rect) (P : Datum2) {s : ℝ} (hs : 0 < s) (x : Lattice) :
    s*(∫ a, augmentedLocalVertexValue G U (fun g => canonicalDifferenceDensity U g P s)
      a x ∂(law D).prod (offsetLaw U)) =
      (∫ a, augmentedLocalVertexValue G U (fun g => canonicalEnergyDensity U g P)
      a x ∂(law D).prod (offsetLaw U)) -
      2*inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  let μ := (law D).prod (offsetLaw U)
  rw [integral_augmentedEnergyDensity_eq_coarse D G hrange U P x,
    integral_augmentedLocalVertexValue D G hrange U]
  have he (a : Ω × GridOffset U) :
      (area U)⁻¹*∑ v : Vertex U, vertexWeight U v*
        canonicalDifferenceDensity U (A.toFun a) P s v =
      s⁻¹*‖localGradient U 1 one_pos (A.toFun a) P-
        localResidual U 1 one_pos (A.toFun a) P‖^2 := by
    let Z := localGradient U 1 one_pos (A.toFun a) P-
      localResidual U 1 one_pos (A.toFun a) P
    change (area U)⁻¹*∑ v : Vertex U, vertexWeight U v*
        (s⁻¹*cellProductDensity U Z Z v) = s⁻¹*‖Z‖^2
    have h : (∑ v : Vertex U, vertexWeight U v*
        (s⁻¹*cellProductDensity U Z Z v)) =
        s⁻¹*∑ v : Vertex U, vertexWeight U v*cellProductDensity U Z Z v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [h]
    calc
      _ = s⁻¹*((area U)⁻¹*∑ v : Vertex U, vertexWeight U v*
          cellProductDensity U Z Z v) := by ring
      _ = _ := by rw [cellProductDensity_mean_eq_inner,real_inner_self_eq_norm_sq]
  change s*(∫ a, (area U)⁻¹*∑ v : Vertex U, vertexWeight U v*
      canonicalDifferenceDensity U (A.toFun a) P s v ∂μ) = _
  rw [integral_congr_ae (ae_of_all _ he),integral_const_mul,← mul_assoc,
    mul_inv_cancel₀ hs.ne',one_mul]
  simpa only [one_mul,SquareIce.CelisoDuality.AEChangingCellResidual.localDifferenceMoment,
    A,μ,augmentedJointCellDataMapOfFiniteRange_apply] using
    SquareIce.CelisoDuality.AEChangingCellResidual.localDifference_moment_eq U A μ 1 one_pos P



/-- Transfer of the actual normalized coarse response estimate to the two
mean bounds in qmom. The needed rate is stated as a premise, not assumed
to have been established by the cell moment argument. -/
theorem augmentedDensity_mean_bounds_of_coarse_rate
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite)
    (U : Rect) (p : EuclideanSpace ℝ (Fin 2)) {s δ : ℝ}
    (hs : 0 < s) (x : Lattice)
    (hRate : |(∫ a, inner ℝ (FiniteCell.pair p (s • p))
        (CelisoDuality.cellCoarse U (augmentedCellFaceData G U a 0)
          1 one_pos (FiniteCell.pair p (s • p))) ∂(law D).prod (offsetLaw U)) -
      2*s*‖p‖^2| ≤ s*δ) :
    let P := FiniteCell.pair p (s • p)
    let μ := (law D).prod (offsetLaw U)
    (∫ a, augmentedLocalVertexValue G U (fun g => canonicalDifferenceDensity U g P s)
      a x ∂μ) ≤ δ ∧
    |(∫ a, augmentedLocalVertexValue G U (fun g => canonicalEnergyDensity U g P)
      a x ∂μ)-2*s*‖p‖^2| ≤ s*δ := by
  dsimp only
  let P := FiniteCell.pair p (s • p)
  let μ := (law D).prod (offsetLaw U)
  have hd := integral_augmentedEnergyDensity_eq_coarse D G hrange U P x
  have hg := mul_integral_augmentedDifferenceDensity_eq_sub D G hrange U P hs x
  have hpq : inner ℝ (WithLp.fst P) (WithLp.snd P) = s*‖p‖^2 := by
    change inner ℝ p (s • p) = _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [hpq,hd] at hg
  have hUpper := (abs_le.mp hRate).2
  constructor
  · apply le_of_mul_le_mul_left _ hs
    rw [hg]
    simpa only [P,mul_assoc] using hUpper
  · rw [hd]
    exact hRate

end
end SquareIce.InfiniteVolume.NativeO3VertexExtension
