import SquareIce.Analysis.Occupation.LocalMean
import SquareIce.InfiniteVolume.NativeO3AdjointExtension

/-!
# Proposition 6.12. Stationary extensions at the real-radius cutoff

We work under the product of the planar law, the uniform checkerboard
phase and the uniform cell offset. The same weighted extensions enter
the divergence equations, the means and the second moments.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.O3LocalDependence
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.InfiniteVolume.NativeO3AdjointExtension
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open SquareIce.InfiniteVolume.NativeO3PotentialMoments
open SquareIce.TorusLimit

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The two cell identities, including the factor on the second current. -/
theorem planar_cell_divergence (U : Rect) (hU : U.m = U.n)
    (g : Face U → ℝ) (P : Datum2) (s : ℝ) (v : Vertex U) :
    canonicalEnergyDensity U g P v = cellBaseEnergyDensity U g P v +
      cellGradientAdjoint U (canonicalEnergyCurrent U g P) v ∧
    canonicalDifferenceDensity U g P s v = cellBaseResidualDensity U g P s v +
      cellGradientAdjoint U (canonicalResidualCurrent U g P s) v := by
  obtain ⟨hd, hg⟩ := canonicalCellResidual_density U hU g P v
  refine ⟨hd, ?_⟩
  unfold canonicalDifferenceDensity cellBaseResidualDensity canonicalResidualCurrent
  rw [cellGradientAdjoint_smul, ← mul_add]
  exact congrArg (fun z : ℝ => s⁻¹ * z) hg

/-- Translation by a lattice vector acts on both the phase and the
offset. The law is invariant and the vertex and edge values are covariant. -/
theorem planar_local_stationarity (D : StationaryModel) (R : ℝ) (U : Rect) (z : Lattice) :
    let G := planarAugmentedFaceField R
    let μ := (law D).prod (offsetLaw U)
    MeasurePreserving (augmentedJointTranslate U z) μ μ ∧
    (∀ (d : (Face U → ℝ) → Vertex U → ℝ) (a : Ω × GridOffset U) (x : Lattice),
      augmentedLocalVertexValue G U d (augmentedJointTranslate U z a) (x - z) =
        augmentedLocalVertexValue G U d a x) ∧
    (∀ (V : (Face U → ℝ) → EdgeField U) (i : Axis) (a : Ω × GridOffset U) (x : Lattice),
      augmentedLocalEdgeValue G U V i (augmentedJointTranslate U z a) (x - z) =
        augmentedLocalEdgeValue G U V i a x) := by
  intro G μ
  exact ⟨measurePreserving_augmentedCellJointTranslate D U z,
    fun d a x => augmentedLocalVertexValue_translate G U d z x a,
    fun V i a x => augmentedLocalEdgeValue_translate G U V i z x a⟩

/-- Both divergence identities hold at every lattice vertex, including
vertices common to two or four cells. -/
theorem planar_local_divergence (R : ℝ) (U : Rect) (hU : U.m = U.n)
    (P : Datum2) (s : ℝ) (a : Ω × GridOffset U) (x : Lattice) :
    let G := planarAugmentedFaceField R
    (augmentedLocalVertexValue G U (fun g => canonicalEnergyDensity U g P) a x =
      augmentedLocalVertexValue G U (fun g => cellBaseEnergyDensity U g P) a x +
      MinimizerDivergence.currentDivergenceData
        (fun i y => augmentedLocalEdgeValue G U (fun g => canonicalEnergyCurrent U g P) i a y) x) ∧
    (augmentedLocalVertexValue G U (fun g => canonicalDifferenceDensity U g P s) a x =
      augmentedLocalVertexValue G U (fun g => cellBaseResidualDensity U g P s) a x +
      MinimizerDivergence.currentDivergenceData
        (fun i y => augmentedLocalEdgeValue G U (fun g => canonicalResidualCurrent U g P s) i a y) x) := by
  intro G
  exact canonicalExtendedDensity_eq_base_add_divergence G U hU P s a x

/-- At fixed phase and offset, we only need the arrows in one box to
determine every weighted vertex observable at the origin. -/
theorem planar_local_vertex_agreement (R : ℝ) (U : Rect) (hU : U.m = U.n)
    (hR : (U.m : ℝ) ≤ R) (Φ : (Face U → ℝ) → Vertex U → ℝ)
    (θ : GridOffset U) (σ : Phase) {ω η : Environment}
    (h : BoxArrowAgreement (7 * ⌈R⌉₊) ω η) :
    let G := planarAugmentedFaceField R
    augmentedLocalVertexValue G U Φ ((ω, σ), θ) 0 =
      augmentedLocalVertexValue G U Φ ((η, σ), θ) 0 := by
  intro G
  rw [augmentedLocalVertexValue_eq_anchored, augmentedLocalVertexValue_eq_anchored]
  apply Finset.sum_congr rfl
  intro v _
  have he : anchoredFaceData G U (ω, σ) (0 - localVertexDisplacement U v) =
      anchoredFaceData G U (η, σ) (0 - localVertexDisplacement U v) :=
    planar_incident_cell_agreement R U hU hR σ v h
  dsimp only
  rw [he]

/-- Locality of the two base densities for the same box of arrows. -/
theorem planar_local_base_agreement (R : ℝ) (U : Rect) (hU : U.m = U.n)
    (hR : (U.m : ℝ) ≤ R) (P : Datum2) (s : ℝ) (θ : GridOffset U) (σ : Phase)
    {ω η : Environment} (h : BoxArrowAgreement (7 * ⌈R⌉₊) ω η) :
    let G := planarAugmentedFaceField R
    let d := augmentedLocalVertexValue G U (fun f => cellBaseEnergyDensity U f P)
    let b := augmentedLocalVertexValue G U (fun f => cellBaseResidualDensity U f P s)
    d ((ω, σ), θ) 0 = d ((η, σ), θ) 0 ∧ b ((ω, σ), θ) 0 = b ((η, σ), θ) 0 := by
  intro G d b
  exact ⟨planar_local_vertex_agreement R U hU hR (fun f => cellBaseEnergyDensity U f P)
    θ σ h, planar_local_vertex_agreement R U hU hR (fun f => cellBaseResidualDensity U f P s)
    θ σ h⟩

/-- Averaging the offset preserves the expected value of any observable
of the cell at the origin. -/
theorem planar_offset_mean_eq (D : StationaryModel) (R : ℝ) (U : Rect)
    (Φ : (Face U → ℝ) → ℝ) :
    let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
    (∫ a, Φ (augmentedCellFaceData (planarAugmentedFaceField R) U a 0)
      ∂(law D).prod (offsetLaw U)) = ∫ ω, Φ (g.toFun ω) ∂law D := by
  intro g
  rw [integral_augmentedCellObservable_atZero_eq_fixedOffset D _
    (planarAugmentedFaceField_finite_range R) U Φ]
  have hz : cellAnchor U 0 0 = 0 := by
    simp [cellAnchor, localCoordinate]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  dsimp only
  rw [planarAugmentedFaceField_cellData]
  change Φ ((cellData _ _ _ U (cellAnchor U 0 0)).toFun ω) = _
  rw [hz]

/-- The first two mean estimates in Proposition 6.12 follow from the
matrix estimate of Proposition 6.9 at the same square and cutoff. -/
theorem planar_local_density_means (plane : E1.BalancedPlaneLimit)
    {r : ℕ} (hr : 0 < r) (R : ℝ) {s ε : ℝ} (hs : 0 < s)
    (p : EuclideanSpace ℝ (Fin 2)) (x : Lattice) :
    let U := smallSquare r hr
    let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
    let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (g.toFun ω) 1 one_pos
      (Real.sqrt s)⁻¹ i j ∂law plane.model
    let G := planarAugmentedFaceField R
    let μ := (law plane.model).prod (offsetLaw U)
    let P := pair p (s • p)
    ‖B - 1‖ ≤ ε →
    (∫ a, augmentedLocalVertexValue G U (fun f => canonicalDifferenceDensity U f P s)
      a x ∂μ) ≤ 2 * ε * ‖p‖ ^ 2 ∧
    |(∫ a, augmentedLocalVertexValue G U (fun f => canonicalEnergyDensity U f P)
      a x ∂μ) - 2 * s * ‖p‖ ^ 2| ≤ s * (2 * ε * ‖p‖ ^ 2) := by
  intro U g B G μ P hB
  apply augmentedDensity_mean_bounds_of_coarse_rate plane.model G
    (planarAugmentedFaceField_finite_range R) U p hs x
  rw [planar_offset_mean_eq plane.model R U
    (fun f => inner ℝ P (CelisoDuality.cellCoarse U f 1 one_pos P))]
  exact local_mean_energy_error (μ := law plane.model) g hs p hB

/-- The second moments of the vertex extensions are bounded by the
weighted second moments in the cell. -/
theorem planar_extended_base_density_sq_le (D : StationaryModel)
    (R : ℝ) (U : Rect) (P : Datum2) (s : ℝ) (x : Lattice) :
    let G := planarAugmentedFaceField R
    let μ := (law D).prod (offsetLaw U)
    (∫ a, augmentedLocalVertexValue G U (fun g => cellBaseEnergyDensity U g P) a x ^ 2 ∂μ) +
    (∫ a, augmentedLocalVertexValue G U (fun g => cellBaseResidualDensity U g P s) a x ^ 2 ∂μ) ≤
    ∫ a, let g := augmentedCellFaceData G U a 0
         vertexInner U (cellBaseEnergyDensity U g P) (cellBaseEnergyDensity U g P) +
           vertexInner U (cellBaseResidualDensity U g P s) (cellBaseResidualDensity U g P s) ∂μ := by
  intro G μ
  let A := augmentedJointCellDataMapOfFiniteRange G (planarAugmentedFaceField_finite_range R) U 0
  let d := fun f => cellBaseEnergyDensity U f P
  let b := fun f => cellBaseResidualDensity U f P s
  have hd := integral_augmentedLocalVertexValue_sq_le D G
    (planarAugmentedFaceField_finite_range R) U d x
  have hb := integral_augmentedLocalVertexValue_sq_le D G
    (planarAugmentedFaceField_finite_range R) U b x
  refine (add_le_add hd hb).trans_eq ?_
  exact (integral_add (μ := μ) (A.integrable_comp (fun f => vertexInner U (d f) (d f)))
    (A.integrable_comp (fun f => vertexInner U (b f) (b f)))).symm

/-- We sum over both orientations of each extended current. -/
theorem planar_extended_current_sq_le (D : StationaryModel)
    (R : ℝ) (U : Rect) (P : Datum2) (s : ℝ) (x : Lattice) :
    let G := planarAugmentedFaceField R
    let μ := (law D).prod (offsetLaw U)
    ((∫ a, augmentedLocalEdgeValue G U (fun g => canonicalEnergyCurrent U g P) 0 a x ^ 2 ∂μ) +
     (∫ a, augmentedLocalEdgeValue G U (fun g => canonicalEnergyCurrent U g P) 1 a x ^ 2 ∂μ)) +
    ((∫ a, augmentedLocalEdgeValue G U (fun g => canonicalResidualCurrent U g P s) 0 a x ^ 2 ∂μ) +
     (∫ a, augmentedLocalEdgeValue G U (fun g => canonicalResidualCurrent U g P s) 1 a x ^ 2 ∂μ)) ≤
      ∫ a, nativeCellCurrentSq U (augmentedCellFaceData G U a 0) P s ∂μ := by
  intro G μ
  let A := augmentedJointCellDataMapOfFiniteRange G (planarAugmentedFaceField_finite_range R) U 0
  let V := fun f => canonicalEnergyCurrent U f P
  let W := fun f => canonicalResidualCurrent U f P s
  have hd := integral_augmentedLocalEdgeValue_sq_sum_le D G
    (planarAugmentedFaceField_finite_range R) U V x
  have hg := integral_augmentedLocalEdgeValue_sq_sum_le D G
    (planarAugmentedFaceField_finite_range R) U W x
  refine (add_le_add hd hg).trans_eq ?_
  exact (integral_add (μ := μ) (A.integrable_comp (fun f => ‖V f‖ ^ 2))
    (A.integrable_comp (fun f => ‖W f‖ ^ 2))).symm

end
end SquareIce.FiniteCell.ShortInterval
