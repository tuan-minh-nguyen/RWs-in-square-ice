/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ContiguousCellNativeCovariance
import SquareIce.Probability.RaySpinkaWholeInteriorPower

/-!
# Proper-interior covariance on contiguous normalized cells

The coupling is indexed by the centre of the first observable.  Its whole
support event is used directly, with no arrow/cardinality union.  Only far
cell pairs need the exterior cube-separation hypothesis; near pairs are still
handled by the existing local second-moment estimate.
-/

open scoped BigOperators InnerProductSpace ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3ContiguousCellProperInteriorCovariance

open SquareIce SquareIce.Environment Components InfiniteVolume TorusLimit
open SquareIce.TorusLimit.M7
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect
open SquareIce.CellAveraging
open InfiniteVolume.NativeNormalizedCoarseFourth
open SquareIce.RaySpinka.WholeRegionCovariance
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.RaySpinka.WholeInteriorPower
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Two cubes are disjoint when one coordinate of their centres is farther
apart than the sum of their radii. -/
theorem not_mem_colorCube_of_far_coordinates
    {zx zy x : Lattice} {R Rext : ℕ}
    (hsep : (R : ℤ) + (Rext : ℤ) < |zy.1 - zx.1| ∨
      (R : ℤ) + (Rext : ℤ) < |zy.2 - zx.2|)
    (hx : x ∈ colorCube zy R) : x ∉ colorCube zx Rext := by
  rw [mem_colorCube] at hx
  intro hz
  rw [mem_colorCube] at hz
  rcases hsep with h | h
  · have htri : |zy.1 - zx.1| ≤ (R : ℤ) + (Rext : ℤ) := by
      calc
        |zy.1 - zx.1| ≤ |zy.1 - x.1| + |x.1 - zx.1| := abs_sub_le _ _ _
        _ ≤ (R : ℤ) + (Rext : ℤ) := add_le_add
          (by simpa only [abs_sub_comm] using hx.1) hz.1
    exact (not_le_of_gt h) htri
  · have htri : |zy.2 - zx.2| ≤ (R : ℤ) + (Rext : ℤ) := by
      calc
        |zy.2 - zx.2| ≤ |zy.2 - x.2| + |x.2 - zx.2| := abs_sub_le _ _ _
        _ ≤ (R : ℤ) + (Rext : ℤ) := add_le_add
          (by simpa only [abs_sub_comm] using hx.2) hz.2
    exact (not_le_of_gt h) htri

/-- The actual contiguous-grid far condition implies coordinate separation of
any two reconstruction centres.  Cell-anchor residues cost less than `Ncell`,
their two unit errors cost two, and the hypothesis therefore has the stated
conservative `+2` margin. -/
theorem far_coordinates_of_contiguousCells
    {Ncell : ℕ} (hNcell : 0 < Ncell)
    (θ : GridOffset (squareRect Ncell hNcell)) (x₀ : Lattice)
    {N : ℕ} (q q' : Fin N × Fin N) (d R Rext : ℕ)
    (hseparation : R + Rext + 2 ≤ d * Ncell)
    (hfar : q' ∉ nearbyCells q d)
    {zx zy : Lattice}
    (hzx₁ : |(cellAnchor (squareRect Ncell hNcell) θ
      (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) - zx).1| ≤ 1)
    (hzx₂ : |(cellAnchor (squareRect Ncell hNcell) θ
      (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) - zx).2| ≤ 1)
    (hzy₁ : |(cellAnchor (squareRect Ncell hNcell) θ
      (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q') - zy).1| ≤ 1)
    (hzy₂ : |(cellAnchor (squareRect Ncell hNcell) θ
      (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q') - zy).2| ≤ 1) :
    (R : ℤ) + (Rext : ℤ) < |zy.1 - zx.1| ∨
      (R : ℤ) + (Rext : ℤ) < |zy.2 - zx.2| := by
  classical
  let _ : NeZero Ncell := ⟨Nat.ne_of_gt hNcell⟩
  have hscale : (R : ℤ) + (Rext : ℤ) + 2 ≤ (d : ℤ) * (Ncell : ℤ) := by
    exact_mod_cast hseparation
  have hN : 0 < (Ncell : ℤ) := by exact_mod_cast hNcell
  have hR : 0 ≤ (R : ℤ) + (Rext : ℤ) := by positivity
  have hrx := localCoordinate_lt (N := Ncell) θ.1 (x₀.1 + (Ncell : ℤ) * (q.1.val : ℤ))
  have hrx' := localCoordinate_lt (N := Ncell) θ.1 (x₀.1 + (Ncell : ℤ) * (q'.1.val : ℤ))
  have hry := localCoordinate_lt (N := Ncell) θ.2 (x₀.2 + (Ncell : ℤ) * (q.2.val : ℤ))
  have hry' := localCoordinate_lt (N := Ncell) θ.2 (x₀.2 + (Ncell : ℤ) * (q'.2.val : ℤ))
  have hzx₁' := abs_le.mp hzx₁
  have hzx₂' := abs_le.mp hzx₂
  have hzy₁' := abs_le.mp hzy₁
  have hzy₂' := abs_le.mp hzy₂
  simp only [cellAnchor, cumulativeCellContiguousGrid, squareRect,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hzx₁' hzx₂' hzy₁' hzy₂'
  have hfour : q'.1.val + d < q.1.val ∨ q.1.val + d < q'.1.val ∨
      q'.2.val + d < q.2.val ∨ q.2.val + d < q'.2.val := by
    by_cases h1 : q.1.val ≤ q'.1.val + d
    · by_cases h2 : q'.1.val ≤ q.1.val + d
      · by_cases h3 : q.2.val ≤ q'.2.val + d
        · by_cases h4 : q'.2.val ≤ q.2.val + d
          · exfalso
            apply hfar
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h1, h2, h3, h4⟩
          · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
  rcases hfour with h | h | h | h
  · left
    apply lt_abs.mpr
    right
    have h' : (q'.1.val : ℤ) + (d : ℤ) < (q.1.val : ℤ) := by exact_mod_cast h
    have hx : zy.1 - zx.1 < 0 := by
      nlinarith
    have hb : (R : ℤ) + (Rext : ℤ) < -(zy.1 - zx.1) := by
      nlinarith
    exact hb
  · left
    apply lt_abs.mpr
    left
    have h' : (q.1.val : ℤ) + (d : ℤ) < (q'.1.val : ℤ) := by exact_mod_cast h
    have hb : (R : ℤ) + (Rext : ℤ) < zy.1 - zx.1 := by
      nlinarith
    exact hb
  · right
    apply lt_abs.mpr
    right
    have h' : (q'.2.val : ℤ) + (d : ℤ) < (q.2.val : ℤ) := by exact_mod_cast h
    have hy : zy.2 - zx.2 < 0 := by
      nlinarith
    have hb : (R : ℤ) + (Rext : ℤ) < -(zy.2 - zx.2) := by
      nlinarith
    exact hb
  · right
    apply lt_abs.mpr
    left
    have h' : (q.2.val : ℤ) + (d : ℤ) < (q'.2.val : ℤ) := by exact_mod_cast h
    have hb : (R : ℤ) + (Rext : ℤ) < zy.2 - zx.2 := by
      nlinarith
    exact hb

/-- Every arrow base in the far contiguous-cell observation box is outside
the first centre's exterior cube, with the radius condition proved above. -/
theorem arrowBases_outsideColorCube_of_contiguousCells
    {Ncell : ℕ} (hNcell : 0 < Ncell)
    (θ : GridOffset (squareRect Ncell hNcell)) (x₀ : Lattice)
    {N : ℕ} (q q' : Fin N × Fin N) (d R Rext : ℕ)
    (hseparation : R + Rext + 2 ≤ d*Ncell)
    (hfar : q' ∉ nearbyCells q d)
    {zx zy : Lattice}
    (hzx₁ : |(cellAnchor (squareRect Ncell hNcell) θ
      (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) - zx).1| ≤ 1)
    (hzx₂ : |(cellAnchor (squareRect Ncell hNcell) θ
      (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) - zx).2| ≤ 1)
    (hzy₁ : |(cellAnchor (squareRect Ncell hNcell) θ
      (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q') - zy).1| ≤ 1)
    (hzy₂ : |(cellAnchor (squareRect Ncell hNcell) θ
      (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q') - zy).2| ≤ 1) :
    ∀ v ∈ arrowObservationBox zy R, v.2 ∉ colorCube zx Rext := by
  intro v hv
  apply not_mem_colorCube_of_far_coordinates
    (far_coordinates_of_contiguousCells hNcell θ x₀ q q' d R Rext
      hseparation hfar hzx₁ hzx₂ hzy₁ hzy₂)
  exact (Finset.mem_product.mp hv).2

/-- Far-pair contiguous covariance from the proper-interior coupling centred
at the first observation box.  The exterior hypothesis concerns exactly the
second observation box and the radius-`Rext` cube about the first centre. -/
theorem coherent_contiguous_signedCovariance_le_of_properInterior_whole_far
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (hcellOdd : Odd Ncell) (σ : Phase) (θ : GridOffset (squareRect Ncell hNcell))
    {N : ℕ} (x₀ : Lattice) (d : ℕ) (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (t : ℝ) (hts : t ^ 2 = s⁻¹) (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (Rext : ℕ) (hRext : 1 ≤ Rext)
    {C ρ α : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (c : ∀ a : Lattice, ProperInteriorExteriorCoupling μ
      (outsideColorCube a (Rext - 1))
      ((arrowObservationBox a
        (max (squareRect Ncell hNcell).m (squareRect Ncell hNcell).n +
          1 + 2 ^ Ncut + 1)).biUnion arrowColorSupport)
      (C * ρ ^ α))
    (hout : ∀ q q' : Fin N × Fin N, q' ∉ nearbyCells q d →
      ∀ zx zy : Lattice,
        |(cellAnchor (squareRect Ncell hNcell) θ
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) - zx).1| ≤ 1 →
        |(cellAnchor (squareRect Ncell hNcell) θ
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) - zx).2| ≤ 1 →
        |(cellAnchor (squareRect Ncell hNcell) θ
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q') - zy).1| ≤ 1 →
        |(cellAnchor (squareRect Ncell hNcell) θ
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q') - zy).2| ≤ 1 →
        ∀ v ∈ arrowObservationBox zy
          (max (squareRect Ncell hNcell).m (squareRect Ncell hNcell).n +
            1 + 2 ^ Ncut + 1), v.2 ∉ colorCube zx Rext) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ Q : Datum2, ‖Q‖ = 1 →
      ∀ q q' : Fin N × Fin N, q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ (squareRect Ncell hNcell) θ
          (normalizedUnitCellQuadratic (squareRect Ncell hNcell) ν (by linarith) t Q)
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) ω -
          cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
            Ncut σ (squareRect Ncell hNcell) θ
            (normalizedUnitCellQuadratic (squareRect Ncell hNcell) ν (by linarith) t Q)
            (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q)) *
        (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ (squareRect Ncell hNcell) θ
          (normalizedUnitCellQuadratic (squareRect Ncell hNcell) ν (by linarith) t Q)
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q') ω -
          cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
            Ncut σ (squareRect Ncell hNcell) θ
            (normalizedUnitCellQuadratic (squareRect Ncell hNcell) ν (by linarith) t Q)
            (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q')) ∂D.π) ≤
        (2 * C ^ (1 - 2 / (4 : ℝ)) *
          (Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2)) *
          ρ ^ (α * (1 - 2 / (4 : ℝ))) := by
  let hν0 : 0 < ν := by linarith
  let hfinite := actualOddFiniteField D E hradius
  let U := squareRect Ncell hNcell
  let grid := cumulativeCellContiguousGrid U (N := N) x₀
  obtain ⟨Cf, hCf, hfourth⟩ :=
    O3ContiguousCellNativeCovariance.coherent_native_normalizedCellQuadratic_contiguous_fourth_uniform_unit_bound
      D E hradius hcross S L hL Ncut hNcell hcellOdd σ θ (N := N) x₀
      ν s hν hνs t hts hscale
  refine ⟨Cf, hCf, ?_⟩
  intro Q hQ q q' hfar
  let Fval := normalizedUnitCellQuadratic U ν hν0 t Q
  have hs : 0 < s := by linarith
  have hA : 0 ≤ 648 + 32768 * Cf * L ^ 4 := by positivity
  have hnorm : lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q))
        (4 : ℝ≥0∞) D.π *
      lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q'))
        (4 : ℝ≥0∞) D.π ≤
      Real.sqrt ((648 + 32768 * Cf * L ^ 4) * s ^ 4) := by
    apply O3ContiguousCellNativeCovariance.lpNorm_four_mul_le_sqrt_of_integral_four_le D.π
      (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q))
      (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q'))
    · exact SquareIce.RaySpinka.NativeCellCovariance.memLp_normalizedUnitCellObservable
        D hfinite Ncut σ U θ ν hν0 t Q (grid q) 4
    · exact SquareIce.RaySpinka.NativeCellCovariance.memLp_normalizedUnitCellObservable
        D hfinite Ncut σ U θ ν hν0 t Q (grid q') 4
    · exact hfourth Q hQ q
    · exact hfourth Q hQ q'
  have hmain := normalizedCumulativeCell_signedCovariance_le_of_properInterior_whole
    D μ hμ hfinite Ncut σ U θ ν hν0 t Q (grid q) (grid q') Rext hRext
    (q := (4 : ℝ)) (C := C) (r₀ := ρ) (t₀ := (1 : ℝ)) (α := α)
    (c := fun a => by simpa only [U, div_one] using c a)
    (hout := fun zx zy hzx₁ hzx₂ hzy₁ hzy₂ => by
      simpa only [U, grid] using hout q q' hfar zx zy hzx₁ hzx₂ hzy₁ hzy₂)
    (by norm_num) hC (by simpa using hρ)
  have hcoef : 2 * C ^ (1 - 2 / (4 : ℝ)) *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q))
          (ENNReal.ofReal (4 : ℝ)) D.π *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q'))
          (ENNReal.ofReal (4 : ℝ)) D.π ≤
      2 * C ^ (1 - 2 / (4 : ℝ)) * Real.sqrt ((648 + 32768 * Cf * L ^ 4) * s ^ 4) := by
    have hB : 0 ≤ 2 * C ^ (1 - 2 / (4 : ℝ)) := by positivity
    have hxy := mul_le_mul_of_nonneg_left
      (show lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q))
          (ENNReal.ofReal (4 : ℝ)) D.π *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q'))
          (ENNReal.ofReal (4 : ℝ)) D.π ≤
        Real.sqrt ((648 + 32768 * Cf * L ^ 4) * s ^ 4) by
        simpa only [ENNReal.ofReal_ofNat] using hnorm) hB
    nlinarith
  have hscaleSqrt : Real.sqrt ((648 + 32768 * Cf * L ^ 4) * s ^ 4) =
      Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2 := by
    rw [Real.sqrt_mul hA, show s ^ 4 = (s ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg s)]
  calc
    _ ≤ 2 * C ^ (1 - 2 / (4 : ℝ)) *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q))
          (ENNReal.ofReal (4 : ℝ)) D.π *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q'))
          (ENNReal.ofReal (4 : ℝ)) D.π * ρ ^ (α * (1 - 2 / (4 : ℝ))) := by
      simpa only [div_one] using hmain
    _ ≤ (2 * C ^ (1 - 2 / (4 : ℝ)) *
        Real.sqrt ((648 + 32768 * Cf * L ^ 4) * s ^ 4)) *
          ρ ^ (α * (1 - 2 / (4 : ℝ))) := by
      exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hρ _)
    _ = _ := by rw [hscaleSqrt]

/-- Full contiguous coarse-matrix second moment using proper whole-interior
couplings only on far pairs.  The conclusion and scale constants are exactly
those of the accepted native whole-region client; the fixed global coupling
has been replaced by the centre-indexed family used in the manuscript. -/
theorem coherent_native_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_of_properInterior_whole
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (hcellOdd : Odd Ncell) (σ : Phase) (θ : GridOffset (squareRect Ncell hNcell))
    (x₀ : Lattice) {N : ℕ} (hN : Odd N) (d : ℕ)
    {T Crate α : ℝ} (hCrate : 0 ≤ Crate) (hα : 0 ≤ α)
    (hT : 1 ≤ T) (hTN : T ≤ (N : ℝ))
    (hd : Real.sqrt ((N : ℝ) * T) ≤ (d : ℝ))
    (hd' : (d : ℝ) ≤ Real.sqrt ((N : ℝ) * T) + 1)
    (ν : ℝ) (hν : 1 ≤ ν) (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
      hNcell ν (by linarith)))⁻¹)
    (hscale : (Ncut + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
      hNcell ν (by linarith))) ^ 2)
    (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (Rext : ℕ) (hRext : 1 ≤ Rext)
    (c : ∀ a : Lattice, ProperInteriorExteriorCoupling μ
      (outsideColorCube a (Rext - 1))
      ((arrowObservationBox a
        (max (squareRect Ncell hNcell).m (squareRect Ncell hNcell).n +
          1 + 2 ^ Ncut + 1)).biUnion arrowColorSupport)
      (Crate * (T / (d : ℝ)) ^ α))
    (hseparation : (max (squareRect Ncell hNcell).m
        (squareRect Ncell hNcell).n + 1 + 2 ^ Ncut + 1) + Rext + 2 ≤
      d * Ncell) :
    let hν0 : 0 < ν := by linarith
    let fairM := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
        hNcell ν hν0
    let s := meanCellInverseFlux fairM
    ∃ Cb Cm Cf : ℝ, 0 < Cb ∧ 0 < Cm ∧ 0 < Cf ∧
      (∫ ω, ‖normalizedCellCoarse_contiguousGridAverage
        D (actualOddFiniteField D E hradius) Ncut σ (squareRect Ncell hNcell)
          θ (N := N) x₀ ν hν0 t ω - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂D.π) ≤
        256 * (26 * (((18 + 128 * Cb * L ^ 2) * s ^ 2) +
            2 * Crate ^ (1 - 2 / (4 : ℝ)) *
              (Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2)) *
            (T / (N : ℝ)) ^ (min 1 ((α * (1 - 2 / (4 : ℝ))) / 2)) +
          (meanCellDefect fairM / 2 +
            (Real.sqrt (Real.sqrt (648 + 32768 * Cm * L ^ 4)) * s) /
              (N : ℝ) ^ 2) ^ 2) := by
  dsimp only
  let hν0 : 0 < ν := by linarith
  let fairM := fairPhaseMeanCellMatrix D
    (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
      hNcell ν hν0
  let s := meanCellInverseFlux fairM
  let p := α * (1 - 2 / (4 : ℝ))
  let ρ := T / (d : ℝ)
  obtain ⟨_hd₀, _hq, hνs, _hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D (actualOddFiniteField D E hradius) hreflect htrans hrev Ncut hNcell ν hν0
  have hNpos : 0 < N := hN.pos
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hNpos
  have hρ : 0 ≤ ρ := by
    have hdpos : 0 < (d : ℝ) := by
      have hprod : 1 ≤ (N : ℝ) * T := one_le_mul_of_one_le_of_one_le hN₁ hT
      have hs : 1 ≤ Real.sqrt ((N : ℝ) * T) := by
        have h := Real.sqrt_le_sqrt hprod
        simpa using h
      linarith
    exact div_nonneg (by linarith) hdpos.le
  obtain ⟨Cf, hCf, hcov⟩ :=
    coherent_contiguous_signedCovariance_le_of_properInterior_whole_far
      D E hradius hcross S L hL Ncut hNcell hcellOdd σ θ (N := N) x₀ d
      ν s hν hνs t hts hscale μ hμ Rext hRext hCrate hρ
      (c := fun a => by simpa only [ρ] using c a)
      (hout := fun q q' hfar zx zy hzx₁ hzx₂ hzy₁ hzy₂ =>
        arrowBases_outsideColorCube_of_contiguousCells hNcell θ x₀ q q' d _ Rext
          hseparation hfar hzx₁ hzx₂ hzy₁ hzy₂)
  let Kcov := 2 * Crate ^ (1 - 2 / (4 : ℝ)) *
    (Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2)
  have hKcov : 0 ≤ Kcov := by
    dsimp only [Kcov]
    have hs : 0 ≤ s := le_trans (by linarith : (0 : ℝ) ≤ ν) hνs
    positivity
  obtain ⟨Cb, Cm, hCb, hCm, hout⟩ :=
    O3ContiguousCellMatrixMoment.coherent_native_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_of_far
      D E hradius hcross S hreflect htrans hrev L hL Ncut hNcell hcellOdd σ θ x₀
      hN d (K := Kcov) (p := p) hKcov hT hTN (by
        dsimp only [p]
        exact mul_nonneg hα (by norm_num))
      hd hd' ν hν t hts hscale
  refine ⟨Cb, Cm, Cf, hCb, hCm, hCf, ?_⟩
  apply hout
  intro Q hQ q q' hfar
  have hc := hcov Q hQ q q' hfar
  change _ ≤ Kcov * (T / (d : ℝ)) ^ p
  simpa only [Kcov, p, ρ] using hc

end

end SquareIce.ComponentBandBridge.O3ContiguousCellProperInteriorCovariance
