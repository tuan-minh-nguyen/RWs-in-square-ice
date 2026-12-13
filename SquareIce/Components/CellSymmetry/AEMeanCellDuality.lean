import SquareIce.Components.CellSymmetry.AEPhaseCellReversal
import SquareIce.Components.CellSymmetry.NativeMeanCellDuality

/-!
# Well-posed one-phase mean-cell duality for an actual AE band

The strong `ActualBandData` carrier is empty.  This file instead uses the
zero-on-infinite `AEActualBandData` field and its literal finite-cell coarse
operator.  At every fixed offset the field has finite range on the finitely
many faces of the cell.  Consequently all environment/offset integrability
inputs of the one-phase mean Young theorem are proved, rather than assumed.

No square symmetry is imposed.  The final inequalities are therefore only the
one-phase scalar-coefficient duality bounds, not the four-block `celiso`
formula.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEMeanCell

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open TorusLimit
open SquareIce.CelisoReversal.AEPhaseResponse

noncomputable section

local instance aeMeanCellNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance aeMeanCellNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

local instance aeMeanCellOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

variable {D : StationaryModel} {ι : Type*}

/-- Each phase value takes finitely many real values.  Its domain law plays no
role: this is a deterministic property of the zero-on-infinite actual band. -/
theorem finite_range_phaseValue (B : AEActualBandData D ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (x : Lattice) :
    (Set.range (fun ω => B.phaseValue σ x ω)).Finite := by
  apply (B.finite_range_value (x - phaseAnchor σ)).subset
  rintro _ ⟨ω, rfl⟩
  exact ⟨translate (phaseAnchor σ) ω, rfl⟩

/-- At a fixed offset and lattice point, only finitely many face values enter
the actual cell problem.  Their simultaneous range is finite. -/
theorem finite_range_phaseCellFaceData (B : AEActualBandData D ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (θ : GridOffset U) (x : Lattice) :
    (Set.range (fun ω => phaseCellFaceData B σ U θ x ω)).Finite := by
  let y : Rect.Face U → Lattice := fun f =>
    cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ))
  let t : Rect.Face U → Set ℝ := fun f =>
    Set.range (fun ω => B.phaseValue σ (y f) ω)
  apply (Set.Finite.pi (t := t) (fun f => finite_range_phaseValue B σ (y f))).subset
  rintro _ ⟨ω, rfl⟩
  intro f _hf
  exact ⟨ω, rfl⟩

/-- The fixed-offset local face data as a genuine finite-range measurable
map.  This discharges coarse-response measurability through the existing and
already checked finite-dimensional minimizer construction. -/
noncomputable def phaseCellDataFixedMap (B : AEActualBandData D ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (θ : GridOffset U) (x : Lattice) :
    FiniteRangeMap Environment (Rect.Face U → ℝ) where
  toFun := fun ω => phaseCellFaceData B σ U θ x ω
  measurable_toFun := by
    apply measurable_pi_lambda
    intro f
    exact B.measurable_phaseValue σ _
  finite_range := finite_range_phaseCellFaceData B σ U θ x

@[simp] lemma phaseCellDataFixedMap_toFun (B : AEActualBandData D ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    (phaseCellDataFixedMap B σ U θ x).toFun ω = phaseCellFaceData B σ U θ x ω := rfl

/-- Every fixed-offset quadratic coarse response is integrable on every finite
environment measure.  No almost-sure global finiteness upgrade is used. -/
theorem integrable_phaseBandCoarse_quadratic (B : AEActualBandData D ι)
    {μ : Measure Environment} [IsFiniteMeasure μ]
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice) (P : Datum2) :
    Integrable (fun ω => inner ℝ P
      (phaseBandCoarse B σ U ν hν θ x ω P)) μ := by
  exact (phaseCellDataFixedMap B σ U θ x).integrable_comp (fun g =>
    inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))

/-- The outer offset space is finite, so the inner expectations are integrable
without an additional joint-measurability or Fubini hypothesis. -/
theorem integrable_offset_phaseBandCoarse_quadratic (B : AEActualBandData D ι)
    {μ : Measure Environment} [IsFiniteMeasure μ]
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (P : Datum2) :
    Integrable (fun θ => ∫ ω, inner ℝ P
      (phaseBandCoarse B σ U ν hν θ x ω P) ∂μ) (offsetLaw U) :=
  Integrable.of_finite

/-- Nonnegativity of the literal AE phase coarse response. -/
theorem phaseBandCoarse_quadratic_nonneg {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (P : Datum2) :
    0 ≤ inner ℝ P (phaseBandCoarse B σ U ν hν θ x ω P) := by
  exact CelisoDuality.cellCoarse_quadratic_nonneg U
    (phaseCellFaceData B σ U θ x ω) ν hν P

/-- The zero variation gives the same pure-flux upper bound on the genuine AE
band, including at environments with an infinite marked component. -/
theorem phaseBandCoarse_zeroTrial_qq_le {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair 0 q) (phaseBandCoarse B σ U ν hν θ x ω (pair 0 q)) ≤
      ν⁻¹ * ‖q‖ ^ 2 := by
  exact CelisoDuality.cellCoarse_zeroTrial_qq_le U
    (phaseCellFaceData B σ U θ x ω) ν hν q

/-- Nonnegativity survives the literal offset and environment expectations. -/
theorem phaseCentreResponse_quadratic_nonneg {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ phaseCentreResponse μ B σ hN ν hν P P := by
  unfold phaseCentreResponse
  apply integral_nonneg
  intro θ
  apply integral_nonneg
  intro ω
  exact phaseBandCoarse_quadratic_nonneg B σ (squareRect N hN) ν hν θ 0 ω P

/-- Exact zero-trial bound after both expectations.  Integrability of the
nonnegative minorant is available from finite local support. -/
theorem phaseCentreResponse_zeroTrial_qq_le {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : AEActualBandData D ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (q : EuclideanSpace ℝ (Fin 2)) :
    phaseCentreResponse μ B σ hN ν hν (pair 0 q) (pair 0 q) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
  let U := squareRect N hN
  let f : GridOffset U → Environment → ℝ := fun θ ω =>
    inner ℝ (pair 0 q) (phaseBandCoarse B σ U ν hν θ 0 ω (pair 0 q))
  have hinner (θ : GridOffset U) : (∫ ω, f θ ω ∂μ) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
    have hi := integral_mono_of_nonneg
      (f := f θ) (g := fun _ : Environment => ν⁻¹ * ‖q‖ ^ 2)
      (ae_of_all _ (fun ω => phaseBandCoarse_quadratic_nonneg B σ U ν hν θ 0 ω (pair 0 q)))
      (integrable_const (μ := μ) _)
      (ae_of_all _ (fun ω => phaseBandCoarse_zeroTrial_qq_le B σ U ν hν θ 0 ω q))
    simpa using hi
  unfold phaseCentreResponse
  change (∫ θ, ∫ ω, f θ ω ∂μ ∂offsetLaw U) ≤ ν⁻¹ * ‖q‖ ^ 2
  have hi := integral_mono_of_nonneg
    (f := fun θ => ∫ ω, f θ ω ∂μ) (g := fun _ : GridOffset U => ν⁻¹ * ‖q‖ ^ 2)
    (ae_of_all _ (fun θ => integral_nonneg (fun ω =>
      phaseBandCoarse_quadratic_nonneg B σ U ν hν θ 0 ω (pair 0 q))))
    (integrable_const (μ := offsetLaw U) _)
    (ae_of_all _ hinner)
  simpa using hi

/-- Unconditional one-phase mean inverse Young inequality for the actual AE
band.  Both inner integrability fields are constructed by
`integrable_phaseBandCoarse_quadratic`; the outer ones are finite-type facts. -/
theorem phaseCentreResponse_young {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : AEActualBandData D ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
      phaseCentreResponse μ B σ hN ν hν P P +
        phaseCentreResponse μ B σ hN ν hν Q Q := by
  have hP (θ : GridOffset (squareRect N hN)) :=
    integrable_phaseBandCoarse_quadratic B (μ := μ) σ
      (squareRect N hN) ν hν θ 0 P
  have hQ (θ : GridOffset (squareRect N hN)) :=
    integrable_phaseBandCoarse_quadratic B (μ := μ) σ
      (squareRect N hN) ν hν θ 0 Q
  have hPout := integrable_offset_phaseBandCoarse_quadratic B (μ := μ) σ
    (squareRect N hN) ν hν (x := 0) P
  have hQout := integrable_offset_phaseBandCoarse_quadratic B (μ := μ) σ
    (squareRect N hN) ν hν (x := 0) Q
  have hθ (θ : GridOffset (squareRect N hN)) :
      2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
        (∫ ω, inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω P) ∂μ) +
          ∫ ω, inner ℝ Q (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω Q) ∂μ := by
    exact CelisoDuality.integral_cellCoarse_young (squareRect N hN)
      (fun ω => phaseCellFaceData B σ (squareRect N hN) θ 0 ω)
      ν hν P Q (hP θ) (hQ θ)
  have hi := integral_mono_ae
    (f := fun _ : GridOffset (squareRect N hN) =>
      2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q))
    (g := fun θ =>
      (∫ ω, inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω P) ∂μ) +
        ∫ ω, inner ℝ Q (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω Q) ∂μ)
    (integrable_const _) (hPout.add hQout) (ae_of_all _ hθ)
  rw [integral_add hPout hQout] at hi
  simpa only [phaseCentreResponse, integral_const, IsProbabilityMeasure.measure_univ,
    Measure.real, ENNReal.toReal_one, one_smul] using hi

/-- Product of the aligned pure-potential and pure-flux one-phase mean
coefficients.  This is the scalar `ab ≥ 1` conclusion of celdual, with no
four-orbit or diagonal-scalarity input. -/
theorem one_le_phaseCentreResponse_pp00_mul_qq00 {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : AEActualBandData D ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    1 ≤ phaseCentreResponse μ B σ hN ν hν
        (pair CelisoTranspose.SquareOrbit.e0 0) (pair CelisoTranspose.SquareOrbit.e0 0) *
      phaseCentreResponse μ B σ hN ν hν
        (pair 0 CelisoTranspose.SquareOrbit.e0) (pair 0 CelisoTranspose.SquareOrbit.e0) := by
  let P : Datum2 := pair CelisoTranspose.SquareOrbit.e0 0
  let Q : Datum2 := pair 0 CelisoTranspose.SquareOrbit.e0
  let a := phaseCentreResponse μ B σ hN ν hν P P
  let b := phaseCentreResponse μ B σ hN ν hν Q Q
  have ha : 0 ≤ a := phaseCentreResponse_quadratic_nonneg μ B σ hN ν hν P
  have hb : 0 ≤ b := phaseCentreResponse_quadratic_nonneg μ B σ hN ν hν Q
  have hyoung (t : ℝ) : 2 * t ≤ a + t ^ 2 * b := by
    have hy := phaseCentreResponse_young μ B σ hN ν hν P (t • Q)
    have hleft : 2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) (t • Q)) = 2 * t := by
      change 2 * inner ℝ (pair CelisoTranspose.SquareOrbit.e0
        (0 : EuclideanSpace ℝ (Fin 2)))
        (exchange (EuclideanSpace ℝ (Fin 2))
          (t • pair 0 CelisoTranspose.SquareOrbit.e0)) = 2 * t
      rw [map_smul, real_inner_smul_right]
      simp
    have hscale : phaseCentreResponse μ B σ hN ν hν (t • Q) (t • Q) = t ^ 2 * b := by
      have hlinear_left (R S : Datum2) :
          phaseCentreResponse μ B σ hN ν hν (t • R) S =
            t * phaseCentreResponse μ B σ hN ν hν R S := by
        unfold phaseCentreResponse
        simp_rw [real_inner_smul_left, integral_const_mul]
      have hlinear_right (R S : Datum2) :
          phaseCentreResponse μ B σ hN ν hν R (t • S) =
            t * phaseCentreResponse μ B σ hN ν hν R S := by
        unfold phaseCentreResponse
        simp_rw [map_smul, real_inner_smul_right, integral_const_mul]
      dsimp only [Q, b]
      rw [hlinear_left, hlinear_right]
      ring
    rw [hleft, hscale] at hy
    exact hy
  exact CelisoDuality.one_le_mul_of_nonneg_of_young_family ha hb hyoung

/-- The pure-flux coefficient is strictly positive, from duality rather than a
positivity assumption on the random band. -/
theorem phaseCentreResponse_qq00_pos {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : AEActualBandData D ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    0 < phaseCentreResponse μ B σ hN ν hν
      (pair 0 CelisoTranspose.SquareOrbit.e0) (pair 0 CelisoTranspose.SquareOrbit.e0) := by
  let Q : Datum2 := pair 0 CelisoTranspose.SquareOrbit.e0
  have hp := one_le_phaseCentreResponse_pp00_mul_qq00 μ B σ hN ν hν
  have hn := phaseCentreResponse_quadratic_nonneg μ B σ hN ν hν Q
  change 0 ≤ phaseCentreResponse μ B σ hN ν hν Q Q at hn
  by_contra hnot
  have hz : phaseCentreResponse μ B σ hN ν hν Q Q = 0 :=
    le_antisymm (not_lt.mp hnot) hn
  change 1 ≤ phaseCentreResponse μ B σ hN ν hν
    (pair CelisoTranspose.SquareOrbit.e0 0) (pair CelisoTranspose.SquareOrbit.e0 0) *
      phaseCentreResponse μ B σ hN ν hν Q Q at hp
  rw [hz, mul_zero] at hp
  linarith

/-- The one-phase inverse-flux normalization `ν ≤ b⁻¹` on the actual AE
carrier. -/
theorem nu_le_phaseCentreResponse_qq00_inv {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : AEActualBandData D ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    ν ≤ (phaseCentreResponse μ B σ hN ν hν
      (pair 0 CelisoTranspose.SquareOrbit.e0) (pair 0 CelisoTranspose.SquareOrbit.e0))⁻¹ := by
  have hbpos := phaseCentreResponse_qq00_pos μ B σ hN ν hν
  have hb := phaseCentreResponse_zeroTrial_qq_le μ B σ hN ν hν
    CelisoTranspose.SquareOrbit.e0
  have hb' : phaseCentreResponse μ B σ hN ν hν
      (pair 0 CelisoTranspose.SquareOrbit.e0) (pair 0 CelisoTranspose.SquareOrbit.e0) ≤ ν⁻¹ := by
    simpa using hb
  have hi := (inv_le_inv₀ (inv_pos.mpr hν) hbpos).mpr hb'
  simpa using hi

end
end SquareIce.CelisoDuality.AEMeanCell
