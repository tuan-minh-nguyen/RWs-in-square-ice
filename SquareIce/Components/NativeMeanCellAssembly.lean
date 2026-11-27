import SquareIce.Components.NativeMeanCellDuality
import SquareIce.Components.ActualBandDataInfiniteComponent

/-!
# Full four-block mean-cell assembly on the strong native band

The matrix coordinates are literally `(p₀,p₁,q₀,q₁)`.  The four-diagonal
entry statement joins the native four-orbit scalarity, height-reversal
cancellation, cell-duality product and zero-trial bounds on one environment
law and one marked band.  No scalarity, nonnegativity, or mixed-block premise
is added.

The strong `ActualBandData` interface requires finiteness at every
environment.  We also retain the root's explicit infinite-component
obstruction: its index type is necessarily empty.  Consequently the normalized
assembly is a precise conditional algebraic/analytic interface, not a
nonvacuous physical `celiso` theorem.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.MeanCellAssembly

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose.SquareOrbit
open SquareIce.CelisoReversal.PhaseResponse
open TorusLimit

noncomputable section

local instance meanCellOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The physical potential-then-flux coordinate order on `Datum2`. -/
def datum4 : Fin 4 → Datum2 :=
  ![pair e0 0, pair e1 0, pair 0 e0, pair 0 e1]

@[simp] lemma datum4_zero : datum4 0 = pair e0 0 := rfl
@[simp] lemma datum4_one : datum4 1 = pair e1 0 := rfl
@[simp] lemma datum4_two : datum4 2 = pair 0 e0 := rfl
@[simp] lemma datum4_three : datum4 3 = pair 0 e1 := rfl

/-- The actual `4 × 4` matrix of the native four-representative mean response.
No finite-range surrogate or AE actual-band replacement is used. -/
noncomputable def orbitMeanCellMatrix4 {ι : Type*} (μ : Measure Environment)
    (B : ActualBandData ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => orbitMean μ B σ hN ν hν (datum4 i) (datum4 j)

/-- The manuscript's mean-cell diagonal form, in `(p,q)` block order. -/
noncomputable def celisoDiagonal4 (s d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![s * (1 + d / 2), 0, 0, 0],
    ![0, s * (1 + d / 2), 0, 0],
    ![0, 0, s⁻¹, 0],
    ![0, 0, 0, s⁻¹]]

/-- Symmetry of the assembled matrix follows entrywise from self-adjointness
of every literal coarse operator. -/
theorem orbitMeanCellMatrix4_isSymm {ι : Type*} (μ : Measure Environment)
    (B : ActualBandData ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    (orbitMeanCellMatrix4 μ B σ hN ν hν).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  exact orbitMean_symm B σ hN ν hν (datum4 j) (datum4 i)

/-- Full strong-band mean-cell assembly.  All four orbit-integrability
packages and all three law symmetries refer to the same `μ`, `B`, phase,
square and positive cell weight. -/
theorem orbitMeanCellMatrix4_celiso {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν)
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (hint : ∀ P Q : Datum2, OrbitYoungIntegrable μ B σ hN ν hν P Q) :
    0 ≤ orbitCelisoDefect (μ := μ) B σ hN ν hν ∧
    0 < qqOrbitMatrix (μ := μ) B σ hN ν hν 0 0 ∧
    ν ≤ orbitSbar (μ := μ) B σ hN ν hν ∧
    orbitMeanCellMatrix4 μ B σ hN ν hν =
      celisoDiagonal4 (orbitSbar (μ := μ) B σ hN ν hν)
        (orbitCelisoDefect (μ := μ) B σ hN ν hν) := by
  obtain ⟨hd, hs, hp, hq⟩ :=
    orbitCeliso_diagonal_normalization μ B σ hN ν hν hreflect htrans hint
  have hb := qqOrbitMatrix_pos μ B σ hN ν hν hint
  refine ⟨hd, hb, hs, ?_⟩
  have hp00 : orbitMean μ B σ hN ν hν (pair e0 0) (pair e0 0) =
      orbitSbar (μ := μ) B σ hN ν hν *
        (1 + orbitCelisoDefect (μ := μ) B σ hN ν hν / 2) := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hp
    simpa [ppOrbitMatrix] using h
  have hp01 : orbitMean μ B σ hN ν hν (pair e0 0) (pair e1 0) = 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hp
    simpa [ppOrbitMatrix] using h
  have hp10 : orbitMean μ B σ hN ν hν (pair e1 0) (pair e0 0) = 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) hp
    simpa [ppOrbitMatrix] using h
  have hp11 : orbitMean μ B σ hN ν hν (pair e1 0) (pair e1 0) =
      orbitSbar (μ := μ) B σ hN ν hν *
        (1 + orbitCelisoDefect (μ := μ) B σ hN ν hν / 2) := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hp
    simpa [ppOrbitMatrix] using h
  have hq00 : orbitMean μ B σ hN ν hν (pair 0 e0) (pair 0 e0) =
      (orbitSbar (μ := μ) B σ hN ν hν)⁻¹ := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hq
    simpa [qqOrbitMatrix] using h
  have hq01 : orbitMean μ B σ hN ν hν (pair 0 e0) (pair 0 e1) = 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hq
    simpa [qqOrbitMatrix] using h
  have hq10 : orbitMean μ B σ hN ν hν (pair 0 e1) (pair 0 e0) = 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) hq
    simpa [qqOrbitMatrix] using h
  have hq11 : orbitMean μ B σ hN ν hν (pair 0 e1) (pair 0 e1) =
      (orbitSbar (μ := μ) B σ hN ν hν)⁻¹ := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hq
    simpa [qqOrbitMatrix] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orbitMeanCellMatrix4, celisoDiagonal4,
      hp00, hp01, hp10, hp11, hq00, hq01, hq10, hq11,
      orbitMean_qp_reverse_eq_zero B hrev σ hN ν hν,
      orbitMean_pq_reverse_eq_zero B hrev σ hN ν hν]

/-- A nonempty index is incompatible with the literal all-environment strong
band.  This is an interface obstruction, not an assertion about AE bands. -/
theorem not_nonempty_actualBand_index {ι : Type*} (B : ActualBandData ι) :
    ¬ Nonempty ι := by
  rintro ⟨i⟩
  exact InfiniteComponentWitness.actualBandData_no_index B i

/-- Equivalent packaged emptiness of the strong marked index. -/
theorem actualBand_index_isEmpty {ι : Type*} (B : ActualBandData ι) :
    IsEmpty ι :=
  InfiniteComponentWitness.actualBandData_isEmpty B

/-- Every literal strong band is the zero stream, for every index type and
at every lattice point and environment.  Thus the strong all-environment
interface has no nontrivial physical member; this does not apply to the
zero-on-infinite AE band. -/
theorem actualBand_value_zero {ι : Type*} (B : ActualBandData ι)
    (x : Lattice) (ω : Environment) : B.value x ω = 0 := by
  have hc : B.components x ω = ∅ := by
    ext i
    exact (InfiniteComponentWitness.actualBandData_no_index B i).elim
  rw [B.value_eq_sum, hc]
  simp

private lemma actualBand_phaseCellFaceData_zero {ι : Type*}
    (B : ActualBandData ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (U : Rect) (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    phaseCellFaceData B σ U θ x ω = fun _ => 0 := by
  funext f
  change B.phaseValue σ _ ω = 0
  exact actualBand_value_zero B _ (translate _ ω)

private lemma actualBand_phaseBandCoarse_quadratic {ι : Type*}
    (B : ActualBandData ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (Q : Datum2) :
    inner ℝ Q (phaseBandCoarse B σ U ν hν θ x ω Q) =
      ν * ‖WithLp.fst Q‖ ^ 2 + ν⁻¹ * ‖WithLp.snd Q‖ ^ 2 := by
  have happ : phaseBandCoarse B σ U ν hν θ x ω Q =
      pair (ν • WithLp.fst Q) (ν⁻¹ • WithLp.snd Q) := by
    unfold phaseBandCoarse
    rw [actualBand_phaseCellFaceData_zero]
    exact CellIsotropy.grid_coarseOperator_zero U ν hν Q
  rw [happ]
  change inner ℝ (WithLp.fst Q) (ν • WithLp.fst Q) +
    inner ℝ (WithLp.snd Q) (ν⁻¹ • WithLp.snd Q) = _
  simp [real_inner_smul_right]

/-- The strong-band Young integrability packages are consequently automatic
on every finite environment measure.  They are retained explicitly in the
main assembly so that its analytic consumer interface remains visible. -/
theorem actualBand_orbitYoungIntegrable {ι : Type*}
    {μ : Measure Environment} [IsFiniteMeasure μ] (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    OrbitYoungIntegrable μ B σ hN ν hν P Q := by
  have hone (D : ActualBandData ι) :
      PhaseYoungIntegrable μ D σ hN ν hν P Q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro θ
      simp_rw [actualBand_phaseBandCoarse_quadratic]
      exact integrable_const _
    · intro θ
      simp_rw [actualBand_phaseBandCoarse_quadratic]
      exact integrable_const _
    · simp_rw [actualBand_phaseBandCoarse_quadratic]
      exact integrable_const _
    · simp_rw [actualBand_phaseBandCoarse_quadratic]
      exact integrable_const _
  exact ⟨hone B, hone (orbitReflected B σ), hone (orbitTransposed B σ),
    hone (orbitQuarterTurned B σ)⟩

end
end SquareIce.CelisoDuality.MeanCellAssembly
