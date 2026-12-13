import SquareIce.Components.CumulativeSameField
import SquareIce.Analysis.FiniteCell.CellGlobalAverage
import SquareIce.TorusLimit.RootedComponentVolumeFromRadius

set_option maxHeartbeats 800000

/-!
# Fixed-phase cumulative `celiso` evaluation

This module connects the fixed-phase cumulative mean-cell matrices to the
literal aligned-datum quadratic used by `hceliso`.  It proves the identity for
both raw and one-copy cumulative fields on their actual bounded augmented
carriers.  The scale is the inverse pure-flux coefficient and the defect is
`2*(pressure-1)`, exactly as in `CumulativeSameField`.

The proof first interchanges the full four-by-four cell quadratic with the
environment and finite-offset integrations, entry by entry.  It then evaluates
all sixteen entries at `(p,s•p)`, retaining the original stream operator,
constant datum, zero-boundary variation spaces, mass `ν`, and unit-norm datum.
For the normalized field, finite local range is proved from the active-band
radius bound on integer numerators and the rooted component-volume bound on
multiplicities.

This is a fixed-cutoff/fixed-phase normalization theorem.  It is not a
fair-phase cutoff-evolution theorem, a small-defect estimate, or the legacy
finite-range `NativeCelmass2DyadicResponse` application.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open RawCumulativeMeanCellDihedral CumulativeSameField
open SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open SquareIce.ComponentVolumeBridge
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.CelisoReflection SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AESaturatedSameField
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

open Classical

/-- Finite range is preserved by a finite sum of real observables. -/
theorem finite_range_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ n ∈ s, (Set.range (f n)).Finite) :
    (Set.range (fun a => ∑ n ∈ s, f n a)).Finite := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      apply (Set.finite_singleton (0 : ℝ)).subset
      rintro _ ⟨a, rfl⟩
      simp
  | @insert n t hnt ih =>
      have hfn : (Set.range (f n)).Finite := hf n (Finset.mem_insert_self n t)
      have hft : (Set.range (fun a => ∑ k ∈ t, f k a)).Finite := by
        apply ih
        intro k hk
        exact hf k (Finset.mem_insert_of_mem hk)
      apply (hfn.add hft).subset
      rintro _ ⟨a, rfl⟩
      simp only [Finset.sum_insert hnt]
      exact Set.add_mem_add ⟨a, rfl⟩ ⟨a, rfl⟩

/-- The raw cumulative fixed-phase observable has finite range at every face. -/
theorem finite_range_cumulativeRawPhaseObservable
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) :
    (Set.range (fun ω => cumulativeRawPhaseObservable D hfinite N σ x ω)).Finite := by
  change (Set.range (fun ω => cumulativeRawPhaseValue D hfinite N σ x ω)).Finite
  apply finite_range_finset_sum
  intro n _hn
  exact AEMeanCell.finite_range_phaseValue
    (AEActualBandData.dyadicBand D hfinite n) σ x

/-- The raw cumulative fixed-phase observable is measurable at every face. -/
theorem measurable_cumulativeRawPhaseObservable
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) :
    Measurable (fun ω => cumulativeRawPhaseObservable D hfinite N σ x ω) := by
  change Measurable (fun ω => cumulativeRawPhaseValue D hfinite N σ x ω)
  apply Finset.measurable_sum
  intro n _hn
  exact (AEActualBandData.dyadicBand D hfinite n).measurable_phaseValue σ x

/-- Integrability of every response-matrix entry for a locally finite-range
observable.  No scalarity or probabilistic symmetry is used. -/
theorem integrable_observableCoarse_entry_of_finite_range
    (H : FaceObservable) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (hrange : (Set.range (fun ω => cellFaceData U θ x (fun y => H y ω))).Finite)
    (hmeas : ∀ f : Rect.Face U, Measurable (fun ω =>
      H (cellAnchor U θ x + (((f.1.val : ℤ), (f.2.val : ℤ)))) ω))
    {μ : Measure Environment} [IsFiniteMeasure μ]
    (ν : ℝ) (hν : 0 < ν) (i j : Fin 2 ⊕ Fin 2) :
    Integrable (fun ω => inner ℝ (datum2Basis i)
      (observableCoarse H U ν hν θ x ω (datum2Basis j))) μ := by
  let F : FiniteRangeMap Environment (Rect.Face U → ℝ) :=
    { toFun := fun ω => cellFaceData U θ x (fun y => H y ω)
      measurable_toFun := by
        apply measurable_pi_lambda
        intro f
        exact hmeas f
      finite_range := hrange }
  have h := F.integrable_comp (μ := μ) (fun g =>
    coarseMatrix datum2Basis ν hν (Rect.streamOperator U g)
      (datumConstant U) (Rect.potZero U) (Rect.solZero U) i j)
  simpa only [F, coarseMatrix, observableCoarse] using h

/-- Every response-matrix entry of the raw cumulative field is integrable. -/
theorem integrable_cumulativeRaw_observableCoarse_entry
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (i j : Fin 2 ⊕ Fin 2) :
    Integrable (fun ω => inner ℝ (datum2Basis i)
      (observableCoarse (cumulativeRawPhaseObservable D hfinite Ncut σ)
        U ν hν θ x ω (datum2Basis j))) D.π := by
  apply integrable_observableCoarse_entry_of_finite_range
  · let y : Rect.Face U → Lattice := fun f =>
      cellAnchor U θ x + (((f.1.val : ℤ), (f.2.val : ℤ)))
    let t : Rect.Face U → Set ℝ := fun f => Set.range (fun ω =>
      cumulativeRawPhaseObservable D hfinite Ncut σ (y f) ω)
    apply (Set.Finite.pi (t := t) (fun f =>
      finite_range_cumulativeRawPhaseObservable D hfinite Ncut σ (y f))).subset
    rintro _ ⟨ω, rfl⟩
    intro f _hf
    exact ⟨ω, rfl⟩
  · intro f
    exact measurable_cumulativeRawPhaseObservable D hfinite Ncut σ _

/-- The centred response is the quadratic form of its mean response matrix.
The two integrations are justified entry by entry, including all mixed terms. -/
theorem centreResponse_eq_fixedPhaseMeanCellMatrix_quadratic
    (H : FaceObservable) {μ : Measure Environment} [IsFiniteMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hint : ∀ (θ : GridOffset (squareRect N hN)) (i j : Fin 2 ⊕ Fin 2),
      Integrable (fun ω => inner ℝ (datum2Basis i)
        (observableCoarse H (squareRect N hN) ν hν θ 0 ω (datum2Basis j))) μ)
    (Q : Datum2) :
    centreResponse μ H hN ν hν Q Q =
      ∑ i, ∑ j, (datum2Basis.repr Q) i *
        fixedPhaseMeanCellMatrix μ H hN ν hν i j * (datum2Basis.repr Q) j := by
  let U := squareRect N hN
  let _ : NeZero U.m := ⟨U.hm.ne'⟩
  let _ : NeZero U.n := ⟨U.hn.ne'⟩
  let _ : IsProbabilityMeasure (offsetLaw U) := by
    unfold offsetLaw
    infer_instance
  let z : Fin 2 ⊕ Fin 2 → ℝ := fun i => (datum2Basis.repr Q) i
  let A : GridOffset U → Environment → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    fun θ ω => coarseMatrix datum2Basis ν hν
      (Rect.streamOperator U (cellFaceData U θ 0 (fun y => H y ω)))
      (datumConstant U) (Rect.potZero U) (Rect.solZero U)
  have hquad (θ : GridOffset U) (ω : Environment) :
      inner ℝ Q (observableCoarse H U ν hν θ 0 ω Q) =
        z ⬝ᵥ (A θ ω).mulVec z := by
    change inner ℝ Q (coarseOperator ν hν
      (Rect.streamOperator U (cellFaceData U θ 0 (fun y => H y ω)))
      (datumConstant U) (Rect.potZero U) (Rect.solZero U) Q) = _
    rw [coarseMatrix_quadratic datum2Basis ν hν]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, z, A]
  have henv (θ : GridOffset U) :
      (∫ ω, inner ℝ Q (observableCoarse H U ν hν θ 0 ω Q) ∂μ) =
        z ⬝ᵥ (show Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ from
          fun i j => ∫ ω, A θ ω i j ∂μ).mulVec z := by
    simp_rw [hquad θ]
    exact integral_dotProduct_mulVec μ (A θ) z (hint θ)
  have houter := integral_congr_ae (μ := offsetLaw U) (ae_of_all (offsetLaw U) henv)
  unfold centreResponse
  rw [houter]
  rw [integral_dotProduct_mulVec (offsetLaw U)
    (fun θ => show Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ from
      fun i j => ∫ ω, A θ ω i j ∂μ) z]
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro j _hj
    rw [show fixedPhaseMeanCellMatrix μ H hN ν hν i j =
      ∫ θ, ∫ ω, A θ ω i j ∂μ ∂offsetLaw U by
      simp only [fixedPhaseMeanCellMatrix, nativeMeanCellBasis_eq_datum2Basis,
        centreResponse, A, coarseMatrix, observableCoarse, U]]
  · intro i j
    exact Integrable.of_finite

/-- Evaluation of a scalar four-block mean response on the aligned datum
`(p,s•p)`.  This is the exact `2*s+s*d/2` convention used by `hceliso`. -/
theorem fixedPhaseMeanCellMatrix_quadratic_pair_of_celiso
    (H : FaceObservable) {μ : Measure Environment} [IsFiniteMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hint : ∀ (θ : GridOffset (squareRect N hN)) (i j : Fin 2 ⊕ Fin 2),
      Integrable (fun ω => inner ℝ (datum2Basis i)
        (observableCoarse H (squareRect N hN) ν hν θ 0 ω (datum2Basis j))) μ)
    {s d : ℝ} (hs : 0 < s)
    (hM : fixedPhaseMeanCellMatrix μ H hN ν hν = fixedBandCelisoDiagonal s d)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    centreResponse μ H hN ν hν (FiniteCell.pair p (s • p))
      (FiniteCell.pair p (s • p)) = 2 * s + s * d / 2 := by
  have hquad := centreResponse_eq_fixedPhaseMeanCellMatrix_quadratic
    H hN ν hν hint (FiniteCell.pair p (s • p))
  rw [hM] at hquad
  have hz_inl (k : Fin 2) :
      (datum2Basis.repr (FiniteCell.pair p (s • p))) (Sum.inl k) = p.ofLp k := by
    have h := datumCoordinates_pair_inl p (s • p) k
    simpa only [datumCoordinates, Equiv.symm_apply_apply] using h
  have hz_inr (k : Fin 2) :
      (datum2Basis.repr (FiniteCell.pair p (s • p))) (Sum.inr k) = s * p.ofLp k := by
    have h := datumCoordinates_pair_inr p (s • p) k
    simpa only [datumCoordinates, Equiv.symm_apply_apply, PiLp.smul_apply,
      smul_eq_mul] using h
  have hnorm : (∑ k : Fin 2, p.ofLp k ^ 2) = 1 := by
    calc
      (∑ k : Fin 2, p.ofLp k ^ 2) = ‖p‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
          star_trivial]
        apply Finset.sum_congr rfl
        intro k _hk
        ring
      _ = 1 := hp
  simp only [fixedBandCelisoDiagonal, hz_inl, hz_inr,
    Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
    smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add] at hquad
  norm_num at hquad
  rw [hquad]
  have hss : s⁻¹ * s ^ 2 = s := by field_simp
  calc
    _ = (s * (1 + d / 2)) * (∑ k : Fin 2, p.ofLp k ^ 2) +
        s⁻¹ * s ^ 2 * (∑ k : Fin 2, p.ofLp k ^ 2) := by
      rw [Fin.sum_univ_two]
      ring
    _ = (s * (1 + d / 2) + s) * (∑ k : Fin 2, p.ofLp k ^ 2) := by
      rw [hss]
      ring
    _ = 2 * s + s * d / 2 := by rw [hnorm]; ring

/-- On an active band, the signed integer numerator has the explicit
same-scale geometric bound. -/
theorem abs_saturatedSummand_le_two_mul_abs_scale_of_isActiveAt
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (i : ι) (x : Lattice) (ω : Environment) (hi : B.IsActiveAt i x ω) :
    |AEActualBandData.saturatedSummand ⟨B.seed i, B.oddSeed i⟩ x ω| ≤
      2 * |B.scale| := by
  obtain ⟨hC, _hp, _hl, hu⟩ := hi
  have hs : |(oddSpin (normalizedHeight ω) (B.seed i) : ℝ)| = 1 := by
    rcases oddSpin_eq_or (normalizedHeight ω) (B.seed i) with hs | hs <;>
      simp [hs]
  calc
    |AEActualBandData.saturatedSummand ⟨B.seed i, B.oddSeed i⟩ x ω| =
        |(componentPotential (normalizedHeight ω) (B.seed i) hC x : ℝ)| := by
      unfold AEActualBandData.saturatedSummand
      rw [abs_mul, hs, one_mul, componentPotentialOrZero_of_finite hC]
    _ ≤ dualRadius (normalizedHeight ω) (B.seed i) hC :=
      abs_componentPotential_le_dualRadius _ _ _ _
    _ ≤ 2 * |B.scale| := hu.trans (by linarith [le_abs_self B.scale])

/-- Every conditional normalized summand has finite range.  The denominator
is bounded by the active component's volume and the numerator by its radius. -/
theorem finite_range_if_normalizedSummand_isActiveAt
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (i : ι) (x : Lattice) :
    (Set.range (fun ω => if B.IsActiveAt i x ω then
      normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω else 0)).Finite := by
  let Kz : ℕ := ⌈2 * |B.scale|⌉₊
  let n : ℕ := ⌈2 * B.scale - 1⌉₊
  let Km : ℕ := (2 * n + 1) ^ 2
  let ratios : Set ℝ := (fun zm : ℤ × ℕ => (zm.2 : ℝ)⁻¹ * (zm.1 : ℝ)) ''
    ((Set.Icc (-(Kz : ℤ)) (Kz : ℤ)) ×ˢ (Set.Icc 1 Km))
  have hfin : ratios.Finite := by
    exact ((Set.finite_Icc (-(Kz : ℤ)) (Kz : ℤ)).prod
      (Set.finite_Icc 1 Km)).image _
  apply (hfin.insert 0).subset
  rintro _ ⟨ω, rfl⟩
  by_cases hi : B.IsActiveAt i x ω
  · simp only [hi, if_true]
    have hraw := abs_saturatedSummand_le_two_mul_abs_scale_of_isActiveAt B i x ω hi
    obtain ⟨hC, _hp, _hl, hu⟩ := hi
    let z : ℤ := oddSpin (normalizedHeight ω) (B.seed i) *
      componentPotentialOrZero (normalizedHeight ω) (B.seed i) x
    let m : ℕ := componentMultiplicity (normalizedHeight ω) (B.seed i)
    apply Set.mem_insert_iff.mpr
    right
    refine ⟨(z, m), ?_, ?_⟩
    · apply Set.mem_prod.mpr
      constructor
      · rw [Set.mem_Icc]
        have hzR : |(z : ℝ)| ≤ (Kz : ℝ) := by
          have hzval : (z : ℝ) =
              AEActualBandData.saturatedSummand ⟨B.seed i, B.oddSeed i⟩ x ω := by
            simp only [z, AEActualBandData.saturatedSummand, Int.cast_mul]
          rw [hzval]
          exact hraw.trans (Nat.le_ceil _)
        have hz : |z| ≤ (Kz : ℤ) := by
          rw [← Int.cast_abs] at hzR
          exact_mod_cast hzR
        rw [abs_le] at hz
        exact ⟨hz.1, hz.2⟩
      · rw [Set.mem_Icc]
        have hr : dualRadius (normalizedHeight ω) (B.seed i) hC ≤
            (n : ℝ) + 1 := by
          have hn : 2 * B.scale - 1 ≤ (n : ℝ) := Nat.le_ceil _
          linarith
        have hm := ncard_complementComponent_le_box_of_dualRadius_le
          (B.oddSeed i) hC hr
        exact ⟨componentMultiplicity_pos hC, by
          simpa only [m, Km, componentMultiplicity] using hm⟩
    · simp only [normalizedSummand, m, z, Int.cast_mul,
        AEActualBandData.saturatedSummand]
  · simp only [hi, if_false, Set.mem_insert_iff, true_or]

/-- The one-copy actual band has finite range at every fixed face. -/
theorem finite_range_normalizedValue
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι) (x : Lattice) :
    (Set.range (fun ω => AEActualBandData.normalizedValue B x ω)).Finite := by
  simp_rw [AEActualBandData.normalizedValue_eq_sum_seedBoxCandidates]
  apply finite_range_finset_sum
  intro i _hi
  exact finite_range_if_normalizedSummand_isActiveAt B i x

/-- The one-copy fixed-phase band has finite range at every face. -/
theorem finite_range_normalizedPhaseValue
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (σ : Phase) (x : Lattice) :
    (Set.range (fun ω => normalizedPhaseValue B σ x ω)).Finite := by
  apply (finite_range_normalizedValue B (x - phaseAnchor σ)).subset
  rintro _ ⟨ω, rfl⟩
  exact ⟨translate (phaseAnchor σ) ω, rfl⟩

/-- The normalized cumulative fixed-phase observable has finite range. -/
theorem finite_range_cumulativeNormalizedPhaseObservable
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) :
    (Set.range (fun ω =>
      cumulativeNormalizedPhaseObservable D hfinite N σ x ω)).Finite := by
  change (Set.range (fun ω => cumulativeNormalizedPhaseValue D hfinite N σ x ω)).Finite
  apply finite_range_finset_sum
  intro n _hn
  exact finite_range_normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x

/-- The normalized cumulative fixed-phase observable is measurable. -/
theorem measurable_cumulativeNormalizedPhaseObservable
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) :
    Measurable (fun ω => cumulativeNormalizedPhaseObservable D hfinite N σ x ω) := by
  change Measurable (fun ω => cumulativeNormalizedPhaseValue D hfinite N σ x ω)
  apply Finset.measurable_sum
  intro n _hn
  exact measurable_normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x

/-- Every response-matrix entry of the normalized cumulative field is
integrable, with the active-band volume bound supplying finite local range. -/
theorem integrable_cumulativeNormalized_observableCoarse_entry
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (i j : Fin 2 ⊕ Fin 2) :
    Integrable (fun ω => inner ℝ (datum2Basis i)
      (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite Ncut σ)
        U ν hν θ x ω (datum2Basis j))) D.π := by
  apply integrable_observableCoarse_entry_of_finite_range
  · let y : Rect.Face U → Lattice := fun f =>
      cellAnchor U θ x + (((f.1.val : ℤ), (f.2.val : ℤ)))
    let t : Rect.Face U → Set ℝ := fun f => Set.range (fun ω =>
      cumulativeNormalizedPhaseObservable D hfinite Ncut σ (y f) ω)
    apply (Set.Finite.pi (t := t) (fun f =>
      finite_range_cumulativeNormalizedPhaseObservable
        D hfinite Ncut σ (y f))).subset
    rintro _ ⟨ω, rfl⟩
    intro f _hf
    exact ⟨ω, rfl⟩
  · intro f
    exact measurable_cumulativeNormalizedPhaseObservable D hfinite Ncut σ _

/-- Joint environment/offset form of the aligned-datum evaluation on any
bounded phase section satisfying the same mean-cell matrix identity. -/
theorem joint_fixedPhaseCellCoarse_pair_of_celiso
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    {μ : Measure Environment} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hint : ∀ (θ : GridOffset (squareRect N hN)) (i j : Fin 2 ⊕ Fin 2),
      Integrable (fun ω => inner ℝ (datum2Basis i)
        (observableCoarse (fixedPhaseObservable G σ) (squareRect N hN)
          ν hν θ 0 ω (datum2Basis j))) μ)
    {s d : ℝ} (hs : 0 < s)
    (hM : fixedPhaseMeanCellMatrix μ (fixedPhaseObservable G σ) hN ν hν =
      fixedBandCelisoDiagonal s d)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    (∫ a : Environment × GridOffset (squareRect N hN),
      inner ℝ (FiniteCell.pair p (s • p))
        (CelisoDuality.cellCoarse (squareRect N hN)
          (fixedPhaseCellFaceData G σ (squareRect N hN) a 0) ν hν
          (FiniteCell.pair p (s • p))) ∂μ.prod (offsetLaw (squareRect N hN))) =
      2 * s + s * d / 2 := by
  rw [← centreResponse_fixedPhase_eq_joint G σ hN ν hν]
  exact fixedPhaseMeanCellMatrix_quadratic_pair_of_celiso
    (fixedPhaseObservable G σ) hN ν hν hint hs hM p hp

/-- The literal raw cumulative fixed-phase `hceliso` identity.  Its scale and
defect are taken from the actual raw cumulative mean-cell matrix. -/
theorem cumulativeRaw_hceliso_fixedPhase
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let M := cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν
    let s := meanCellInverseFlux M
    let d := meanCellDefect M
    (∫ a : Environment × GridOffset (squareRect Ncell hNcell),
      inner ℝ (FiniteCell.pair p (s • p))
        (coarseOperator ν hν (Rect.streamOperator (squareRect Ncell hNcell)
          (fixedPhaseCellFaceData (cumulativeRawAugmentedFaceField D hfinite Ncut)
            σ (squareRect Ncell hNcell) a 0))
          (datumConstant (squareRect Ncell hNcell))
          (Rect.potZero (squareRect Ncell hNcell)) (Rect.solZero (squareRect Ncell hNcell))
          (FiniteCell.pair p (s • p)))
        ∂jointLaw D (squareRect Ncell hNcell)) =
      2 * s + s * d / 2 := by
  dsimp only
  let M := cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν
  let s := meanCellInverseFlux M
  let d := meanCellDefect M
  obtain ⟨hd, hb, hνs, hM⟩ := cumulativeRawMeanCellMatrix_celiso_fixedPhase
    D hfinite hreflect htrans hrev Ncut σ hNcell ν hν
  have hs : 0 < s := hν.trans_le hνs
  apply joint_fixedPhaseCellCoarse_pair_of_celiso
      (cumulativeRawAugmentedFaceField D hfinite Ncut) σ hNcell ν hν
  · intro θ i j
    exact integrable_cumulativeRaw_observableCoarse_entry
      D hfinite Ncut σ (squareRect Ncell hNcell) θ 0 ν hν i j
  · exact hs
  · exact hM
  · exact hp

/-- The literal normalized cumulative fixed-phase `hceliso` identity.  The
scale and defect are those of the actual one-copy cumulative mean-cell matrix,
on the same native augmented field used by the cutoff dictionary. -/
theorem cumulativeNormalized_hceliso_fixedPhase
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let M := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
    let s := meanCellInverseFlux M
    let d := meanCellDefect M
    (∫ a : Environment × GridOffset (squareRect Ncell hNcell),
      inner ℝ (FiniteCell.pair p (s • p))
        (coarseOperator ν hν (Rect.streamOperator (squareRect Ncell hNcell)
          (fixedPhaseCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
            σ (squareRect Ncell hNcell) a 0))
          (datumConstant (squareRect Ncell hNcell))
          (Rect.potZero (squareRect Ncell hNcell)) (Rect.solZero (squareRect Ncell hNcell))
          (FiniteCell.pair p (s • p)))
        ∂jointLaw D (squareRect Ncell hNcell)) =
      2 * s + s * d / 2 := by
  dsimp only
  let M := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
  let s := meanCellInverseFlux M
  let d := meanCellDefect M
  obtain ⟨hd, hb, hνs, hM⟩ := cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
    D hfinite hreflect htrans hrev Ncut σ hNcell ν hν
  have hs : 0 < s := hν.trans_le hνs
  apply joint_fixedPhaseCellCoarse_pair_of_celiso
      (cumulativeAugmentedFaceField D hfinite Ncut) σ hNcell ν hν
  · intro θ i j
    exact integrable_cumulativeNormalized_observableCoarse_entry
      D hfinite Ncut σ (squareRect Ncell hNcell) θ 0 ν hν i j
  · exact hs
  · exact hM
  · exact hp

end
end SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
