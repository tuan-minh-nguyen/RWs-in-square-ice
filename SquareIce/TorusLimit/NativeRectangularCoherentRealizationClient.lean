import SquareIce.TorusLimit.NativeRectangularCoherentRealization

set_option autoImplicit false

/-!
# Actual normalized clients of the coherent rectangular realization

The first client evaluates the new common-law logarithmic estimate at the
nonzero antipodal displacement, where the regularized logarithm is `log 3`.
The second uses the same constructed E1 law and one radius-derived finiteness
field in the literal cumulative raw and normalized cell matrices at cutoff
one, on a two-by-two square with unit mass.  It checks simultaneous AE
finiteness, exact scalar four-block symmetry, strict pure-flux coercivity,
unit-mass lower bounds and reversal cancellation of mixed entries.

These remain conditional clients of the supplied rectangular, slice, mixing,
winding and radius statistics.  No finite-orbit model is substituted for the
intended plane law, and no changing-cell decay or QIP statement follows.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeRectangularCoherentRealization.Client

open InfiniteVolume EnvironmentCompact TorusLimit FlatStar
open SquareIce.ComponentBandBridge
open OrderedBalancedSliceEstimate
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral
open SquareIce.CelisoReflection GridTranspose
open SquareIce.CelisoTranspose.DihedralObservable
open SquareIce.CelisoDuality.AEFourfoldMeanCell
open InfiniteVolume.PhaseAugmented

noncomputable section

/-- Nonzero same-law height client.  The bounds concern the centered height
increment `(1,1) - (0,0)` on the plane law returned by the new construction. -/
theorem antipodal_log_three_client
    (H : RectangularTorusLimitInput)
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j))
    {p : ℝ}
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmix : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k) atTop (𝓝 0))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ E : E1.BalancedPlaneLimit, E.law = H.law ∧
      Tendsto balancedProbability atTop (𝓝 E.law) ∧
      Tendsto zeroWindingProbability atTop (𝓝 E.law) ∧
      ∃ K : ℝ, 0 < K ∧
        K⁻¹ * Real.log 3 ≤ centeredHeightSecondMoment E.model.π (1, 1) 0 ∧
        centeredHeightSecondMoment E.model.π (1, 1) 0 ≤ K * Real.log 3 := by
  obtain ⟨E, hlaw, hbal, hzero, K, hK, hvar⟩ :=
    exists_coherentPlane_with_bothWinding_and_log
      H S hε0 hε1 hsub hcond hp hp0 hmix hinput
  have hdist : logL1Distance (1, 1) 0 = Real.log 3 := by
    norm_num [logL1Distance, l1Distance]
  refine ⟨E, hlaw, hbal, hzero, K, hK, ?_⟩
  simpa only [hdist] using hvar (1, 1) 0

/-- Positive-cutoff normalized cumulative statistics on the same realization.
All clauses use the single proof term obtained from the supplied one-seed
radius tail.  The mixed entry tested is genuinely off-axis (`0,1`). -/
theorem cutoffOne_twoByTwo_cumulative_client
    (H : RectangularTorusLimitInput)
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j))
    {p : ℝ}
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmix : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k) atTop (𝓝 0))
    (seed₀ : Lattice) (hseed₀ : OddFace seed₀) (C β : ℝ) (hβ : 0 < β)
    (htail : ∀ L : ℝ, 64 ≤ L →
      (coherentPlane H S hε0 hε1 hsub hcond).model.π
        (componentRadiusTail seed₀ L) ≤ ENNReal.ofReal (C * L ^ (-β)))
    (σ : Phase) :
    let E := coherentPlane H S hε0 hε1 hsub hcond
    let hfinite := singleTailFiniteComponents E seed₀ hseed₀ C β hβ htail
    let hNcell : 0 < 2 := by norm_num
    let hν : 0 < (1 : ℝ) := by norm_num
    let R := cumulativeRawOrbitMeanCellMatrix E.model hfinite 1 σ hNcell 1 hν
    let K := cumulativeNormalizedOrbitMeanCellMatrix E.model hfinite 1 σ hNcell 1 hν
    Tendsto balancedProbability atTop (𝓝 E.law) ∧
    Tendsto zeroWindingProbability atTop (𝓝 E.law) ∧
    (∀ᵐ ω ∂E.model.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
    R = scalarMeanCellFourBlock (R (Sum.inl 0) (Sum.inl 0))
      (R (Sum.inr 0) (Sum.inr 0)) ∧
    K = scalarMeanCellFourBlock (K (Sum.inl 0) (Sum.inl 0))
      (K (Sum.inr 0) (Sum.inr 0)) ∧
    0 < meanCellQQ00 R ∧ 0 < meanCellQQ00 K ∧
    1 ≤ meanCellInverseFlux R ∧ 1 ≤ meanCellInverseFlux K ∧
    cumulativeRawMeanCellMatrix E.model hfinite 1 σ hNcell 1 hν
      (Sum.inl 0) (Sum.inr 1) = 0 ∧
    cumulativeNormalizedMeanCellMatrix E.model hfinite 1 σ hNcell 1 hν
      (Sum.inl 0) (Sum.inr 1) = 0 := by
  dsimp only
  refine ⟨
    coherentPlane_balanced_tendsto H S hε0 hε1 hsub hcond,
    coherentPlane_zeroWinding_tendsto H S hε0 hε1 hsub hcond hp hp0 hmix,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ae_allOddFacesFinite_of_single_dkklmRadiusTail
      (coherentPlane H S hε0 hε1 hsub hcond).model seed₀ hseed₀ C β hβ htail
  · exact cumulativeRawOrbitMeanCellMatrix_eq_scalarFourBlock
      (coherentPlane H S hε0 hε1 hsub hcond).model
      (singleTailFiniteComponents (coherentPlane H S hε0 hε1 hsub hcond)
        seed₀ hseed₀ C β hβ htail)
      (coherentPlane H S hε0 hε1 hsub hcond).measurePreserving_reflect
      (coherentPlane H S hε0 hε1 hsub hcond).measurePreserving_transpose
      (coherentPlane H S hε0 hε1 hsub hcond).measurePreserving_reverse
      1 σ (by norm_num) 1 (by norm_num)
  · exact cumulativeNormalizedOrbitMeanCellMatrix_eq_scalarFourBlock
      (coherentPlane H S hε0 hε1 hsub hcond).model
      (singleTailFiniteComponents (coherentPlane H S hε0 hε1 hsub hcond)
        seed₀ hseed₀ C β hβ htail)
      (coherentPlane H S hε0 hε1 hsub hcond).measurePreserving_reflect
      (coherentPlane H S hε0 hε1 hsub hcond).measurePreserving_transpose
      (coherentPlane H S hε0 hε1 hsub hcond).measurePreserving_reverse
      1 σ (by norm_num) 1 (by norm_num)
  · exact cumulativeRawOrbitMeanCellMatrix_qq00_pos
      (coherentPlane H S hε0 hε1 hsub hcond).model
      (singleTailFiniteComponents (coherentPlane H S hε0 hε1 hsub hcond)
        seed₀ hseed₀ C β hβ htail) 1 σ (by norm_num) 1 (by norm_num)
  · exact cumulativeNormalizedOrbitMeanCellMatrix_qq00_pos
      (coherentPlane H S hε0 hε1 hsub hcond).model
      (singleTailFiniteComponents (coherentPlane H S hε0 hε1 hsub hcond)
        seed₀ hseed₀ C β hβ htail) 1 σ (by norm_num) 1 (by norm_num)
  · exact nu_le_cumulativeRawOrbitMeanCell_inverseFlux
      (coherentPlane H S hε0 hε1 hsub hcond).model
      (singleTailFiniteComponents (coherentPlane H S hε0 hε1 hsub hcond)
        seed₀ hseed₀ C β hβ htail) 1 σ (by norm_num) 1 (by norm_num)
  · exact nu_le_cumulativeNormalizedOrbitMeanCell_inverseFlux
      (coherentPlane H S hε0 hε1 hsub hcond).model
      (singleTailFiniteComponents (coherentPlane H S hε0 hε1 hsub hcond)
        seed₀ hseed₀ C β hβ htail) 1 σ (by norm_num) 1 (by norm_num)
  · exact cumulativeRawMeanCellMatrix_pq_reverse_eq_zero
      (coherentPlane H S hε0 hε1 hsub hcond).model
      (singleTailFiniteComponents (coherentPlane H S hε0 hε1 hsub hcond)
        seed₀ hseed₀ C β hβ htail)
      (coherentPlane H S hε0 hε1 hsub hcond).measurePreserving_reverse
      1 σ (by norm_num) 1 (by norm_num) 0 1
  · exact cumulativeNormalizedMeanCellMatrix_pq_reverse_eq_zero
      (coherentPlane H S hε0 hε1 hsub hcond).model
      (singleTailFiniteComponents (coherentPlane H S hε0 hε1 hsub hcond)
        seed₀ hseed₀ C β hβ htail)
      (coherentPlane H S hε0 hε1 hsub hcond).measurePreserving_reverse
      1 σ (by norm_num) 1 (by norm_num) 0 1

end

end SquareIce.TorusLimit.NativeRectangularCoherentRealization.Client
