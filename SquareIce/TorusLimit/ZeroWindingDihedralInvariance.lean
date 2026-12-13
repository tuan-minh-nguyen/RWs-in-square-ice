import SquareIce.Components.CellSymmetry.ActualCelisoSymmetry

/-!
# Transposition invariance of the zero-winding square-ice cluster laws

The unconditioned torus laws and the zero-winding torus laws are different.
`SquareIce.TorusLimit.Symmetry` proves transposition invariance only for the
former, while `ZeroWindingWeakLimit` proves translation and reversal for the
latter.  This module fills the missing transposition step for the actual
zero-winding sector, passes it to full-plane weak cluster points, and records
the resulting normalized-height gradient covariance identities.

The full DKKLM Gibbs/DLR property, uniqueness of the infinite-volume limit,
and the complete cell matrix law are not asserted.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Transposition exchanges the two conditions defining the zero-winding
sector.  Unlike the merely balanced sector, it is therefore closed under the
literal torus transposition. -/
lemma zeroWinding_transpose {n : ℕ} [NeZero n] (ω : IceEnvironment n)
    (hω : ZeroWinding ω) : ZeroWinding (transpose ω) := by
  exact ⟨hω.2, hω.1⟩

/-- Transposition as an involutive equivalence of the zero-winding sector. -/
def zeroWindingTransposeEquiv (n : ℕ) [NeZero n] :
    ZeroWindingEnvironment n ≃ ZeroWindingEnvironment n where
  toFun ω := ⟨transpose ω.1, zeroWinding_transpose ω.1 ω.2⟩
  invFun ω := ⟨transpose ω.1, zeroWinding_transpose ω.1 ω.2⟩
  left_inv ω := by
    apply Subtype.ext
    exact (transposeEquiv n).left_inv ω.1
  right_inv ω := by
    apply Subtype.ext
    exact (transposeEquiv n).left_inv ω.1

/-- The normalized uniform law on zero-winding configurations is transpose
invariant at every fixed torus size. -/
lemma zeroWindingMeasure_transpose (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    Measure.map (zeroWindingTransposeEquiv n) (zeroWindingMeasure n) =
      zeroWindingMeasure n := by
  exact uniformPmfMeasure_map_equiv (zeroWindingTransposeEquiv n)

@[simp] lemma periodicLift_zeroWindingTransposeEquiv {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) :
    periodicLift (zeroWindingTransposeEquiv n ω).1 =
      transposeEnvironment (periodicLift ω.1) := by
  exact periodicLift_transpose ω.1

/-- Transposition invariance of the zero-winding law after its literal
periodic lift to full-plane cylinder space. -/
lemma zeroWindingFiniteVolumeMeasure_transpose (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    Measure.map transposeEnvironment (zeroWindingFiniteVolumeMeasure n) =
      zeroWindingFiniteVolumeMeasure n := by
  unfold zeroWindingFiniteVolumeMeasure
  rw [Measure.map_map measurable_transposeEnvironment
    (measurable_zeroWindingLift n)]
  simp only [Function.comp_def]
  simp_rw [← periodicLift_zeroWindingTransposeEquiv]
  calc
    Measure.map (fun ω : ZeroWindingEnvironment n =>
        periodicLift (zeroWindingTransposeEquiv n ω).1)
        (zeroWindingMeasure n) =
      Measure.map (fun ω : ZeroWindingEnvironment n => periodicLift ω.1)
        (Measure.map (zeroWindingTransposeEquiv n) (zeroWindingMeasure n)) := by
      rw [Measure.map_map (measurable_zeroWindingLift n) Measurable.of_discrete]
      rfl
    _ = _ := by rw [zeroWindingMeasure_transpose]

lemma measurePreserving_transpose_zeroWindingFiniteVolume (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    MeasurePreserving transposeEnvironment (zeroWindingFiniteVolumeMeasure n)
      (zeroWindingFiniteVolumeMeasure n) := by
  exact ⟨measurable_transposeEnvironment, zeroWindingFiniteVolumeMeasure_transpose n⟩

lemma measurePreserving_translate_zeroWindingFiniteVolume (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (z : Lattice) :
    MeasurePreserving (translate z) (zeroWindingFiniteVolumeMeasure n)
      (zeroWindingFiniteVolumeMeasure n) := by
  exact ⟨InfiniteVolume.measurable_translate z,
    zeroWindingFiniteVolumeMeasure_translate n z⟩

@[simp] lemma zeroWindingProbability_map_transpose (k : ℕ) :
    (zeroWindingProbability k).map
      continuous_transposeEnvironment.measurable.aemeasurable =
      zeroWindingProbability k := by
  apply ProbabilityMeasure.toMeasure_injective
  exact zeroWindingFiniteVolumeMeasure_transpose (2 * (k + 1))

/-- Transposition invariance passes from each finite zero-winding law to every
weak cluster point of the positive-even zero-winding torus sequence. -/
theorem measurePreserving_transpose_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π)) :
    MeasurePreserving transposeEnvironment (π : Measure Environment)
      (π : Measure Environment) := by
  refine ⟨measurable_transposeEnvironment, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (zeroWindingProbability ∘ φ) π hlim continuous_transposeEnvironment
  have hm' : Tendsto (zeroWindingProbability ∘ φ) atTop
      (𝓝 (π.map continuous_transposeEnvironment.measurable.aemeasurable)) := by
    simpa only [Function.comp_def, zeroWindingProbability_map_transpose] using hm
  have heq := tendsto_nhds_unique hm' hlim
  exact congrArg ProbabilityMeasure.toMeasure heq

/-- A realized stationary zero-winding cluster law with both global arrow
reversal and diagonal lattice-transposition invariance. -/
theorem exists_stationary_reversal_transpose_invariant_zeroWinding_cluster :
    ∃ D : StationaryModel, ∃ π : ProbabilityMeasure Environment, ∃ φ : ℕ → ℕ,
      D.π = (π : Measure Environment) ∧ StrictMono φ ∧
      Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π) ∧
      MeasurePreserving SquareIce.reverse D.π D.π ∧
      MeasurePreserving transposeEnvironment D.π D.π := by
  obtain ⟨π, φ, hφ, hlim⟩ := exists_zeroWinding_cluster
  let D := stationaryModelOfZeroWindingCluster π φ hlim
  refine ⟨D, π, φ, rfl, hφ, hlim, ?_, ?_⟩
  · exact measurePreserving_reverse_of_zeroWinding_cluster hlim
  · exact measurePreserving_transpose_of_zeroWinding_cluster hlim

/-- Exact transpose covariance of the literal normalized-height forward
 gradients on every finite zero-winding torus. -/
theorem heightGradientProductMoment_zeroWindingFiniteVolume_transpose
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (i j : InfiniteVolume.Axis) (x y : Lattice) :
    CelisoSymmetry.heightGradientProductMoment
        (zeroWindingFiniteVolumeMeasure n) i j x y =
      CelisoSymmetry.heightGradientProductMoment
        (zeroWindingFiniteVolumeMeasure n) (axisSwap i) (axisSwap j)
        (swapPoint x) (swapPoint y) := by
  exact CelisoSymmetry.heightGradientProductMoment_transpose
    (measurePreserving_transpose_zeroWindingFiniteVolume n) i j x y

/-- Exact transpose covariance at every full-plane zero-winding weak cluster
point; this is an infinite-volume law statement, not a finite truncation. -/
theorem heightGradientProductMoment_zeroWinding_cluster_transpose
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (i j : InfiniteVolume.Axis) (x y : Lattice) :
    CelisoSymmetry.heightGradientProductMoment (π : Measure Environment) i j x y =
      CelisoSymmetry.heightGradientProductMoment (π : Measure Environment)
        (axisSwap i) (axisSwap j) (swapPoint x) (swapPoint y) := by
  exact CelisoSymmetry.heightGradientProductMoment_transpose
    (measurePreserving_transpose_of_zeroWinding_cluster hlim) i j x y

/-- The two diagonal one-point normalized-height gradient energies agree on
each finite zero-winding torus, using both transposition and translation. -/
theorem integral_heightGradient_sq_isotropic_zeroWindingFiniteVolume
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)] (x : Lattice) :
    (∫ ω, (CelisoSymmetry.heightGradient 0 x ω) ^ 2
        ∂zeroWindingFiniteVolumeMeasure n) =
      ∫ ω, (CelisoSymmetry.heightGradient 1 x ω) ^ 2
        ∂zeroWindingFiniteVolumeMeasure n := by
  exact CelisoSymmetry.integral_heightGradient_sq_isotropic
    (measurePreserving_transpose_zeroWindingFiniteVolume n)
    (measurePreserving_translate_zeroWindingFiniteVolume n) x

/-- The same exact diagonal identity holds at every full-plane zero-winding
weak cluster point.  No Gibbs uniqueness or mixed-entry cancellation is
needed or claimed. -/
theorem integral_heightGradient_sq_isotropic_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π)) (x : Lattice) :
    (∫ ω, (CelisoSymmetry.heightGradient 0 x ω) ^ 2
        ∂(π : Measure Environment)) =
      ∫ ω, (CelisoSymmetry.heightGradient 1 x ω) ^ 2
        ∂(π : Measure Environment) := by
  exact CelisoSymmetry.integral_heightGradient_sq_isotropic
    (measurePreserving_transpose_of_zeroWinding_cluster hlim)
    (measurePreserving_translate_of_zeroWinding_cluster hlim) x

end
end SquareIce.TorusLimit
