import SquareIce.Analysis.GeneralHerglotz
import SquareIce.Analysis.B2A2MassZeroSpectralStrong

set_option warningAsError true
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace Filter
open Classical

namespace SquareIce.MassiveMultiplier.MassZeroGlobalStrong

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.Analysis.Herglotz
open SquareIce.MassiveMultiplier.MassZeroSpectralStrong
open SquareIce.MassiveMultiplier.StreamGradientAssembly

noncomputable section

/-- Every observable on the actual augmented action has a scalar spectral
measure, without a finite-covariance-support hypothesis. -/
theorem exists_spectralMeasure_innerCovariance_general (D : StationaryModel)
    (V : phaseH D) :
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      ∀ z : Lattice, (∫ x, character z x ∂ν) =
        ⟪V, translateLp D 2 z V⟫_ℂ := by
  obtain ⟨ν, hfinite, hmom⟩ := exists_spectralMeasure_of_positiveDefinite
    (innerCovariance D V) (positiveCovariance_innerCovariance D V)
    (innerCovariance_neg D V)
  refine ⟨ν, hfinite, fun z => ?_⟩
  rw [character, hmom (latticeFrequency z)]
  simp only [innerCovariance, frequencyLattice_latticeFrequency]

/-- The chosen spectral measure depends only on the model and observable. -/
def vectorSpectralMeasure (D : StationaryModel) (V : phaseH D) : Measure Torus :=
  Classical.choose (exists_spectralMeasure_innerCovariance_general D V)

instance isFiniteMeasure_vectorSpectralMeasure (D : StationaryModel)
    (V : phaseH D) : IsFiniteMeasure (vectorSpectralMeasure D V) :=
  (Classical.choose_spec (exists_spectralMeasure_innerCovariance_general D V)).1

lemma vectorSpectralMeasure_moments (D : StationaryModel) (V : phaseH D)
    (z : Lattice) :
    (∫ x, character z x ∂vectorSpectralMeasure D V) =
      ⟪V, translateLp D 2 z V⟫_ℂ :=
  (Classical.choose_spec (exists_spectralMeasure_innerCovariance_general D V)).2 z

/-- Pointwise southwest strong limit with a common mass sequence and exact
physical covariance for every vector. -/
def massZeroSouthwestPointwise (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) : phaseH D → phaseH D :=
  fun V => massZeroSouthwestStrongLimit D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ

/-- Strong convergence at every vector, formulated in the product topology
needed by the global linear-map construction. -/
theorem tendsto_massZeroSouthwest_pointwise (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n V => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1) V)
      atTop (𝓝 (massZeroSouthwestPointwise D μ hμpos hμ)) := by
  apply tendsto_pi_nhds.mpr
  intro V
  exact tendsto_massZeroSouthwestStrongLimit D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ

/-- The canonical global southwest mass-zero operator. -/
def massZeroSouthwestGlobal (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    phaseH D →L[ℂ] phaseH D :=
  ContinuousLinearMap.ofTendstoOfBoundedRange
    (massZeroSouthwestPointwise D μ hμpos hμ)
    (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1))
    (tendsto_massZeroSouthwest_pointwise D μ hμpos hμ)
    (isBounded_iff_forall_norm_le.mpr ⟨SquareIce.Stream.faceScale, by
      intro A hA
      obtain ⟨n, rfl⟩ := hA
      exact SquareIce.InfiniteVolume.PhaseAugmented.RowTransferenceL2.norm_convolutionOperator_streamGradientKernelTwo_one D (hμpos n)⟩)

/-- Strong convergence to the single canonical global southwest operator. -/
theorem tendsto_massZeroSouthwestGlobal_apply (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) (V : phaseH D) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1) V)
      atTop (𝓝 (massZeroSouthwestGlobal D μ hμpos hμ V)) := by
  exact (tendsto_pi_nhds.mp (tendsto_massZeroSouthwest_pointwise D μ hμpos hμ)) V

/-- Exact physical operator-norm bound of the canonical southwest limit. -/
theorem norm_massZeroSouthwestGlobal_le (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ‖massZeroSouthwestGlobal D μ hμpos hμ‖ ≤ SquareIce.Stream.faceScale := by
  apply ContinuousLinearMap.opNorm_le_bound _ faceScale_nonneg
  intro V
  exact norm_massZeroSouthwestStrongLimit_le D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ

/-- The canonical southwest mass-zero limit covaries with the exact augmented
translation, including its checkerboard-phase update. -/
theorem massZeroSouthwestGlobal_translate (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (z : Lattice) (V : phaseH D) :
    massZeroSouthwestGlobal D μ hμpos hμ (translateLp D 2 z V) =
      translateLp D 2 z (massZeroSouthwestGlobal D μ hμpos hμ V) := by
  have hleft := tendsto_massZeroSouthwestGlobal_apply D μ hμpos hμ (translateLp D 2 z V)
  have hright₀ := (translateLp D 2 z).continuous.tendsto
    (massZeroSouthwestGlobal D μ hμpos hμ V)
  have hright₀ := hright₀.comp (tendsto_massZeroSouthwestGlobal_apply D μ hμpos hμ V)
  have hcomm (n : ℕ) :
      convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1) (translateLp D 2 z V) =
        translateLp D 2 z (convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1) V) :=
    congrArg (fun L : phaseH D →L[ℂ] phaseH D => L V)
      (convolutionOperator_comp_translate_comm D 2 z
        (summable_streamGradientKernelTwo (hμpos n) 1))
  have hright : Tendsto (fun n =>
      convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1) (translateLp D 2 z V))
      atTop (𝓝 (translateLp D 2 z (massZeroSouthwestGlobal D μ hμpos hμ V))) := by
    apply hright₀.congr'
    filter_upwards with n
    exact (hcomm n).symm
  exact tendsto_nhds_unique hleft hright

/-- Pointwise north strong limit with the same mass sequence. -/
def massZeroNorthPointwise (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) : phaseH D → phaseH D :=
  fun V => massZeroNorthStrongLimit D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ

/-- Strong north convergence at every vector in the product topology. -/
theorem tendsto_massZeroNorth_pointwise (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n V => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3) V)
      atTop (𝓝 (massZeroNorthPointwise D μ hμpos hμ)) := by
  apply tendsto_pi_nhds.mpr
  intro V
  exact tendsto_massZeroNorthStrongLimit D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ

/-- The canonical global north mass-zero operator. -/
def massZeroNorthGlobal (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    phaseH D →L[ℂ] phaseH D :=
  ContinuousLinearMap.ofTendstoOfBoundedRange
    (massZeroNorthPointwise D μ hμpos hμ)
    (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3))
    (tendsto_massZeroNorth_pointwise D μ hμpos hμ)
    (isBounded_iff_forall_norm_le.mpr ⟨SquareIce.Stream.faceScale, by
      intro A hA
      obtain ⟨n, rfl⟩ := hA
      exact SquareIce.InfiniteVolume.PhaseAugmented.RowTransferenceL2.norm_convolutionOperator_streamGradientKernelTwo_three D (hμpos n)⟩)

/-- Strong convergence to the single canonical global north operator. -/
theorem tendsto_massZeroNorthGlobal_apply (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) (V : phaseH D) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3) V)
      atTop (𝓝 (massZeroNorthGlobal D μ hμpos hμ V)) := by
  exact (tendsto_pi_nhds.mp (tendsto_massZeroNorth_pointwise D μ hμpos hμ)) V

/-- Exact physical operator-norm bound of the canonical north limit. -/
theorem norm_massZeroNorthGlobal_le (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ‖massZeroNorthGlobal D μ hμpos hμ‖ ≤ SquareIce.Stream.faceScale := by
  apply ContinuousLinearMap.opNorm_le_bound _ faceScale_nonneg
  intro V
  exact norm_massZeroNorthStrongLimit_le D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ

/-- The canonical north mass-zero limit also covaries with the exact augmented
translation. -/
theorem massZeroNorthGlobal_translate (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (z : Lattice) (V : phaseH D) :
    massZeroNorthGlobal D μ hμpos hμ (translateLp D 2 z V) =
      translateLp D 2 z (massZeroNorthGlobal D μ hμpos hμ V) := by
  have hleft := tendsto_massZeroNorthGlobal_apply D μ hμpos hμ (translateLp D 2 z V)
  have hright₀ := (translateLp D 2 z).continuous.tendsto
    (massZeroNorthGlobal D μ hμpos hμ V)
  have hright₀ := hright₀.comp (tendsto_massZeroNorthGlobal_apply D μ hμpos hμ V)
  have hcomm (n : ℕ) :
      convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3) (translateLp D 2 z V) =
        translateLp D 2 z (convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3) V) :=
    congrArg (fun L : phaseH D →L[ℂ] phaseH D => L V)
      (convolutionOperator_comp_translate_comm D 2 z
        (summable_streamGradientKernelTwo (hμpos n) 3))
  have hright : Tendsto (fun n =>
      convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3) (translateLp D 2 z V))
      atTop (𝓝 (translateLp D 2 z (massZeroNorthGlobal D μ hμpos hμ V))) := by
    apply hright₀.congr'
    filter_upwards with n
    exact (hcomm n).symm
  exact tendsto_nhds_unique hleft hright

end

end SquareIce.MassiveMultiplier.MassZeroGlobalStrong
