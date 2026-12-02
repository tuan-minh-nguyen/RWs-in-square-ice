import SquareIce.TorusLimit.CommonLawWindowChangingBand
import SquareIce.Components.ActualFullPlaneComponentStatisticsClient

/-!
# Native and common-law clients of the changing-window estimate

The zero-even shell checks the new active-energy lower bound against an
independent exact value.  The common-law client invokes the assembled model
at the actual odd face `(1,0)` and extracts its eventual quantitative window
statement; no flat-sector premise is supplied.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
open SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawWindowChangingBand.Client

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentWindowChangingBand
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawWindowChangingBand

noncomputable section

/-- The zero-even active shell satisfies the new unit lower bound. -/
theorem zeroEven_activeShell_one_le {seed : Lattice} (hseed : OddFace seed) :
    1 ≤ rootedShellEnergy (zeroEvenHeight seed false) (rootedSeedCandidates seed 1)
      seed (1 / 2 : ℝ) 1 := by
  let a : ↥(rootedSeedCandidates seed 1) := ⟨seed,
    mem_rootedSeedCandidates.mpr ⟨by simp [centeredFaceBox], hseed⟩⟩
  have ha : RootedActive (zeroEvenHeight seed false) a.1 seed (1 / 2 : ℝ) 1 := by
    have hC := complementComponent_zeroEven_finite hseed false
    rw [rootedActive_iff]
    refine ⟨hC, componentPotential_zeroEven_seed_ne_zero hseed false hC, ?_, ?_⟩
    · rw [dualRadius_zeroEvenHeight hseed false hC]
      norm_num
    · rw [dualRadius_zeroEvenHeight hseed false hC]
  exact one_le_rootedShellEnergy_of_active a ha

/-- The same native zero-even shell independently computes the sharp value one,
so the new lower bound is nonconstant and exact on a real client. -/
theorem zeroEven_activeShell_one_le_and_eq_one {seed : Lattice} (hseed : OddFace seed) :
    1 ≤ rootedShellEnergy (zeroEvenHeight seed false) (rootedSeedCandidates seed 1)
        seed (1 / 2 : ℝ) 1 ∧
      rootedShellEnergy (zeroEvenHeight seed false) (rootedSeedCandidates seed 1)
        seed (1 / 2 : ℝ) 1 = 1 := by
  exact ⟨zeroEven_activeShell_one_le hseed, zeroEven_rootedShellEnergy_eq_one hseed⟩

/-- Direct consumer of the one-law realization at the genuine odd face
`(1,0)`: eventually its dyadic windows contain the explicitly lower-bounded
positive native second moment. -/
theorem commonLimit_east_eventual_quantitativeWindow
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r)
    (P : ActualUniformPositiveCircuitInput
      (commonLimitCertificate H U).balancedPlaneLimit.model) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let east : OddFaceIndex := ⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩
    ∃ hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω,
      ∀ᶠ N : ℕ in atTop, ∃ n ≤ N,
        0 < (1 - (2 * (32 : ℝ) ^ A.beta) * ((2 : ℝ) ^ N) ^ (-A.beta)) /
            (N + 1 : ℝ) ∧
        (1 - (2 * (32 : ℝ) ^ A.beta) * ((2 : ℝ) ^ N) ^ (-A.beta)) /
            (N + 1 : ℝ) ≤
          ∫ ω, (AEActualBandData.normalizedValue
            (AEActualBandData.dyadicBand E.model hfinite n) east.1 ω) ^ 2 ∂E.model.π := by
  dsimp only
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let east : OddFaceIndex := ⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩
  obtain ⟨_hraw, _hbal, _hzero, _hflip, _hE3,
    ⟨hfinite, _hAE, hwindow, _hprotect, _hcov, _horth⟩, _hsign⟩ :=
    commonLimit_nativeRealization_quantitativeChangingWindows H U A hK P
  exact ⟨hfinite, hwindow east⟩

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawWindowChangingBand.Client
