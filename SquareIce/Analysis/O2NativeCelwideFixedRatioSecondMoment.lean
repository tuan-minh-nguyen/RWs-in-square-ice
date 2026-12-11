import SquareIce.Analysis.O2NativeCelwideLogAssembly
import SquareIce.Analysis.O2NativeCelwideCircuitMoment
import SquareIce.Components.CoherentWindowChangingBand

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

/-!
# Positive unaveraged second moment on a native ratio-128 shell

The two-circuit event supplies a component whose raw centre potential is `2c`,
where the seed potential `c` is `1` or `-1`.  Its rooted shell-energy square is
therefore exactly four.  The component lies in one of seven consecutive native
bands.  Coherent physical-sign moment identities and exact cross-band
orthogonality turn this pointwise lower bound into the unaveraged second
moment required by the fixed-ratio logarithmic client.

The full-plane DKKLM estimate remains an explicit represented input.  This
module proves no circuit existence theorem and no later transverse-energy or
main-paper statement.
-/

open scoped BigOperators ENNReal ProbabilityTheory InnerProductSpace
open MeasureTheory Filter Set Classical

namespace SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment

open SquareIce Components InfiniteVolume TorusLimit
open ComponentBandBridge ComponentBandBridge.ComponentNormalized
open ComponentBandBridge.ComponentConditionalOrthogonality
open ComponentBandBridge.PhysicalComponentConditionalMoments
open ComponentBandBridge.ActualNormalizedSourceEnergy
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand
open ComponentBandBridge.CompatibleO1.UnsignedCovariance
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.Analysis.O2NativeCelwideTwoCircuit
open SquareIce.Analysis.O2NativeCelwideLogAssembly
open SquareIce.Analysis.CumulativeQaddUpper
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open InfiniteVolume.PhaseAugmented

noncomputable section

lemma ratio128Levels_zero (n : ℕ) : ratio128Levels n = fixedRatioBlock n 0 := by
  simp [ratio128Levels, fixedRatioBlock]

/-- Exact two-anchor expression for the unaveraged native shell mass. -/
theorem norm_ratio128_sq_eq_originalPhaseAverage
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (k : ℕ) :
    ‖∑ q ∈ ratio128Levels k, dyadicObservable D hfinite q‖ ^ 2 =
      ((∑ q ∈ ratio128Levels k,
          ∫ ω, (AEActualBandData.normalizedValue
            (AEActualBandData.dyadicBand D hfinite q) (0 - phaseAnchor (0 : Phase)) ω) ^ 2 ∂D.π) +
        (∑ q ∈ ratio128Levels k,
          ∫ ω, (AEActualBandData.normalizedValue
            (AEActualBandData.dyadicBand D hfinite q) (0 - phaseAnchor (1 : Phase)) ω) ^ 2 ∂D.π)) / 2 := by
  rw [norm_unregularizedCutoff_sq_eq_sum S hfinite]
  simp_rw [dyadic_norm_sq_eq_originalPhaseAverage]
  rw [← Finset.sum_add_distrib, Finset.sum_div]

/-- **Literal unaveraged positive ratio-128 second moment.**  Both phases
retain the full raw four-square circuit contribution. -/
theorem four_mul_represented_mass_toReal_sq_le_norm_ratio128
    {H : EvenHeightRepresentation} {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (P : RepresentedUniformDKKLMCircuitInput H D) (k : ℕ) (hk : 5 ≤ k) :
    4 * P.mass.toReal ^ 2 ≤
      ‖∑ q ∈ ratio128Levels k, dyadicObservable D hfinite q‖ ^ 2 := by
  rw [norm_ratio128_sq_eq_originalPhaseAverage S hfinite]
  have h0 := four_mul_represented_mass_toReal_sq_le_sum_integral_original
    S hfinite P k hk (0 - phaseAnchor (0 : Phase))
  have h1 := four_mul_represented_mass_toReal_sq_le_sum_integral_original
    S hfinite P k hk (0 - phaseAnchor (1 : Phase))
  linarith

lemma ratio128Levels_fixedRatioBlock (n j : ℕ) :
    ratio128Levels (n + 7 * j) = fixedRatioBlock n j := by
  unfold ratio128Levels fixedRatioBlock
  rw [show n + 7 * (j + 1) = n + 7 * j + 7 by omega]

/-- Direct shell interface consumed by the native fixed-ratio regularization
client.  Its constant is exactly `4*c²`, with `c = P.mass.toReal`. -/
theorem represented_fixedRatio_unaveraged_shell_certificate
    {D : StationaryModel}
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (S : CoherentE3Input D)
    (H : EvenHeightRepresentation) (P : RepresentedUniformDKKLMCircuitInput H D)
    (n N : ℕ) (hn : 5 ≤ n) :
    0 < 4 * P.mass.toReal ^ 2 ∧
      ∀ j < N, 4 * P.mass.toReal ^ 2 ≤
        ‖∑ q ∈ fixedRatioBlock n j,
          dyadicObservable D (actualOddFiniteField D E hradius) q‖ ^ 2 := by
  have hfinite := actualOddFiniteField D E hradius
  have hc : 0 < P.mass.toReal := represented_mass_toReal_pos P 0
  refine ⟨mul_pos (by norm_num) (sq_pos_of_pos hc), ?_⟩
  intro j _hj
  have hnj : 5 ≤ n + 7 * j := by omega
  rw [← ratio128Levels_fixedRatioBlock]
  exact four_mul_represented_mass_toReal_sq_le_norm_ratio128
    S hfinite P (n + 7 * j) hnj

/-- The normalized actual-law input is the normalized specialization of the
represented interface; no ordered reversal invariance is assumed. -/
theorem actual_fixedRatio_unaveraged_shell_certificate
    {D : StationaryModel}
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (S : CoherentE3Input D)
    (P : ActualUniformDKKLMCircuitInput D) (n N : ℕ) (hn : 5 ≤ n) :
    0 < 4 * P.mass.toReal ^ 2 ∧
      ∀ j < N, 4 * P.mass.toReal ^ 2 ≤
        ‖∑ q ∈ fixedRatioBlock n j,
          dyadicObservable D (actualOddFiniteField D E hradius) q‖ ^ 2 := by
  exact represented_fixedRatio_unaveraged_shell_certificate
    E hradius S normalizedHeightRepresentation P.toRepresented n N hn

/-- The original ordered event is positive at precisely the scales used by
the shell certificate (the previously uniform `fixedRatio_pos` input). -/
theorem actual_fixedRatio_pos_at_ratio128Scale
    {D : StationaryModel} (P : ActualUniformDKKLMCircuitInput D)
    (x : Lattice) (k : ℕ) (hk : 5 ≤ k) :
    0 < D.π (actualFixedRatioOppositeCircuitEvent x (ratio128Scale k)) := by
  have hA := sixteen_le_ratio128Scale k hk
  exact P.fixedRatio_pos x (ratio128Scale k) (by omega)

end

end SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment
