import SquareIce.Components.O3ActualInitialEnergy

/-!
# Unit-cell client of the actual initial-energy bound

This checks the numerical circuit instantiation used by the changing-cell
argument: inner radius four, outer radius eight, and the unit square.  Nothing
is inferred about vanishing of either error term.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set Classical

namespace SquareIce.ComponentBandBridge.O3ActualInitialEnergyClient

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.O3ActualInitialEnergy
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

set_option warningAsError true
set_option autoImplicit false

noncomputable section

theorem unitCell_cumulativeNativeCoarseResponse_sub_le_half
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase)
    (θ : GridOffset (squareRect 1 (by decide))) (x : Lattice)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hcutM : (M + 1 : ℝ) ≤ L * s ^ 2) (hcutN : (N + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    (hcircuit : 33 ≤ dyadicScale (M + 1)) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          N σ (squareRect 1 (by decide)) θ x ν (by linarith) P ω -
        cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          M σ (squareRect 1 (by decide)) θ x ν (by linarith) P ω ∂D.π) ≤
        4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs *
            (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) +
        Real.sqrt (4 * C) * s * Real.sqrt 2 * ((1 : ℝ) / 2) ^ (E.beta / 2) := by
  obtain ⟨C, hC, h⟩ := exists_integral_cumulativeNativeCoarseResponse_sub_le
    D E hradius hK hcross S L hL hMN σ (squareRect 1 (by decide)) θ x ν s hν hνs P
      hcutM hcutN hp hq Cs hCs hsource (R := (8 : ℝ)) (r := (4 : ℝ))
      (by norm_num) (by norm_num)
      (by norm_num [squareRect]) (by norm_num [squareRect])
      (by norm_num [squareRect]) (by norm_num [squareRect])
      (by norm_num; simpa only [dyadicScale_succ] using hcircuit)
  refine ⟨C, hC, ?_⟩
  norm_num at h ⊢
  exact h

end

end SquareIce.ComponentBandBridge.O3ActualInitialEnergyClient
