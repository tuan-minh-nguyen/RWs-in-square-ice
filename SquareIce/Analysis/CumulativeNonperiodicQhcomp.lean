import SquareIce.Analysis.O2NativeCelwideVariance
import SquareIce.Analysis.O2NativeCelwideRegularizationBudget
import SquareIce.Analysis.CumulativeUniformQhcomp

set_option warningAsError true

/-!
# Nonperiodic finite-cutoff `qhcomp` on the physical component law

Zero spatial averaging turns the regularized dyadic cutoff into the exact
cumulative one-copy cutoff.  The native nonperiodic spectral measure has a
density and hence no zero atom.  Its covariance trace and the actual one-step
increment bounds give `∫ lambda ≤ 2` without a periodic resolution.

The spectral constructor consumes a uniform dyadic second-moment bound
 directly, so an almost-everywhere crossing-count interface suffices.  The
corrected-coherent conclusion is a transverse sandwich around `4 * ‖V‖²` with
defect at most one.  With legacy Parseval and summable increments, this becomes
the original-height finite-cutoff comparison with error `1 + 2 * tail`.
No periodic resolution, zero-atom hypothesis, spectral-measure premise, full
`qip`, or moment theorem is introduced.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace Filter
open Classical

namespace SquareIce.Analysis.CumulativeNonperiodicQhcomp

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativePhaseCorrectedMass
open SquareIce.Analysis.CumulativeSpectralGradient
open SquareIce.Analysis.CumulativeUniformQhcomp
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2NativeCelwideVariance
open SquareIce.Analysis.O2NativeCelwideSpectral
open SquareIce.Analysis.O2NativeCelwideRegularizationBudget
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.Analysis.O2ActualSpectralExistence
open SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Forward and backward one-step increments have the same `L²` size on the
actual nonperiodic translation action. -/
theorem norm_translate_neg_step_sub_cumulative_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (level : ℕ) (i : Axis) :
    ‖translateLp D 2 (-step i) (cumulativeObservable D hfinite level) -
      cumulativeObservable D hfinite level‖ ^ 2 =
    ‖translateLp D 2 (step i) (cumulativeObservable D hfinite level) -
      cumulativeObservable D hfinite level‖ ^ 2 := by
  let V := cumulativeObservable D hfinite level
  have hid : translateLp D 2 (step i) (translateLp D 2 (-step i) V - V) =
      -(translateLp D 2 (step i) V - V) := by
    rw [map_sub, ← translateLp_add]
    simp only [neg_add_cancel, translateLp_zero]
    abel
  have hnorm : ‖translateLp D 2 (-step i) V - V‖ =
      ‖translateLp D 2 (step i) V - V‖ := by
    calc
      ‖translateLp D 2 (-step i) V - V‖ =
          ‖translateLp D 2 (step i) (translateLp D 2 (-step i) V - V)‖ :=
        (norm_translateLp D 2 (step i) _).symm
      _ = ‖-(translateLp D 2 (step i) V - V)‖ := by rw [hid]
      _ = ‖translateLp D 2 (step i) V - V‖ := norm_neg _
  exact congrArg (· ^ 2) hnorm

/-- Backward one-step increments of the cumulative physical cutoff are also
bounded by one. -/
theorem translate_cumulative_neg_step_sub_norm_sq_le_one
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (level : ℕ) (i : Axis) :
    ‖translateLp D 2 (-step i) (cumulativeObservable D hfinite level) -
      cumulativeObservable D hfinite level‖ ^ 2 ≤ 1 := by
  rw [norm_translate_neg_step_sub_cumulative_sq]
  exact translate_cumulative_step_sub_norm_sq_le_one D hfinite level i

/-- The integrated nonperiodic Dirichlet symbol of the exact cumulative
cutoff is at most two, with no periodic approximation. -/
theorem integral_lambda_cumulative_le_two
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (level : ℕ) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) =
      ⟪cumulativeObservable D hfinite level,
        translateLp D 2 z (cumulativeObservable D hfinite level)⟫_ℂ) :
    (∫ x, lambda x ∂ν) ≤ 2 := by
  rw [integral_lambda_eq_sum_translate_neg_step_sub_sq D _ ν hν]
  calc
    (∑ i : Axis, ‖translateLp D 2 (-step i)
        (cumulativeObservable D hfinite level) -
        cumulativeObservable D hfinite level‖ ^ 2) ≤ ∑ _i : Axis, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _hi
      exact translate_cumulative_neg_step_sub_norm_sq_le_one D hfinite level i
    _ = 2 := by simp

/-- Corrected-coherent nonperiodic transverse sandwich for the exact cumulative
cutoff.  The uniform moment bound is consumed directly, separately from any
pointwise crossing-count interface. -/
theorem exists_cumulative_nonperiodic_spectralSandwich
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (S : CoherentE3Input D) (level : ℕ) (K : ℝ)
    (hK : ∀ n, ‖dyadicObservable D hfinite n‖ ^ 2 ≤ K) :
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) =
        ⟪cumulativeObservable D hfinite level,
          translateLp D 2 z (cumulativeObservable D hfinite level)⟫_ℂ) ∧
      ν {0} = 0 ∧
      4 * ‖cumulativeObservable D hfinite level‖ ^ 2 - 1 ≤
        (∫ x, transverseSymbol x ∂ν) ∧
      (∫ x, transverseSymbol x ∂ν) ≤
        4 * ‖cumulativeObservable D hfinite level‖ ^ 2 := by
  let V := cumulativeObservable D hfinite level
  let Vreg := regularizedCutoff D hfinite (Finset.range (level + 1))
    (fun _ => {0}) (fun _ _ => 1)
  have hV : Vreg = V := by
    dsimp only [Vreg, V]
    rw [regularizedCutoff_zeroAverage, cumulativeObservable_eq_sum]
    rfl
  obtain ⟨ν, hνfin, _hνdensity, hAC, hchar, _hbounds, _htrace⟩ :=
    exists_regularizedCutoff_spectralTrace S hfinite
      (Finset.range (level + 1)) (fun _ => {0}) (fun _ _ => 1) level 0
      (fun n hn => by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hn))
      (by
        intro n hn a ha
        have ha' : a = 0 := by simpa using ha
        subst a
        simp [lInfinityDist]) (by simp) (by simp) K (fun n _hn => hK n)
  change Vreg = V at hV
  rw [show regularizedCutoff D hfinite (Finset.range (level + 1))
    (fun _ => {0}) (fun _ _ => 1) = V from hV] at hchar
  let _ : IsFiniteMeasure ν := hνfin
  have hmass : ν.real Set.univ = ‖V‖ ^ 2 := by
    have hre := congrArg (RCLike.re : ℂ → ℝ) (hchar 0)
    simpa only [character_zero, translateLp_zero, integral_const,
      Complex.real_smul, mul_one, RCLike.re_to_complex, Complex.ofReal_re,
      inner_self_eq_norm_sq, V] using hre
  have hlambda : (∫ x, lambda x ∂ν) ≤ 2 :=
    integral_lambda_cumulative_le_two D hfinite level ν hchar
  have hb := integral_transverseSymbol_bounds ν (hAC 0 (torus_volume_singleton 0))
  rw [hmass] at hb
  exact ⟨ν, hνfin, hchar, hAC 0 (torus_volume_singleton 0), by nlinarith [hb.1],
    by nlinarith [hb.2]⟩

/-- Native nonperiodic finite-cutoff `qhcomp`.  The stronger legacy Parseval
record is used only for the original-height mass identity; the spectral
measure itself needs only the corrected coherent sign law. -/
theorem exists_cumulative_nonperiodic_qhcomp
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (S : CoherentE3Input D) (SL : E3PhysicalComponentSignInput D)
    (level : ℕ) (K : ℝ)
    (hK : ∀ n, ‖dyadicObservable D hfinite n‖ ^ 2 ≤ K)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π))
    (r : ℝ) (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsep : (2 : ℝ) ^ level ≤ lInfinityDist ((⌊r⌋, 0) : Lattice) 0) :
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) =
        ⟪cumulativeObservable D hfinite level,
          translateLp D 2 z (cumulativeObservable D hfinite level)⟫_ℂ) ∧
      ν {0} = 0 ∧
      |(∫ x, transverseSymbol x ∂ν) - manuscriptHeightEnergy D.π r| ≤
        1 + 2 * phaseTailEnergy D hfinite level ((⌊r⌋, 0) : Lattice) := by
  obtain ⟨ν, hνfin, hchar, hzero, hlo, hupp⟩ :=
    exists_cumulative_nonperiodic_spectralSandwich D hfinite S level K hK
  refine ⟨ν, hνfin, hchar, hzero, ?_⟩
  have hm := manuscriptHeightEnergy_eq_four_norm_add_two_phaseTail
    SL hfinite r level p hsep hsecond
  have ht := phaseTailEnergy_nonneg D hfinite level ((⌊r⌋, 0) : Lattice)
  rw [abs_le]
  constructor <;> nlinarith [hlo, hupp, hm, ht]

/-- With the large crossing-arm exponent, the nonperiodic finite-cutoff error
is the explicit uniform additive constant `1 + 2 * phase-tail majorant`. -/
theorem exists_cumulative_nonperiodic_qhcomp_uniform
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (SL : E3PhysicalComponentSignInput D) (hβ : 10 < E.beta)
    (level : ℕ) (r : ℝ)
    (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsep : (2 : ℝ) ^ level ≤ lInfinityDist ((⌊r⌋, 0) : Lattice) 0) :
    let hfinite := actualOddFiniteField D E hradius
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) =
        ⟪cumulativeObservable D hfinite level,
          translateLp D 2 z (cumulativeObservable D hfinite level)⟫_ℂ) ∧
      ν {0} = 0 ∧
      |(∫ x, transverseSymbol x ∂ν) - manuscriptHeightEnergy D.π r| ≤
        1 + 2 * crossingArmPhaseTailBound E.beta level := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨K, _hKpos, hK⟩ := exists_native_dyadic_secondMoment_bound D E hradius hcross S
  have hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π) := fun z =>
    summable_integral_dyadicIncrement_sq_of_crossingArmTails D E hradius hβ z
  obtain ⟨ν, hνfin, hchar, hzero, hmain⟩ :=
    exists_cumulative_nonperiodic_qhcomp D hfinite S SL level K hK hsecond r p hsep
  refine ⟨ν, hνfin, hchar, hzero, hmain.trans ?_⟩
  have ht := phaseTailEnergy_le_crossingArmPhaseTailBound
    D E hradius hβ level ((⌊r⌋, 0) : Lattice)
  linarith

end

end SquareIce.Analysis.CumulativeNonperiodicQhcomp
