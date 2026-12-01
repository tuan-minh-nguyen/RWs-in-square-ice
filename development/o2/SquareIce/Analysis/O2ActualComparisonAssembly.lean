import SquareIce.Analysis.O2RegularizedHigherMoments
import SquareIce.Analysis.O2StationaryComparison
import SquareIce.Analysis.O2LowFrequencyAssembly

/-!
# The actual regularized cutoff at each finite exponent

The Lp element is obtained from the literal L2 representative, not from
a newly chosen random field. The comparison potentials use that same
element and the finite-exponent operator estimates. The last theorem
records the exact source assumptions still needed for the qlowmul series.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory

namespace SquareIce.Analysis.O2ActualComparisonAssembly

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2LowFrequency
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2RegularizedHigherMoments
open SquareIce.Analysis.O2DyadicSummation
open SquareIce.Analysis.O2LowFrequencyAssembly
open InfiniteVolume.PhaseAugmented.FinitePVector

noncomputable section

/-- The same random field, realized in Lp. -/
def regularizedCutoffLp (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (p : ℝ≥0∞) : Lp ℂ p (law D) :=
  (memLp_regularizedCutoff D hfinite I s η p).toLp
    (regularizedCutoff D hfinite I s η)

theorem coeFn_regularizedCutoffLp (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (p : ℝ≥0∞) :
    (regularizedCutoffLp D hfinite I s η p : Ω → ℂ) =ᵐ[law D]
      (regularizedCutoff D hfinite I s η : Ω → ℂ) :=
  (memLp_regularizedCutoff D hfinite I s η p).coeFn_toLp

theorem norm_regularizedCutoffLp (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖regularizedCutoffLp D hfinite I s η p‖ =
      (eLpNorm (regularizedCutoff D hfinite I s η) p (law D)).toReal := by
  exact Lp.norm_toLp _ _

/-- The sharp higher-moment estimate in the actual finite-exponent space. -/
theorem exists_norm_regularizedCutoffLp_le
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (q : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≤ ((2 * (q + 1) : ℕ) : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (s : ℕ → Finset Lattice)
      (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ‖regularizedCutoffLp D hfinite I s η p‖ ≤ C * Real.sqrt (I.card : ℝ) := by
  obtain ⟨C,hC,hbound⟩ :=
    exists_regularizedCutoff_eLpNorm_bound D S E hcross hfinite q
  refine ⟨C,hC,fun I s η hI hη hsum => ?_⟩
  rw [norm_regularizedCutoffLp]
  exact hbound I s η p hp hI hη hsum

/-- Substitute the actual cutoff moment and derivative estimates into
the comparison potential estimates of celproj. The coefficient bound
for its first differences remains explicit. -/
theorem actual_comparison_derivatives
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (B A : ℝ) (a b : ℂ) (z : Lattice) (i : Fin 2)
    (hB : ‖regularizedCutoffLp D hfinite I s η p‖ ≤ B)
    (hA : ‖differenceLp D p z (regularizedCutoffLp D hfinite I s η p)‖ ≤ A)
    (C : ℝ)
    (hC : 4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
      streamGradientMassUniformConstant p ≤ C)
    (hC0 : 0 ≤ ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
      streamGradientMassUniformConstant p) :
    let ψ := regularizedCutoffLp D hfinite I s η p
    let v := comparisonV D p μ ψ a b
    let w := comparisonW D p μ ψ a b
    ‖differenceLp D p (step i) v‖ ≤ C * B * (‖a‖+‖b‖) ∧
    ‖differenceLp D p (-step i) w‖ ≤ C * B * (‖a‖+‖b‖) ∧
    ‖differenceLp D p z (differenceLp D p (step i) v)‖ ≤
        C * A * (‖a‖+‖b‖) ∧
    ‖differenceLp D p z (differenceLp D p (-step i) w)‖ ≤
        C * A * (‖a‖+‖b‖) := by
  dsimp only
  let ψ := regularizedCutoffLp D hfinite I s η p
  have hC' : ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
    streamGradientMassUniformConstant p ≤ C := by linarith
  have hC'0 : 0 ≤ 4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
    streamGradientMassUniformConstant p := by linarith
  have hb0 : 0 ≤ B := (norm_nonneg _).trans hB
  have ha0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hsum : 0 ≤ ‖a‖+‖b‖ := by positivity
  have h₁ := norm_difference_comparisonV_le D p hp hμ ψ a b i
  have h₂ := norm_difference_comparisonW_le D p hp hμ ψ a b i
  obtain ⟨h₃,h₄⟩ := norm_secondDifference_comparison_le D p hp hμ ψ a b i z
  refine ⟨h₁.trans ?_, h₂.trans ?_, h₃.trans ?_, h₄.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hC' hB (norm_nonneg _) (hC'0.trans hC)) hsum
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hC hB (norm_nonneg _) (hC'0.trans hC)) hsum
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hC' hA (norm_nonneg _) (hC'0.trans hC)) hsum
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hC hA (norm_nonneg _) (hC'0.trans hC)) hsum

/-- Per-band low-frequency minimum bounds, with the manuscript's common
dyadic rate. The constants A and B are uniform stream and source caps. -/
theorem halfRate_one_minimum_of_caps
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) {T : ℝ} (hT : 0 < T)
    (ψ : Lp ℂ p (law D)) (a j : ℕ) (A B C : ℝ)
    (hA : ‖ψ‖ ≤ A) (hB : ‖phaseForcingOne D p ψ‖ ≤ B * dyadicRate a j)
    (hB0 : 0 ≤ B)
    (hC₁ : 16 * Real.sqrt Real.pi * A ≤ C)
    (hC₂ : B ≤ C)
    (hC₃ : 2 * ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
      (streamGradientMassUniformConstant p * A) ≤ C)
    (hC₄ : 8 * Real.sqrt Real.pi * B ≤ C)
    (hM : 0 ≤ streamGradientMassUniformConstant p) :
    let w := (2 : ℂ) • streamCorrectorOne D p (2 / T) ψ
    ‖w‖ ≤ C * Real.sqrt T * min 1 (Real.sqrt T * dyadicRate a j) ∧
      ∀ i : Fin 2, ‖translateLp D p (step i) w - w‖ ≤
        C * min 1 (Real.sqrt T * dyadicRate a j) := by
  dsimp only
  obtain ⟨hu,hg⟩ := halfRate_streamCorrectorOne_bounds D p hp hT ψ
  have hC : 0 ≤ C := hB0.trans hC₂
  have hrt : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  have hd := dyadicRate_nonneg a j
  rw [mul_min_of_nonneg_left _ _ (mul_nonneg hC hrt),
    mul_one]
  refine ⟨?_,fun i => ?_⟩
  · apply le_min
    · calc
        _ ≤ 16 * Real.sqrt Real.pi * Real.sqrt T * ‖ψ‖ := hu.trans (min_le_left _ _)
        _ ≤ 16 * Real.sqrt Real.pi * Real.sqrt T * A :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        _ = (16 * Real.sqrt Real.pi * A) * Real.sqrt T := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ hrt
    · calc
        _ ≤ T * ‖phaseForcingOne D p ψ‖ := hu.trans (min_le_right _ _)
        _ ≤ T * (B * dyadicRate a j) := mul_le_mul_of_nonneg_left hB hT.le
        _ = B * (T * dyadicRate a j) := by ring
        _ ≤ C * (T * dyadicRate a j) := mul_le_mul_of_nonneg_right hC₂ (by positivity)
        _ = _ := by rw [← Real.sq_sqrt hT.le]; ring
  · rw [mul_min_of_nonneg_left _ _ hC,mul_one]
    apply le_min
    · calc
        _ ≤ 2 * ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
            (streamGradientMassUniformConstant p * ‖ψ‖) := (hg i).trans (min_le_left _ _)
        _ ≤ 2 * ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
            (streamGradientMassUniformConstant p * A) := by gcongr
        _ ≤ _ := hC₃
    · calc
        _ ≤ 8 * Real.sqrt Real.pi * Real.sqrt T * ‖phaseForcingOne D p ψ‖ :=
          (hg i).trans (min_le_right _ _)
        _ ≤ 8 * Real.sqrt Real.pi * Real.sqrt T * (B * dyadicRate a j) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
        _ = (8 * Real.sqrt Real.pi * B) * (Real.sqrt T * dyadicRate a j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC₄ (mul_nonneg hrt hd)

end

end SquareIce.Analysis.O2ActualComparisonAssembly
