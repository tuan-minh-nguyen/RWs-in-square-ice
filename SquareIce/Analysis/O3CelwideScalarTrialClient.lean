import SquareIce.Analysis.O3CelwideScalarCutoffMoments
import SquareIce.Analysis.O2ActualComparisonAssembly

/-!
# Native-cutoff client of the scalar trial geometry and moments

The source `ψ` here is the actual `regularizedCutoffLp`, not an arbitrary
replacement stream.  The admissibility statement is pointwise on the original
phase-augmented law.  The fourth-moment statement substitutes the existing
uniform `C*sqrt(I.card)` native-cutoff estimate into the spatial `celproj`
budget.  Neither theorem claims `celref`.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory

namespace SquareIce.Analysis.O3CelwideScalarTrialClient

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.TorusLimit
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideScalarCutoffMoments
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2ActualComparisonAssembly
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

noncomputable section

local instance fact_one_le_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance fact_one_le_four_real : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual primal resolvent source at fourth-moment exponent. -/
def nativeV (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (μ : ℝ) (q : Fin 2 → ℝ) : Lp ℂ 4 (law D) :=
  comparisonV D 4 μ (regularizedCutoffLp D hfinite I s η 4) (q 0 : ℂ) (q 1 : ℂ)

/-- The actual dual resolvent source at fourth-moment exponent. -/
def nativeW (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (μ : ℝ) (p : Fin 2 → ℝ) : Lp ℂ 4 (law D) :=
  comparisonW D 4 μ (regularizedCutoffLp D hfinite I s η 4) (p 0 : ℂ) (p 1 : ℂ)

/-- The complete actual trial fields `F,J` on the finite cell, realized as
real functions of the original phase-augmented environment. -/
def nativeTrialF (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (U : Rect) (a : ℕ) (μ scoef : ℝ) (q : Fin 2 → ℝ) (ω : Ω) : EdgeField U :=
  trialF U scoef q (restrictVertex U (latticePlateauCutoff U a))
    (fun x => spatialReal D (nativeV D hfinite I s η μ q) (x.1.val, x.2.val) ω)

def nativeTrialJ (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (U : Rect) (a : ℕ) (μ scoef : ℝ) (p : Fin 2 → ℝ) (ω : Ω) : EdgeField U :=
  trialJ U scoef p (restrictVertex U (latticePlateauCutoff U a))
    (fun x => spatialReal D (nativeW D hfinite I s η μ p) (x.1.val, x.2.val) ω)

/-- Literal `celmin` admissibility for the actual native trial fields. -/
theorem native_trialPair_admissible (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (U : Rect) (a : ℕ) (μ scoef : ℝ) (p q : Fin 2 → ℝ) (ω : Ω) :
    nativeTrialF D hfinite I s η U a μ scoef q ω -
        constantField U (fun i => scoef ^ (-1 / 2 : ℝ) * q i) ∈ potZero U ∧
      nativeTrialJ D hfinite I s η U a μ scoef p ω -
        constantField U (fun i => scoef ^ (1 / 2 : ℝ) * p i) ∈ solZero U := by
  exact trialPair_admissible U scoef q p (latticePlateauCutoff_far U a)
    (latticePlateauCutoff_boundary U a) _ _

/-- A fourth-moment `celproj` client with the uniform native-cutoff constant
and the full `sqrt h` factor retained. -/
theorem native_spatial_gradient_fourth_moment
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (s : ℕ → Finset Lattice)
      (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ∀ (q : Fin 2 → ℝ) (z : Lattice) (i : Fin 2),
        ‖spatialLp D (nativeV D hfinite I s η μ q) (z + step i) -
          spatialLp D (nativeV D hfinite I s η μ q) z‖ ≤
          (‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
              streamGradientMassUniformConstant 4 * C) *
            Real.sqrt (I.card : ℝ) * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_regularizedCutoffLp_le D S E hcross hfinite
    1 4 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro I s η hI hη hsum q z i
  have hraw := norm_spatial_gradient_comparisonV_le (p := (4 : ℝ≥0)) (by norm_num) D hμ
    (regularizedCutoffLp D hfinite I s η 4) q z i
  have hm := hbound I s η hI hη hsum
  have hc : 0 ≤ ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
      streamGradientMassUniformConstant 4 :=
    mul_nonneg (norm_nonneg _) (streamGradientMassUniformConstant_nonneg 4)
  have hq : 0 ≤ ‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖ := by positivity
  apply hraw.trans
  change ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
      streamGradientMassUniformConstant 4 *
        ‖regularizedCutoffLp D hfinite I s η 4‖ *
          (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) ≤ _
  calc
    _ ≤ (‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
        streamGradientMassUniformConstant 4) * (C * Real.sqrt (I.card : ℝ)) *
          (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hc) hq
    _ = _ := by ring


/-- Fourth-moment estimate for the complete cutoff-gradient product rule.
Both the native `sqrt(I.card)` factor and the inverse cutoff width are kept. -/
theorem native_cutoffForwardGradient_fourth_moment
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (s : ℕ → Finset Lattice)
      (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ∀ (U : Rect) (a : ℕ) (_ha : 0 < a) (q : Fin 2 → ℝ) (z : Lattice) (i : Fin 2),
        ‖cutoffForwardGradientLp D (latticePlateauCutoff U a)
          (nativeV D hfinite I s η μ q) i z‖ ≤
          ((‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
              streamGradientMassUniformConstant 4 +
            (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / a) * C) *
            Real.sqrt (I.card : ℝ) * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_regularizedCutoffLp_le D S E hcross hfinite
    1 4 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro I s η hI hη hsum U a _ha q z i
  have hχ : ∀ z, |latticePlateauCutoff U a z| ≤ 1 := by
    intro z
    rw [abs_of_nonneg (latticePlateauCutoff_nonneg U a z)]
    exact latticePlateauCutoff_le_one U a z
  have hdχ : ∀ i z, |latticePlateauCutoff U a (z + step i) -
      latticePlateauCutoff U a z| ≤ 1 / (a : ℝ) := by
    intro i z
    exact abs_latticePlateauCutoff_forwardDifference_le U _ha i z
  have hraw := norm_cutoffForwardGradient_comparisonV_le (p := (4 : ℝ≥0))
    (by norm_num) D hμ (regularizedCutoffLp D hfinite I s η 4) q
    (a := (a : ℝ)) (by exact_mod_cast _ha) (latticePlateauCutoff U a) hχ hdχ z i
  have hm := hbound I s η hI hη hsum
  have hc : 0 ≤ ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
      streamGradientMassUniformConstant 4 +
        (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / a := by
    have h1 : 0 ≤ ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
        streamGradientMassUniformConstant 4 :=
      mul_nonneg (norm_nonneg _) (streamGradientMassUniformConstant_nonneg 4)
    have h2 : 0 ≤ (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / a := by positivity
    linarith
  have hq : 0 ≤ ‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖ := by positivity
  apply hraw.trans
  change (‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
      streamGradientMassUniformConstant 4 +
        (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / a) *
      ‖regularizedCutoffLp D hfinite I s η 4‖ *
        (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) ≤ _
  calc
    _ ≤ ((‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
        streamGradientMassUniformConstant 4 +
          (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / a) *
        (C * Real.sqrt (I.card : ℝ))) * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hc) hq
    _ = _ := by ring

end

end SquareIce.Analysis.O3CelwideScalarTrialClient
