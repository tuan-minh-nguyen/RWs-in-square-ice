import SquareIce.Analysis.O3CelwideSmoothCutoff

/-!
# Native trial clients for the smooth scalar-wide cutoff

These clients replace the kinked ramp, rather than replacing any resolvent or
stream.  The source of the fourth-moment trial is still the actual native
`regularizedCutoffLp`; the second pair uses the previously defined corrected
`manuscriptV/W`, hence the actual `manuscriptCore` with native bands `j+1` and
`rho_j` averaging data.  The new cutoff has the same inverse-width first-
moment budget and additionally has the pure/mixed `O(a⁻²)` estimates proved in
the source module.  No finite-cell replacement or `celref` inequality is
claimed.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory

namespace SquareIce.Analysis.O3CelwideSmoothCutoffClient

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.TorusLimit
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideScalarCutoffMoments
open SquareIce.Analysis.O3CelwideScalarTrialClient
open SquareIce.Analysis.O3CelwideScalarRealInputClient
open SquareIce.Analysis.O3CelwideSmoothCutoff
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2ActualComparisonAssembly
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

noncomputable section

local instance fact_one_le_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance fact_one_le_four_real : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance fact_one_le_two_real : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Actual native fourth-moment trial with the new smooth deterministic cutoff. -/
def smoothNativeTrialF (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (U : Rect) (a : ℕ) (μ scoef : ℝ) (q : Fin 2 → ℝ) (ω : Ω) : EdgeField U :=
  trialF U scoef q (restrictVertex U (latticeSmoothCutoff U a))
    (fun x => spatialReal D (nativeV D hfinite I s η μ q) (x.1.val, x.2.val) ω)

/-- Actual native dual trial with the same smooth cutoff and native stream. -/
def smoothNativeTrialJ (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (U : Rect) (a : ℕ) (μ scoef : ℝ) (p : Fin 2 → ℝ) (ω : Ω) : EdgeField U :=
  trialJ U scoef p (restrictVertex U (latticeSmoothCutoff U a))
    (fun x => spatialReal D (nativeW D hfinite I s η μ p) (x.1.val, x.2.val) ω)

/-- Literal weighted `potZero`/`solZero` admissibility for the native smooth
cutoff trial. -/
theorem smooth_native_trialPair_admissible (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (U : Rect) (a : ℕ) (μ scoef : ℝ) (p q : Fin 2 → ℝ) (ω : Ω) :
    smoothNativeTrialF D hfinite I s η U a μ scoef q ω -
        constantField U (fun i => scoef ^ (-1 / 2 : ℝ) * q i) ∈ potZero U ∧
      smoothNativeTrialJ D hfinite I s η U a μ scoef p ω -
        constantField U (fun i => scoef ^ (1 / 2 : ℝ) * p i) ∈ solZero U := by
  exact trialPair_admissible U scoef q p (latticeSmoothCutoff_far U a)
    (latticeSmoothCutoff_boundary U a) _ _

/-- Corrected-core primal trial.  `manuscriptV` retains the actual `j+1`
bands and original `rho_j` supports/weights. -/
def smoothManuscriptTrialF (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (aCore n m width : ℕ) (μ scoef : ℝ) (U : Rect)
    (q : Fin 2 → ℝ) (ω : Ω) : EdgeField U :=
  trialF U scoef q (restrictVertex U (latticeSmoothCutoff U width))
    (fun x => spatialReal D (manuscriptV D hfinite aCore n m μ q)
      (x.1.val, x.2.val) ω)

/-- Corrected-core dual trial with the actual centered-difference source. -/
def smoothManuscriptTrialJ (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (aCore n m width : ℕ) (μ scoef : ℝ) (U : Rect)
    (p : Fin 2 → ℝ) (ω : Ω) : EdgeField U :=
  trialJ U scoef p (restrictVertex U (latticeSmoothCutoff U width))
    (fun x => spatialReal D (manuscriptW D hfinite aCore n m μ p)
      (x.1.val, x.2.val) ω)

/-- The smooth cutoff does not alter the corrected manuscript resolvents or
any native indexing in the trial client. -/
theorem smooth_manuscript_trialPair_admissible (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (aCore n m width : ℕ) (μ scoef : ℝ) (U : Rect)
    (p q : Fin 2 → ℝ) (ω : Ω) :
    smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω -
        constantField U (fun i => scoef ^ (-1 / 2 : ℝ) * q i) ∈ potZero U ∧
      smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω -
        constantField U (fun i => scoef ^ (1 / 2 : ℝ) * p i) ∈ solZero U := by
  exact trialPair_admissible U scoef q p (latticeSmoothCutoff_far U width)
    (latticeSmoothCutoff_boundary U width) _ _

/-- The native fourth-moment cutoff-gradient estimate remains valid for the
smooth cutoff.  All regularization hypotheses and the `sqrt(I.card)` factor
are unchanged; only the genuinely stronger deterministic cutoff is replaced. -/
theorem smooth_native_cutoffForwardGradient_fourth_moment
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
        ‖cutoffForwardGradientLp D (latticeSmoothCutoff U a)
          (nativeV D hfinite I s η μ q) i z‖ ≤
          ((‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
              streamGradientMassUniformConstant 4 +
            (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / a) * C) *
            Real.sqrt (I.card : ℝ) * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_regularizedCutoffLp_le D S E hcross hfinite
    1 4 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro I s η hI hη hsum U a _ha q z i
  have hχ : ∀ z, |latticeSmoothCutoff U a z| ≤ 1 :=
    abs_latticeSmoothCutoff_le_one U a
  have hdχ : ∀ i z, |latticeSmoothCutoff U a (z + step i) -
      latticeSmoothCutoff U a z| ≤ 1 / (a : ℝ) := by
    intro i z
    exact abs_latticeSmoothCutoff_forwardDifference_le U _ha i z
  have hraw := norm_cutoffForwardGradient_comparisonV_le (p := (4 : ℝ≥0))
    (by norm_num) D hμ (regularizedCutoffLp D hfinite I s η 4) q
    (a := (a : ℝ)) (by exact_mod_cast _ha) (latticeSmoothCutoff U a) hχ hdχ z i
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

/-- Second-order `celslow` budget for the actual massive primal resolvent.
The outer stream difference is retained verbatim, while the smooth cutoff
contributes exactly two `1/a` cross terms and one `1/a²` potential term. -/
theorem norm_smooth_cutoffSecondDifference_comparisonV_le {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (q : Fin 2 → ℝ) (U : Rect) {a : ℕ} (ha : 0 < a)
    (i j : Fin 2) (z : Lattice) :
    let u := comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)
    ‖cutoffSecondDifferenceLp D (latticeSmoothCutoff U a) u i j z‖ ≤
      (‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          streamGradientMassUniformConstant p) *
        ‖differenceLp D p (step j) ψ‖ * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) +
      (2 / (a : ℝ)) *
        ((‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          streamGradientMassUniformConstant p) * ‖ψ‖ *
            (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖)) +
      (1 / (a : ℝ) ^ 2) *
        ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ *
          (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖)) := by
  let Cg := ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
    streamGradientMassUniformConstant p
  let Cv := (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹
  let Q := ‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖
  let u := comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)
  have hCg : 0 ≤ Cg :=
    mul_nonneg (norm_nonneg _) (streamGradientMassUniformConstant_nonneg p)
  have hCv : 0 ≤ Cv := by dsimp [Cv]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hS : ‖spatialSecondDifferenceLp D u i j z‖ ≤
      Cg * ‖differenceLp D p (step j) ψ‖ * Q := by
    simpa only [spatialSecondDifferenceLp, u, Cg, Q] using
      (norm_spatial_secondDifference_comparisonV_le hp D hμ ψ q z (step j) i)
  have hDi : ‖spatialLp D (differenceLp D p (step i) u) z‖ ≤
      Cg * ‖ψ‖ * Q := by
    have h := norm_spatial_gradient_comparisonV_le hp D hμ ψ q z i
    rw [spatialLp_forwardDifference] at h
    simpa only [u, Cg, Q] using h
  have hDj : ‖spatialLp D (differenceLp D p (step j) u) z‖ ≤
      Cg * ‖ψ‖ * Q := by
    have h := norm_spatial_gradient_comparisonV_le hp D hμ ψ q z j
    rw [spatialLp_forwardDifference] at h
    simpa only [u, Cg, Q] using h
  have hu : ‖spatialLp D u z‖ ≤ Cv * ‖ψ‖ * Q := by
    simpa only [u, Cv, Q] using norm_spatial_comparisonV_le D hμ ψ q z
  have hχ := abs_latticeSmoothCutoff_le_one U a (z + step i + step j)
  have hd₁ : |latticeSmoothCutoff U a (z + step i + step j) -
      latticeSmoothCutoff U a (z + step i)| ≤ 1 / (a : ℝ) := by
    simpa only [forwardDifference] using
      abs_latticeSmoothCutoff_forwardDifference_le U ha j (z + step i)
  have hd₂ : |latticeSmoothCutoff U a (z + step i + step j) -
      latticeSmoothCutoff U a (z + step j)| ≤ 1 / (a : ℝ) := by
    have h := abs_latticeSmoothCutoff_forwardDifference_le U ha i (z + step j)
    simpa only [forwardDifference, add_assoc, add_comm (step i), add_left_comm] using h
  have hdd := abs_latticeSmoothCutoff_secondDifference_le U ha i j z
  change ‖cutoffSecondDifferenceLp D (latticeSmoothCutoff U a) u i j z‖ ≤ _
  unfold cutoffSecondDifferenceLp
  let A := |latticeSmoothCutoff U a (z + step i + step j)| *
    ‖spatialSecondDifferenceLp D u i j z‖
  let B := |latticeSmoothCutoff U a (z + step i + step j) -
    latticeSmoothCutoff U a (z + step i)| *
      ‖spatialLp D (differenceLp D p (step i) u) z‖
  let C := |latticeSmoothCutoff U a (z + step i + step j) -
    latticeSmoothCutoff U a (z + step j)| *
      ‖spatialLp D (differenceLp D p (step j) u) z‖
  let E := |latticeSecondDifference i j (latticeSmoothCutoff U a) z| *
    ‖spatialLp D u z‖
  have htri : ‖(latticeSmoothCutoff U a (z + step i + step j) : ℝ) •
        spatialSecondDifferenceLp D u i j z +
      (latticeSmoothCutoff U a (z + step i + step j) -
        latticeSmoothCutoff U a (z + step i)) •
        spatialLp D (differenceLp D p (step i) u) z +
      (latticeSmoothCutoff U a (z + step i + step j) -
        latticeSmoothCutoff U a (z + step j)) •
        spatialLp D (differenceLp D p (step j) u) z +
      latticeSecondDifference i j (latticeSmoothCutoff U a) z • spatialLp D u z‖ ≤
      A + B + C + E := by
    have htri0 := norm_add_four_le
      ((latticeSmoothCutoff U a (z + step i + step j) : ℝ) •
        spatialSecondDifferenceLp D u i j z)
      ((latticeSmoothCutoff U a (z + step i + step j) -
        latticeSmoothCutoff U a (z + step i)) •
        spatialLp D (differenceLp D p (step i) u) z)
      ((latticeSmoothCutoff U a (z + step i + step j) -
        latticeSmoothCutoff U a (z + step j)) •
        spatialLp D (differenceLp D p (step j) u) z)
      (latticeSecondDifference i j (latticeSmoothCutoff U a) z • spatialLp D u z)
    exact htri0.trans_eq (by
      dsimp [A, B, C, E]
      simp only [norm_smul, Real.norm_eq_abs])
  refine htri.trans ?_
  have hA : A ≤ 1 * (Cg * ‖differenceLp D p (step j) ψ‖ * Q) := by
    exact mul_le_mul hχ hS (norm_nonneg _) (by norm_num)
  have hB : B ≤ (1 / (a : ℝ)) * (Cg * ‖ψ‖ * Q) := by
    exact mul_le_mul hd₁ hDi (norm_nonneg _) (by positivity)
  have hC : C ≤ (1 / (a : ℝ)) * (Cg * ‖ψ‖ * Q) := by
    exact mul_le_mul hd₂ hDj (norm_nonneg _) (by positivity)
  have hE : E ≤ (1 / (a : ℝ) ^ 2) * (Cv * ‖ψ‖ * Q) := by
    exact mul_le_mul hdd hu (norm_nonneg _) (by positivity)
  calc
    A + B + C + E ≤ 1 * (Cg * ‖differenceLp D p (step j) ψ‖ * Q) +
        (1 / (a : ℝ)) * (Cg * ‖ψ‖ * Q) +
        (1 / (a : ℝ)) * (Cg * ‖ψ‖ * Q) +
        (1 / (a : ℝ) ^ 2) * (Cv * ‖ψ‖ * Q) := by
      exact add_le_add (add_le_add (add_le_add hA hB) hC) hE
    _ = _ := by dsimp [Cg, Cv, Q]; ring

end

end SquareIce.Analysis.O3CelwideSmoothCutoffClient
