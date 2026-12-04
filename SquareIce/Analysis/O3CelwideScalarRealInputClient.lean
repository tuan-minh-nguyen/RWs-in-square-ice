import SquareIce.Analysis.O3CelwideScalarRealInput
import SquareIce.Analysis.O2CutoffProjectionErrors

/-!
# Native real-resolvent client for the scalar-wide comparison

The client instantiates the real-input identification on the actual native
fourth-moment cutoff and, independently, on the corrected manuscript core.
For the manuscript core, the massive source and potential are named explicitly
so that the negative sign in `v(q)` and the positive sign in `w(p)` cannot be
lost in later cutoff or mass-residual calculations.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Filter

namespace SquareIce.Analysis.O3CelwideScalarRealInputClient

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.TorusLimit
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionErrors
open SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideScalarTrialClient
open SquareIce.Analysis.O3CelwideScalarRealInput
open SquareIce.Analysis.O2ActualComparisonAssembly
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2CelwideVariance
open SquareIce.Analysis.O2NativeCelwideRegularizationBudget
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

noncomputable section

local instance fact_one_le_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The fourth-moment native primal resolvent is real on the original
phase-augmented law. -/
theorem nativeV_aeReal (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (q : Fin 2 → ℝ) :
    AeReal D (nativeV D hfinite I s η μ q) := by
  exact aeReal_comparisonV hμ (aeReal_regularizedCutoffLp D hfinite I s η 4) q

/-- The fourth-moment native dual resolvent is real on the original
phase-augmented law. -/
theorem nativeW_aeReal (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (p : Fin 2 → ℝ) :
    AeReal D (nativeW D hfinite I s η μ p) := by
  exact aeReal_comparisonW hμ (aeReal_regularizedCutoffLp D hfinite I s η 4) p

/-- At every translate, complexifying the native real primal spatial field
returns exactly the previous fourth-moment `nativeV` resolvent. -/
theorem coeFn_nativeV_spatial_ofReal (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (q : Fin 2 → ℝ) (z : Lattice) :
    (spatialLp D (nativeV D hfinite I s η μ q) z : Ω → ℂ) =ᵐ[law D]
      fun ω => (spatialReal D (nativeV D hfinite I s η μ q) z ω : ℂ) := by
  exact coeFn_spatialLp_ofReal_spatialReal (nativeV_aeReal D hfinite I s η hμ q) z

/-- At every translate, complexifying the native real dual spatial field
returns exactly the previous fourth-moment `nativeW` resolvent. -/
theorem coeFn_nativeW_spatial_ofReal (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (p : Fin 2 → ℝ) (z : Lattice) :
    (spatialLp D (nativeW D hfinite I s η μ p) z : Ω → ℂ) =ᵐ[law D]
      fun ω => (spatialReal D (nativeW D hfinite I s η μ p) z ω : ℂ) := by
  exact coeFn_spatialLp_ofReal_spatialReal (nativeW_aeReal D hfinite I s η hμ p) z

/-- The exact real source whose Green potential is the negative of `nativeV`. -/
def nativeVGreenSource (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (q : Fin 2 → ℝ) : Lp ℂ 4 (law D) :=
  (q 0 : ℂ) • phaseForcingOne D 4 (regularizedCutoffLp D hfinite I s η 4) +
    (q 1 : ℂ) • phaseForcingTwo D 4 (regularizedCutoffLp D hfinite I s η 4)

/-- The exact real source whose Green potential is `nativeW`. -/
def nativeWGreenSource (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (p : Fin 2 → ℝ) : Lp ℂ 4 (law D) :=
  (p 0 : ℂ) • (translateLp D 4 (step 0) (regularizedCutoffLp D hfinite I s η 4) -
      translateLp D 4 (-step 0) (regularizedCutoffLp D hfinite I s η 4)) +
    (p 1 : ℂ) • (translateLp D 4 (step 1) (regularizedCutoffLp D hfinite I s η 4) -
      translateLp D 4 (-step 1) (regularizedCutoffLp D hfinite I s η 4))

/-- Realness of the primal Green source, proved directly from the native cutoff. -/
theorem nativeVGreenSource_aeReal (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (q : Fin 2 → ℝ) : AeReal D (nativeVGreenSource D hfinite I s η q) := by
  have hψ := aeReal_regularizedCutoffLp D hfinite I s η 4
  exact (hψ.phaseForcingOne.smul_real (q 0)).add
    (hψ.phaseForcingTwo.smul_real (q 1))

/-- Realness of the dual Green source, with both centered differences retained. -/
theorem nativeWGreenSource_aeReal (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (p : Fin 2 → ℝ) : AeReal D (nativeWGreenSource D hfinite I s η p) := by
  have hψ := aeReal_regularizedCutoffLp D hfinite I s η 4
  exact (((hψ.translate (step 0)).sub (hψ.translate (-step 0))).smul_real (p 0)).add
    (((hψ.translate (step 1)).sub (hψ.translate (-step 1))).smul_real (p 1))

/-- Literal real massive equation for `-nativeV`; its right side is the actual
primal forcing, not a separate real replacement. -/
theorem nativeV_real_massive_equation (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (q : Fin 2 → ℝ) :
    (fun ω => (realMassiveRep D 4 μ (-nativeV D hfinite I s η μ q) ω : ℂ)) =ᵐ[law D]
      (nativeVGreenSource D hfinite I s η q : Ω → ℂ) := by
  have h := ae_realMassiveRep_walkResolvent_ofReal D 4 hμ
    (nativeVGreenSource_aeReal D hfinite I s η q)
  simpa only [nativeV, nativeVGreenSource, comparisonV, neg_neg] using h

/-- Literal real massive equation for `nativeW`, with the actual centered-difference
source on the right. -/
theorem nativeW_real_massive_equation (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (p : Fin 2 → ℝ) :
    (fun ω => (realMassiveRep D 4 μ (nativeW D hfinite I s η μ p) ω : ℂ)) =ᵐ[law D]
      (nativeWGreenSource D hfinite I s η p : Ω → ℂ) := by
  have h := ae_realMassiveRep_walkResolvent_ofReal D 4 hμ
    (nativeWGreenSource_aeReal D hfinite I s η p)
  simpa only [nativeW, nativeWGreenSource, comparisonW] using h

/-- The corrected manuscript primal Green source at the native `j+1` bands
and the unshifted `rho_j` averaging data. -/
def manuscriptVGreenSource (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) (q : Fin 2 → ℝ) : phaseH D :=
  (q 0 : ℂ) • phaseForcingOne D 2 (manuscriptCore D hfinite a n m) +
    (q 1 : ℂ) • phaseForcingTwo D 2 (manuscriptCore D hfinite a n m)

/-- The corrected manuscript dual Green source. -/
def manuscriptWGreenSource (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) (p : Fin 2 → ℝ) : phaseH D :=
  (p 0 : ℂ) • (translateLp D 2 (step 0) (manuscriptCore D hfinite a n m) -
      translateLp D 2 (-step 0) (manuscriptCore D hfinite a n m)) +
    (p 1 : ℂ) • (translateLp D 2 (step 1) (manuscriptCore D hfinite a n m) -
      translateLp D 2 (-step 1) (manuscriptCore D hfinite a n m))

/-- The manuscript primal potential `v(q)`, with its defining negative sign. -/
def manuscriptV (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) (μ : ℝ) (q : Fin 2 → ℝ) : phaseH D :=
  -walkResolvent D 2 μ (manuscriptVGreenSource D hfinite a n m q)

/-- The manuscript dual potential `w(p)`. -/
def manuscriptW (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) (μ : ℝ) (p : Fin 2 → ℝ) : phaseH D :=
  walkResolvent D 2 μ (manuscriptWGreenSource D hfinite a n m p)

/-- Explicit identification with the previously proved `comparisonV` interface. -/
theorem manuscriptV_eq_comparisonV (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) (μ : ℝ) (q : Fin 2 → ℝ) :
    manuscriptV D hfinite a n m μ q =
      comparisonV D 2 μ (manuscriptCore D hfinite a n m) (q 0 : ℂ) (q 1 : ℂ) := rfl

/-- Explicit identification with the previously proved `comparisonW` interface. -/
theorem manuscriptW_eq_comparisonW (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) (μ : ℝ) (p : Fin 2 → ℝ) :
    manuscriptW D hfinite a n m μ p =
      comparisonW D 2 μ (manuscriptCore D hfinite a n m) (p 0 : ℂ) (p 1 : ℂ) := rfl

/-- The manuscript primal potential is real for every positive mass. -/
theorem manuscriptV_aeReal (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) {μ : ℝ} (hμ : 0 < μ) (q : Fin 2 → ℝ) :
    AeReal D (manuscriptV D hfinite a n m μ q) := by
  rw [manuscriptV_eq_comparisonV]
  exact aeReal_comparisonV hμ (aeReal_manuscriptCore D hfinite a n m) q

/-- The manuscript dual potential is real for every positive mass. -/
theorem manuscriptW_aeReal (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) {μ : ℝ} (hμ : 0 < μ) (p : Fin 2 → ℝ) :
    AeReal D (manuscriptW D hfinite a n m μ p) := by
  rw [manuscriptW_eq_comparisonW]
  exact aeReal_comparisonW hμ (aeReal_manuscriptCore D hfinite a n m) p

/-- Real massive equation for the negative of the manuscript primal potential. -/
theorem manuscriptV_real_massive_equation (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) {μ : ℝ} (hμ : 0 < μ) (q : Fin 2 → ℝ) :
    (fun ω => (realMassiveRep D 2 μ (-manuscriptV D hfinite a n m μ q) ω : ℂ)) =ᵐ[law D]
      (manuscriptVGreenSource D hfinite a n m q : Ω → ℂ) := by
  have hcore := aeReal_manuscriptCore D hfinite a n m
  have hsource : AeReal D (manuscriptVGreenSource D hfinite a n m q) :=
    (hcore.phaseForcingOne.smul_real (q 0)).add (hcore.phaseForcingTwo.smul_real (q 1))
  rw [manuscriptV, neg_neg]
  exact ae_realMassiveRep_walkResolvent_ofReal D 2 hμ hsource

/-- Real massive equation for the manuscript dual potential. -/
theorem manuscriptW_real_massive_equation (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) {μ : ℝ} (hμ : 0 < μ) (p : Fin 2 → ℝ) :
    (fun ω => (realMassiveRep D 2 μ (manuscriptW D hfinite a n m μ p) ω : ℂ)) =ᵐ[law D]
      (manuscriptWGreenSource D hfinite a n m p : Ω → ℂ) := by
  have hcore := aeReal_manuscriptCore D hfinite a n m
  have hsource : AeReal D (manuscriptWGreenSource D hfinite a n m p) :=
    (((hcore.translate (step 0)).sub (hcore.translate (-step 0))).smul_real (p 0)).add
      (((hcore.translate (step 1)).sub (hcore.translate (-step 1))).smul_real (p 1))
  rw [manuscriptW]
  exact ae_realMassiveRep_walkResolvent_ofReal D 2 hμ hsource

/-- Quantitative stationary/projected mass residual for the corrected
manuscript core. The native bands are shifted, but the averaging radii and
second-moment caps are attached to the original manuscript indices. -/
theorem manuscriptCore_projection_errors
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m N A : ℕ)
    (hI : ∀ j ∈ Finset.Ico n m, j + 1 ≤ N)
    (hs : ∀ j ∈ Finset.Ico n m, ∀ z ∈ explicitSupport a j,
      Components.lInfinityDist z 0 ≤ A)
    (hr : ∀ j ∈ Finset.Ico n m, 1 ≤ averagingRadius a j)
    (K : ℝ) (hK : ∀ j ∈ Finset.Ico n m,
      ‖CumulativePhysicalOrthogonality.dyadicObservable D hfinite (j + 1)‖ ^ 2 ≤ K)
    {μ : ℝ} (hμ : 0 < μ) (c d : ℂ) :
    let ψ := manuscriptCore D hfinite a n m
    let Y := streamCurrent D ψ c d
    let B := (forwardGradient D).range.topologicalClosure.starProjection Y
    ‖B - forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y))‖ ^ 2 +
      ‖Y - B - curlGradient D (walkResolvent D 2 μ ((curlGradient D).adjoint Y))‖ ^ 2 ≤
      32 * μ * (((2 * (2 ^ N + 2 * A) + 1) ^ 2 : ℕ) : ℝ) *
        (((Finset.Ico n m).card : ℝ) * K) * (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have hI' : ∀ k ∈ manuscriptIndices n m, k ≤ N := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact hI j hj
  have hs' : ∀ k ∈ manuscriptIndices n m, ∀ z ∈ nativeSupport a k,
      Components.lInfinityDist z 0 ≤ A := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    simpa only [nativeSupport, Nat.succ_eq_add_one, Nat.add_sub_cancel] using hs j hj
  have hη' : ∀ k ∈ manuscriptIndices n m, ∀ z ∈ nativeSupport a k,
      0 ≤ nativeWeights a k z := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    simpa only [nativeSupport, nativeWeights, Nat.succ_eq_add_one,
      Nat.add_sub_cancel] using explicitWeights_nonneg_of_radius a j (hr j hj)
  have hsum' : ∀ k ∈ manuscriptIndices n m,
      ∑ z ∈ nativeSupport a k, nativeWeights a k z = 1 := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    simpa only [nativeSupport, nativeWeights, Nat.succ_eq_add_one,
      Nat.add_sub_cancel] using sum_explicitWeights_of_radius a j (hr j hj)
  have hK' : ∀ k ∈ manuscriptIndices n m,
      ‖CumulativePhysicalOrthogonality.dyadicObservable D hfinite k‖ ^ 2 ≤ K := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact hK j hj
  have h := regularizedCutoff_projection_errors S hfinite (manuscriptIndices n m)
    (nativeSupport a) (nativeWeights a) N A hI' hs' hη' hsum' K hK' hμ c d
  rw [← manuscriptCore_eq_shiftedCutoff D hfinite a n m] at h
  rw [manuscriptIndices, Finset.card_image_of_injective _ Nat.succ_injective] at h
  exact h

end

end SquareIce.Analysis.O3CelwideScalarRealInputClient
