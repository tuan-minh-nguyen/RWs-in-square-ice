import SquareIce.Analysis.PlanarInfiniteLimit
import SquareIce.Analysis.PlanarInvariancePrinciple
import SquareIce.Analysis.PlanarCovariance
import SquareIce.Probability.QipMainMomentAssembly
import SquareIce.Analysis.PlanarNormalization
import SquareIce.Analysis.PlanarRateLimit

/-! # The main theorems and Section 6 on the rectangular torus limit -/

set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Set
open SquareIce.FullPlaneWalk
open scoped NNReal Topology Matrix Matrix.Norms.L2Operator
open SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimitConstruction
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
open SquareIce.OrderedRectangleCrossings
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.Analysis.RealPlanarTransverseScale SquareIce.Analysis.RealPlanarSourceNormalization
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

variable
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (μ : ProbabilityMeasure ProperColoring)
    (hμ : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    (hlim : Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 μ))
    {N₀ : ℕ} {B c b : ℝ} (hN₀ : 1 ≤ N₀) (hB : 1 ≤ B) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ t n, 16 ≤ t → ∃ N, Nonempty (RaySpinkaExploration t n N N₀ B c b))
    {p β : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hβ : 0 < β)
    (hcross : ∀ (d : Fin 4) (a b w ℓ : ℝ), 2 ≤ w → w ≤ ℓ → ℓ ≤ 48 * w →
      ∀ m : ℕ, (planeSpinLaw H.law : Measure PlaneSpinState)
        {s | 2 * m ≤ realOrderedCrossingCount (planeHeight s) d a b w ℓ} ≤
        ENNReal.ofReal ((1 - p ^ (ℓ / w)) ^ m))
    (harm : ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
      ∀ (hshift : r + 1 ≤ R - 1) (m : ℕ) (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E →
        (planeSpinLaw H.law : Measure PlaneSpinState)
          (E ∩ {s | m ≤ continuousSignedK (planeHeight s) x r R hshift 1 (-1)}) ≤
        ENNReal.ofReal ((r / R) ^ (β * (m : ℝ) ^ 2)) *
          (planeSpinLaw H.law : Measure PlaneSpinState) E)

include U μ hμ hlim hN₀ hB hc hb hb₁ hexplore hp hβ hcross harm

/-- We use the same DKKLM and Ray–Spinka inputs as in Proposition 6.9.
We derive the local bounds on the rectangular limit without assuming
any moment or maximum estimate for the cell. -/
theorem exists_rectangular_local_estimates :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ∃ x : ℕ, 1 ≤ x ∧ ∃ C C₀ a : ℝ, 1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < a ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        let r : ℕ := 3 ^ k
        let s := Real.sqrt (planarCumulativeEnergy D r)
        1 ≤ s ∧ ∃ R : ℝ,
          IsLeast {v : ℝ | (∃ m : ℕ, v = 2 ^ m) ∧ C₀ * r * s ^ x ≤ v} R ∧
          (r : ℝ) ≤ R ∧
          let U := smallSquare r (by positivity)
          let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
          let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (g.toFun ω) 1 one_pos
            (Real.sqrt s)⁻¹ i j ∂law D
          ‖B - 1‖ ≤ C * Real.log r ^ (-a) ∧
          ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ 2 →
            PlanarLocalEstimates D (r := r) (by positivity) R s C (Real.log r ^ (-a)) p := by
  intro D
  obtain ⟨plane, he, ⟨S⟩, hS, ⟨P⟩, hmix⟩ := rectangular_section_six_inputs H U μ hμ hlim
    hN₀ hB hc hb hb₁ hexplore hp hβ hcross harm
  rw [show D = plane.model from he.symm]
  exact exists_planar_local_estimates plane S hS P hmix

/-- Proposition 6.13 and Lemma 6.14 with the exponents and cutoff of
Proposition 6.9 on the unrestricted rectangular torus limit. -/
theorem exists_rectangular_occupation_and_drift :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    PlanarOccupationAndDrift D := by
  intro D
  obtain ⟨plane, he, ⟨S⟩, hS, ⟨P⟩, hmix⟩ := rectangular_section_six_inputs H U μ hμ hlim
    hN₀ hB hc hb hb₁ hexplore hp hβ hcross harm
  rw [show D = plane.model from he.symm]
  exact planar_occupation_and_drift plane S hS P hmix

/-- The deterministic scale on the rectangular limit, including the
small-time convention and the uniform comparison for the second moments. -/
theorem exists_rectangular_normalization :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ∃ T₀ C : ℝ, 2 ≤ T₀ ∧ 1 < C ∧
      let a := planarSpatialScale D T₀
      (∀ T : ℝ, 2 ≤ T → 0 < a T ∧
        C⁻¹ * Real.sqrt T * Real.log T ^ (1 / 4 : ℝ) ≤ a T ∧
        a T ≤ C * Real.sqrt T * Real.log T ^ (1 / 4 : ℝ)) ∧
      (∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 →
        TendstoUniformlyOn (fun T c => a (c * T) / a T) Real.sqrt atTop K) ∧
      Tendsto (fun T => a T / (Real.sqrt T *
        manuscriptHeightEnergy D.π (Real.sqrt T) ^ (1 / 4 : ℝ))) atTop (𝓝 1) ∧
      ∀ A : ℝ, 0 < A →
        Tendsto (fun n : ℕ => (2 : ℝ) ^ n * occupationScale D A n / a (2 ^ n) ^ 2) atTop (𝓝 1) ∧
        TendstoUniformlyOn (fun (n : ℕ) (c : ℝ) => a (c * 2 ^ n) ^ 2 /
          (c * 2 ^ n * occupationScale D A n)) (fun _ => 1) atTop (Icc 1 2) := by
  intro D
  obtain ⟨plane, he, ⟨S⟩, hS, ⟨P⟩, hmix⟩ := rectangular_section_six_inputs H U μ hμ hlim
    hN₀ hB hc hb hb₁ hexplore hp hβ hcross harm
  rw [show D = plane.model from he.symm]
  obtain ⟨T₀, C, hT, hC, h⟩ := exists_planar_spatial_scale plane S hS P hmix
  exact ⟨T₀, C, hT, hC, h, fun _ => tendstoUniformlyOn_planarSpatialScale_ratio plane S hS P hmix T₀,
    tendsto_planarSpatialScale_height plane S hS P hmix T₀,
    fun _ hA => ⟨tendsto_planarSpatialScale_dyadic plane S hS P hmix T₀ hA,
      tendstoUniformlyOn_planarSpatialScale_dyadic plane S hS P hmix T₀ hA⟩⟩

/-- Corollary 1.2 on the rectangular torus limit. We prove entrywise
convergence, the limit for the trace and the bounds in time and in the
Laplace variable for the original walk started at the origin. -/
theorem rectangular_annealed_second_moments :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    (∀ T₀ : ℝ, NormalizedIdentityCovariance D (planarAmplitude D T₀) 0 ∧
      Tendsto (fun T : ℝ≥0 => (planarSpatialScale D T₀ T)⁻¹ ^ 2 *
        fullPlaneAnnealedSecondMoment D 0 (T : ℝ)) atTop (𝓝 2)) ∧
      MainMomentStatement (fullPlaneAnnealedSecondMoment D 0) := by
  intro D
  obtain ⟨plane, he, ⟨S⟩, hS, ⟨P⟩, hmix⟩ := rectangular_section_six_inputs H U μ hμ hlim
    hN₀ hB hc hb hb₁ hexplore hp hβ hcross harm
  rw [show D = plane.model from he.symm]
  have hcov := planar_normalized_identity_covariance plane S hS P hmix
  constructor
  · intro T₀
    refine ⟨hcov T₀, ?_⟩
    simpa only [paperSpatialScale_planarAmplitude] using
      tendsto_normalizedFullPlaneAnnealedSecondMoment _ _ _ (hcov T₀)
  · obtain ⟨B', hB', h⟩ := exists_planar_real_energy_bounds plane S hS P hmix
    obtain ⟨R, hR⟩ := eventually_atTop.1 h
    obtain ⟨c', C', t, hc', hC', hscale⟩ :=
      eventual_transverseSpatialScale_sq_bounds_of_log (planarCumulativeEnergy plane.model)
        (R := R) (inv_pos.mpr hB') hB' (fun r hr =>
          ⟨(inv_mul_le_iff₀ hB').2 (hR r hr).2.1, (hR r hr).2.2⟩)
    refine mainMomentStatement_fullPlane_of_normalizedIdentityCovariance _ _ _
      (T₀ := max 0 t) hc' hC' ?_ (hcov 0)
    intro T hT
    obtain ⟨ht, ht'⟩ := max_le_iff.mp hT
    change c' * _ ≤ planarSpatialScale plane.model 0 T ^ 2 ∧
      planarSpatialScale plane.model 0 T ^ 2 ≤ C' * _
    rw [planarSpatialScale_eq _ ht ht]
    exact hscale T ht'

/-- Theorem 1.1 on the rectangular torus limit. We choose a single
deterministic scale for the quenched limit, the annealed limit and the
covariance in Corollary 1.2. In addition to the inputs of Section 6 we
assume the martingale functional central limit theorem of Whitt. -/
theorem rectangular_quenched_invariance_principle
    (hWhitt : ∃ M, WhittPlanarFCLT M) :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ∃ T₀ C : ℝ, 2 ≤ T₀ ∧ 1 < C ∧
      (∀ T : ℝ, 2 ≤ T → 0 < planarSpatialScale D T₀ T ∧
        C⁻¹ * Real.sqrt T * Real.log T ^ (1 / 4 : ℝ) ≤ planarSpatialScale D T₀ T ∧
        planarSpatialScale D T₀ T ≤ C * Real.sqrt T * Real.log T ^ (1 / 4 : ℝ)) ∧
      InfiniteHorizonQIP D (planarSpatialScale D T₀) ∧
      qip D (planarAmplitude D T₀) := by
  intro D
  obtain ⟨plane, he, ⟨S⟩, hS, ⟨P⟩, hmix⟩ := rectangular_section_six_inputs H U μ hμ hlim
    hN₀ hB hc hb hb₁ hexplore hp hβ hcross harm
  rw [show D = plane.model from he.symm]
  obtain ⟨T₀, C, hT, hC, h⟩ := exists_planar_spatial_scale plane S hS P hmix
  obtain ⟨M, whitt⟩ := hWhitt
  have hq := planar_invariance_principle plane S hS P hmix M whitt T₀
  exact ⟨T₀, C, hT, hC, h,
    infiniteHorizonQIP_of_qip hq (paperSpatialScale_planarAmplitude plane.model T₀), hq⟩

end SquareIce.FiniteCell.ShortInterval
