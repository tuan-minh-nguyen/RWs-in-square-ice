import SquareIce.Analysis.Occupation.LocalExtension
import SquareIce.Analysis.Occupation.LocalMoments
import SquareIce.Analysis.Occupation.LocalPotential
import SquareIce.Analysis.Occupation.LocalScales

/-! # Proposition 6.12. Local energy densities and currents

We work at the least dyadic cutoff of Proposition 6.9. On the square we
average over the arrows and the checkerboard phase. On the lattice we
also average over the uniform grid offset. We prove both divergence
identities separately in `planar_cell_divergence` and `planar_local_divergence`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.O3LocalDependence
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.Analysis.RealPlanarTransverseScale

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- The six estimates and the determination of the two base densities by
local arrows. Here `s` is the square root of the transverse energy and
`δ` is the negative power of the logarithm of the side. -/
def PlanarLocalEstimates (D : StationaryModel) {r : ℕ} (hr : 0 < r) (R s C δ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  let U := smallSquare r hr
  let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
  let G := planarAugmentedFaceField R
  let μ := (law D).prod (offsetLaw U)
  let P := pair p (s • p)
  let d := augmentedLocalVertexValue G U (fun f => canonicalEnergyDensity U f P)
  let e := augmentedLocalVertexValue G U (fun f => canonicalDifferenceDensity U f P s)
  let bd := augmentedLocalVertexValue G U (fun f => cellBaseEnergyDensity U f P)
  let bg := augmentedLocalVertexValue G U (fun f => cellBaseResidualDensity U f P s)
  let Vd := augmentedLocalEdgeValue G U (fun f => canonicalEnergyCurrent U f P)
  let Vg := augmentedLocalEdgeValue G U (fun f => canonicalResidualCurrent U f P s)
  (∀ x : Lattice,
    (∫ a, e a x ∂μ) ≤ C * δ ∧
    |(∫ a, d a x ∂μ) - 2 * s * ‖p‖ ^ 2| ≤ C * s * δ ∧
    (∫ a, bd a x ^ 2 ∂μ) + (∫ a, bg a x ^ 2 ∂μ) ≤ C * s ^ 8 ∧
    ((∫ a, Vd 0 a x ^ 2 ∂μ) + (∫ a, Vd 1 a x ^ 2 ∂μ)) +
      ((∫ a, Vg 0 a x ^ 2 ∂μ) + (∫ a, Vg 1 a x ^ 2 ∂μ)) ≤ C * (r : ℝ) ^ 2 * s ^ 14) ∧
  (∫ ω, let FJ := localPrimalMinimizer U 1 one_pos (g.toFun ω) P
        fourthEnergy U (WithLp.fst FJ) +
          fourthEnergy U (FiniteCell.residual 1 (streamOperator U (g.toFun ω)) FJ)
    ∂law D) ≤ C * (r : ℝ) ^ 2 * s ^ 8 ∧
  (∫ ω, ‖(localPotential U 1 one_pos (g.toFun ω) P).1‖ ^ 8 ∂law D) ^ (1 / 8 : ℝ) ≤
    C * r * s ^ 3 ∧
  ∀ (θ : GridOffset U) (σ : Phase) {ω η : Environment}, BoxArrowAgreement (7 * ⌈R⌉₊) ω η →
    bd ((ω, σ), θ) 0 = bd ((η, σ), θ) 0 ∧ bg ((ω, σ), θ) 0 = bg ((η, σ), θ) 0

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model)

include S hS

/-- We transfer the two cell second moments to all lattice vertices and
edges, and evaluate the two means on the normalized datum. All constants
are uniform in the radius, side, direction and error. -/
theorem exists_planar_local_estimates_of_matrix {K M : ℝ} (hK : 0 < K) (hM : 1 ≤ M) :
    ∃ C : ℝ, M ≤ C ∧ ∀ {r : ℕ} (hr : 0 < r) (R s δ : ℝ),
      (r : ℝ) ≤ R → 1 ≤ s → Real.log (2 + R) ≤ K * s ^ 2 → 0 ≤ δ →
      let U := smallSquare r hr
      let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
      let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (g.toFun ω) 1 one_pos
        (Real.sqrt s)⁻¹ i j ∂law plane.model
      ‖B - 1‖ ≤ M * δ → ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ 2 →
        PlanarLocalEstimates plane.model hr R s C δ p := by
  obtain ⟨A, hA, ha⟩ := exists_planarCellBaseDensities_sq_bound S hS K hK.le
  obtain ⟨V, hV, hv⟩ := exists_planarCellCurrentSq_bound S hS K hK.le
  obtain ⟨F, hF, hf⟩ := exists_planarLocalPrimalResidual_fourth_bound S hS K hK.le
  obtain ⟨T, hT, ht⟩ := exists_planarCellPotentialMaxSq_four_bound S hS K hK.le
  let C := 8 * M + A + V + F + (1 + T)
  have hc : 8 * M ≤ C := by dsimp only [C]; linarith
  have ha' : A ≤ C := by dsimp only [C]; linarith
  have hv' : V ≤ C := by dsimp only [C]; linarith
  have hf' : F ≤ C := by dsimp only [C]; linarith
  have ht' : 1 + T ≤ C := by dsimp only [C]; linarith
  refine ⟨C, by linarith only [hc, hM], ?_⟩
  intro r hr R s δ hR hs hlog hδ U g B hB p hp
  let P := pair p (s • p)
  have hs₀ := zero_lt_one.trans_le hs
  have h₁ : ‖WithLp.fst P‖ ≤ 2 := hp
  have h₂ : ‖WithLp.snd P‖ ≤ 2 * s := by
    change ‖s • p‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs₀, mul_comm]
    exact mul_le_mul_of_nonneg_right hp hs₀.le
  have hU : U.m = U.n := rfl
  refine ⟨?_, ?_, ?_, fun θ σ _ _ h => planar_local_base_agreement R U hU hR P s θ σ h⟩
  · intro x
    obtain ⟨he, hd⟩ := planar_local_density_means plane hr R hs₀ p x hB
    have hε : 2 * (M * δ) * ‖p‖ ^ 2 ≤ C * δ := by
      calc
        _ ≤ 2 * (M * δ) * 2 ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hp 2) (by positivity)
        _ = 8 * M * δ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc hδ
    refine ⟨he.trans hε, hd.trans ((mul_le_mul_of_nonneg_left hε hs₀.le).trans_eq (by ring)),
      (planar_extended_base_density_sq_le plane.model R U P s x).trans ?_,
      (planar_extended_current_sq_le plane.model R U P s x).trans ?_⟩
    · exact (ha R U P s hU hR hs hlog h₁ h₂).trans (mul_le_mul_of_nonneg_right ha' (by positivity))
    · exact (hv R U P s hU hR hs hlog h₁ h₂).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hv' (sq_nonneg _)) (by positivity))
  · let Φ (f : Face U → ℝ) :=
      let FJ := localPrimalMinimizer U 1 one_pos f P
      fourthEnergy U (WithLp.fst FJ) + fourthEnergy U (FiniteCell.residual 1 (streamOperator U f) FJ)
    have he := hf R U P s hU hR hs hlog h₁ h₂
    rw [planar_offset_mean_eq plane.model R U Φ,
      show area U = (r : ℝ) ^ 2 by rw [sq]; rfl] at he
    exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_right hf' (sq_nonneg _))
      (pow_le_pow_right₀ hs (by decide)) (by positivity) (by positivity))
  · have h := planar_localPotential_eighth_le plane.model U R P hT.le hs
      (ht R U P s hU hR hs hlog h₁ h₂)
    rw [planar_offset_mean_eq plane.model R U (fun f => ‖(localPotential U 1 one_pos f P).1‖ ^ 8)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' (by positivity))
      (by positivity))

/-- Proposition 6.12, with the operator norm estimate of Proposition 6.9
on the very same sequence of cells. We take a single constant for all
admissible vectors and all sufficiently large triadic sides. -/
theorem exists_planar_local_estimates (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model) :
    ∃ x : ℕ, 1 ≤ x ∧ ∃ C C₀ a : ℝ, 1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < a ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        let r : ℕ := 3 ^ k
        let s := Real.sqrt (planarCumulativeEnergy plane.model r)
        1 ≤ s ∧ ∃ R : ℝ,
          IsLeast {v : ℝ | (∃ m : ℕ, v = 2 ^ m) ∧ C₀ * r * s ^ x ≤ v} R ∧
          (r : ℝ) ≤ R ∧
          let U := smallSquare r (by positivity)
          let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
          let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (g.toFun ω) 1 one_pos
            (Real.sqrt s)⁻¹ i j ∂law plane.model
          ‖B - 1‖ ≤ C * Real.log r ^ (-a) ∧
          ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ 2 →
            PlanarLocalEstimates plane.model (r := r) (by positivity) R s C (Real.log r ^ (-a)) p := by
  obtain ⟨x, hx, M, J, a, hM, hJ, ha, i, hi⟩ := exists_planar_rate_one plane S hS P hmix
  obtain ⟨K, hK, j, hj⟩ := exists_planar_local_scale_bounds plane S hS P hmix x hJ
  obtain ⟨C, hC, he⟩ := exists_planar_local_estimates_of_matrix plane S hS hK hM
  refine ⟨x, hx, C, J, a, hM.trans hC, hJ, ha, max i j, ?_⟩
  intro k hk r s
  obtain ⟨_, R, hR, hB, _⟩ := hi k ((le_max_left _ _).trans hk)
  obtain ⟨hs, hrR, hl⟩ := hj k ((le_max_right _ _).trans hk) R hR
  have hr : 0 < r := by dsimp only [r]; positivity
  have hδ : 0 ≤ Real.log r ^ (-a) :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hr : 1 ≤ (r : ℝ))) _
  exact ⟨hs, R, hR, hrR, hB.trans (mul_le_mul_of_nonneg_right hC hδ),
    he hr R s _ hrR hs hl hδ hB⟩

end
end SquareIce.FiniteCell.ShortInterval
