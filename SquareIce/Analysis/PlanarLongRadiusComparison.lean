import SquareIce.Analysis.PlanarLongLeading
import SquareIce.Analysis.PlanarLongIntermediateScales
import SquareIce.Analysis.PlanarLongTrialEdgeBounds
import SquareIce.Analysis.PlanarLongTrialMeasurability
import SquareIce.Analysis.PlanarLongInsertionBound
import SquareIce.Analysis.PlanarLongBlockDefect

/-! # Proposition 6.2. Comparison over a long radius interval -/

set_option autoImplicit false
set_option maxHeartbeats 2900000

open MeasureTheory Set InnerProductSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial PhaseAugmented PhaseAugmented.StreamResolvent
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing
open SquareIce.Components SquareIce.TorusLimit
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.Analysis.RealPlanarRadiusSpectral SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.RealRadiusCutoffSpectral
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
open SquareIce.Analysis.O3WideCorrectorMacroMoments
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.Analysis.NonperiodicWalkEnergy SquareIce.Analysis.O2AveragingWeights
open SquareIce.Analysis.O2ActualBandLowFrequency O2StationaryComparison

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- Proposition 6.2 for the planar cutoff fields. The exponent can be
chosen arbitrarily large. All constants precede the choice of the two
squares, the dyadic radii and the microscopic coefficient. -/
theorem exists_planar_long_radius_comparison_uniform
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice plane.model.π)
    (hcross : O1AECount.AEInterface plane.model E) (hS : CoherentE3Input plane.model)
    (P : ActualUniformDKKLMCircuitInput plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ {c₁ C₁ : ℝ}, 0 < c₁ → 0 < C₁ →
      ∃ x₀ : ℕ, ∀ x ≥ x₀, ∃ C M s₀ : ℝ, 0 < C ∧ 0 < M ∧ 1 ≤ s₀ ∧
      ∀ (k n k' l : ℕ) {ν : ℝ} (hν : 1 ≤ ν),
        let r : ℕ := 3 ^ k
        let R : ℝ := 2 ^ n
        let L : ℕ := 3 ^ k'
        let R' : ℝ := 2 ^ l
        let h := Real.log (R' / R)
        let Q := smallSquare r (by positivity)
        let U := smallSquare L (by positivity)
        let hν₀ := zero_lt_one.trans_le hν
        let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) Q 0
        let g' := cellData (Iic (R' - 2)) ⌈R'⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R'])) U 0
        let A : Mat := fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) ν hν₀ i j ∂law plane.model
        let s := (A 2 2)⁻¹
        let d := 2 * (A 0 0 * A 2 2 - 1)
        let A' : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (g'.toFun ω) ν hν₀
          (Real.sqrt s)⁻¹ i j ∂law plane.model
        s₀ ≤ s → d ≤ 1 / 4 →
        c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R → 1 + Real.log R ≤ C₁ * s ^ 2 →
        s ^ x / 10 ≤ R / r → R / r ≤ 10 * s ^ x →
        s ^ x ≤ R' / L → R' / L < 2 * s ^ x →
        M * Real.log s ≤ h → h ≤ 2 * s ^ (7 / 4 : ℝ) →
        ∃ V : ℝ, c₀ * h ≤ V ∧ V ≤ C₀ * h ∧
          let t := V / s ^ 2
          ‖A' - Matrix.diagonal ![1 + t, 1 + t, (1 + t)⁻¹, (1 + t)⁻¹]‖ ≤
            C * (d + h ^ 2 / s ^ 4 + Real.log s / (ν * s)) := by
  let D := plane.model
  have hf := RealPlanarRadiusCutoff.ae_finiteComponentAt_of_source S
  obtain ⟨a, ha⟩ := exists_nat_gt (max 1 (3296 / S.beta))
  have ha₁ : 1 ≤ a := by exact_mod_cast (le_max_left _ _).trans ha.le
  have haβ : 3296 ≤ (a : ℝ) * S.beta := (div_le_iff₀ S.beta_pos).1 ((le_max_right _ _).trans ha.le)
  obtain ⟨c₀, C₀, hc₀, hC₀, hleading⟩ :=
    exists_uniform_planar_leading_bounds S E hcross hS P a ha₁ (by linarith only [haβ])
  refine ⟨c₀, C₀, hc₀, hC₀, ?_⟩
  intro c₁ C₁ hc₁ hC₁
  refine ⟨2 * a + 9, ?_⟩
  intro x hx
  have hx₁ : 1 ≤ x := by omega
  have hxβ : 3296 ≤ (x : ℝ) * S.beta :=
    haβ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show a ≤ x by omega)) S.beta_pos.le)
  obtain ⟨s₅, M₂, _, _, hlead⟩ := hleading x 10 hc₁
  obtain ⟨_, C, s₁, M₁, _, hC, hs₁, hM₁, hcmp⟩ :=
    exists_planar_long_matrix_estimate_with_insertion_errors plane S E hcross hS P a ha₁
      (by linarith only [haβ]) x 4 10 le_rfl (by norm_num) hc₁
  obtain ⟨_, H, M, s₂, hH, hM, hs₂, hmix'⟩ :=
    exists_integral_planarUpperQuadratic_sub_mean_le S E hcross hS hf hmix x hx₁ hxβ hc₁ hC₁
      (zero_lt_one.trans_le hM₁)
  obtain ⟨K, s₃, hK, hs₃, hscale⟩ := exists_planar_long_intermediate_scales x hx₁ hc₁ hC₁
  obtain ⟨B, hB, n₀, _, hedge⟩ := exists_planar_trial_edge_bounds S E hcross hS a ha₁
    (by linarith only [haβ]) (K := K + 2) (by positivity)
  obtain ⟨s₄, _, hindex⟩ := exists_planar_long_dyadic_threshold hc₁ n₀
  obtain ⟨G, hG, hblock⟩ := exists_planar_block_moment_and_insertionDefect_le S E hcross hS hf hK hK hK
  let T := 2 * (H * (G * B) ^ 2) + 2 * (G * B ^ 2)
  let C' := 4 * (4 + 4 * C + T)
  let s₀ := max s₁ (max s₂ (max s₃ (max s₄ (Real.exp 1))))
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hC' : C ≤ C' := by dsimp only [C']; linarith only [hT, hC]
  refine ⟨C', max M M₂, max s₀ s₅, hC.trans_le hC', hM.trans_le (le_max_left _ _),
    (by norm_num : (1 : ℝ) ≤ 12).trans (hs₁.trans
      ((le_max_left _ _).trans (le_max_left _ _))), ?_⟩
  intro k n k' l ν hν r R L R' h Q U hν₀ g g' A s d A' hs hd hlo hhi hr₀ hr₁ hL₀ hL₁ hh₀ hh₁
  obtain ⟨hs, hs₅'⟩ := max_le_iff.mp hs
  simp only [s₀, max_le_iff] at hs
  have hr : 0 < r := by positivity
  have hL : 0 < (L : ℝ) := by positivity
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨hνs, hd₀, hA⟩ := planar_long_old_mean plane hr R hν₀
  change ν ≤ s at hνs
  change 0 ≤ d at hd₀
  have h₁ := hν.trans hνs
  have h₀ := zero_lt_one.trans_le h₁
  have hlog := (Real.le_log_iff_exp_le h₀).2 hs.2.2.2.2
  have hh₀' := (mul_le_mul_of_nonneg_right (le_max_left M M₂) (zero_le_one.trans hlog)).trans hh₀
  have hh := (mul_nonneg hM.le (zero_le_one.trans hlog)).trans hh₀'
  obtain ⟨i, j, n₁, hk', hn, hnl, hL', _, _, hlow, hupp, _, hhalf, hlen, hupper⟩ :=
    hmix' k k' n l hν hνs hs.2.1 hd₀ hd hlo hhi hr₀ hr₁ hL₁ hh₀' hA
  let N : ℕ := 3 ^ i
  let W : ℕ := 3 ^ j
  let R₁ : ℝ := 2 ^ n₁
  let h' := Real.log (R' / R₁)
  have hN : 0 < N := by positivity
  have hW : 0 < W := by positivity
  have hR₁ : R ≤ R₁ := pow_le_pow_right₀ (by norm_num) hn
  have hR' : R₁ ≤ R' := pow_le_pow_right₀ (by norm_num) hnl
  obtain ⟨hr₄, hrR, hlogL, hband, hcard, hratio, _, hscale₁, hh', hl⟩ :=
    hscale hN hr hs.2.2.1 hR hR₁ hR' hlo hhi hr₁ hlow hh₁
  have hk : (3 : ℕ) ^ (k + i) = N * r := by rw [pow_add, Nat.mul_comm]
  have hRk : R₁ / ((3 : ℕ) ^ (k + i) : ℕ) ≤ 10 * s ^ x := by
    rw [hk]
    exact hupp.le.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  obtain ⟨m, w, _, hnm, hml, hm₀, hm, hw, hwidth, _, _, hmat⟩ :=
    hcmp (k + i) k' n₁ l hν₀ (by omega) hs.1 hd₀ (by linarith only [hd])
      hscale₁ hRk hL₀ hL₁ hlen (hh'.trans hh₁)
  let μ := (L : ℝ)⁻¹ ^ 2 * s ^ (4 * 4)
  let ψ := ∑ p ∈ Finset.Ico n₁ m, ∑ z ∈ covarianceBox ⌊averagingRadius a p⌋₊,
    weights ⌊averagingRadius a p⌋₊ z • translateLp D 2 z (planarDyadicObservable D p)
  let V := transverseEnergy D ψ / 2
  have hh'₀ : 0 ≤ h' := (div_nonneg hh (by norm_num : (0 : ℝ) ≤ 2)).trans hhalf
  obtain ⟨hV, hV'⟩ := hlead hs₅' hlog hL hscale₁ hnm hml hm₀ hL₁
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hlog)).trans hh₀) hhalf hh'
  refine ⟨V, hV, hV', ?_⟩
  let Q' := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
  let v := comparisonV D 2 μ ψ 1 0
  let u := comparisonW D 2 μ ψ 1 0
  let f (ω : Ω) := smoothCutoffGradient Q' w (fun z => spatialReal D v z ω)
  let j₀ (ω : Ω) := smoothCutoffCurl Q' w (fun z => spatialReal D u z ω)
  let e := constantField Q' ![1, 0]
  let t := (Real.sqrt s)⁻¹
  let err := planarInsertionError D hW hN hr hnl hν₀ s d
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  have hNr : 2 ≤ ((N * r : ℕ) : ℝ) := by
    have hNr' : (r : ℝ) ≤ ((N * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left r hN
    linarith only [hr₄, hNr']
  have hRx : ((N * r : ℕ) : ℝ) * s ^ x ≤ 10 * (2 : ℝ) ^ n₁ := by
    rw [mul_comm]
    exact ((le_div_iff₀ (by positivity : 0 < ((N * r : ℕ) : ℝ))).mp hlow).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨hind, hcount⟩ := planar_trial_index_bounds hnm hml h₁ hK (hl l rfl)
  have hedge' := hedge n₁ (hindex hs.2.2.2.1 hscale₁) m hnm hW hN hr
    (x := x) (B := 4) (d := 10) h₁ hL hw hx (by norm_num) hNr hind hRx hm hcount hwidth
  obtain ⟨hdis, hsub⟩ := planar_long_upper_intervals n₁ l
  have hz := hupper (fun i : ↥(Finset.Ico n₁ l) => Ioc ((2 : ℝ) ^ i.val) (2 ^ (i.val + 1)))
    (fun i => ⌈(2 : ℝ) ^ (i.val + 1)⌉₊) (fun i => planarDyadicRadius_preimage_subset i.val)
    hdis hsub
  have herr (F J : Ω → EdgeField Q')
      (htrial : (F = (fun _ => t • e) ∧ J = (fun ω => t • j₀ ω)) ∨
        (F = (fun ω => t • (s⁻¹ • f ω)) ∧ J = (fun _ => Real.sqrt s • e))) :
      err F J ≤ T * (Real.log s / (ν * s)) := by
    obtain ⟨hF, hJ, hF', hJ'⟩ := hedge' F J htrial
    have hF₂ : MemLp F 2 (law D) :=
      memLp_edgeField_two_of_coordinates Q' F (fun a => (hF a).1.mono_exponent (by norm_num))
    have hJ₂ : MemLp J 2 (law D) :=
      memLp_edgeField_two_of_coordinates Q' J (fun a => (hJ a).1.mono_exponent (by norm_num))
    obtain ⟨hP, hZ, hZ', hdef⟩ := hblock hW hN hr (hR.trans hR₁) hR'
      (show R' - 2 ≤ (⌈R'⌉₊ : ℝ) + 1 by linarith [Nat.le_ceil R']) hν hνs hr₄ hrR
      hlogL hband hcard hratio (by linarith only [hxβ]) hB.le F J hF hJ hF' hJ'
    have hmeas := planar_trial_upper_block_data hW hN hr D hnl hml a w s hμ F J htrial
    have hcenter := hz _ (mul_nonneg hG.le hB.le) hZ hZ' hmeas
    rw [mul_right_comm H] at hcenter
    exact planarInsertionError_le hW hN hr hnl (d := d) hν hνs hlog
      (A := H * (G * B) ^ 2) (B := G * B ^ 2) (by positivity) (by positivity)
      hF₂ hJ₂ hP hcenter hdef
  have hp := herr _ _ (Or.inl ⟨rfl, rfl⟩)
  have hq := herr _ _ (Or.inr ⟨rfl, rfl⟩)
  have hfin := planar_long_final_bound hν hνs hd₀ hh'₀ hh' hC.le hT hp hq
  have hnorm := hmat hW hN hr hL'.symm
  let mean (V : Rect) : Mat :=
    let G' := cellData (Iic (R' - 2)) ⌈R'⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R'])) V 0
    fun i j => ∫ ω, normalizedCellMatrix4 V (G'.toFun ω) ν hν₀ t i j ∂law D
  have hU : U = Q' := by
    change partitionSquare (3 ^ k') _ = partitionSquare ((3 ^ j * 3 ^ i) * (3 ^ k)) _
    simp only [partitionSquare, hL']
  have hmean : A' = mean Q' := congrArg mean hU
  rw [hmean]
  exact hnorm.trans hfin

/-- Proposition 6.2 with one upper constant for the two estimates. -/
theorem exists_planar_long_radius_comparison_of_balanced_limit
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice plane.model.π)
    (hcross : O1AECount.AEInterface plane.model E) (hS : CoherentE3Input plane.model)
    (P : ActualUniformDKKLMCircuitInput plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀, ∃ c C M s₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < M ∧ 1 ≤ s₀ ∧
      ∀ (k n k' l : ℕ) {ν : ℝ} (hν : 1 ≤ ν),
        let r : ℕ := 3 ^ k
        let R : ℝ := 2 ^ n
        let L : ℕ := 3 ^ k'
        let R' : ℝ := 2 ^ l
        let h := Real.log (R' / R)
        let Q := smallSquare r (by positivity)
        let U := smallSquare L (by positivity)
        let hν₀ := zero_lt_one.trans_le hν
        let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) Q 0
        let g' := cellData (Iic (R' - 2)) ⌈R'⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R'])) U 0
        let A : Mat := fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) ν hν₀ i j ∂law plane.model
        let s := (A 2 2)⁻¹
        let d := 2 * (A 0 0 * A 2 2 - 1)
        let A' : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (g'.toFun ω) ν hν₀
          (Real.sqrt s)⁻¹ i j ∂law plane.model
        s₀ ≤ s → d ≤ 1 / 4 →
        c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R → 1 + Real.log R ≤ C₁ * s ^ 2 →
        s ^ x / 10 ≤ R / r → R / r ≤ 10 * s ^ x →
        s ^ x ≤ R' / L → R' / L < 2 * s ^ x →
        M * Real.log s ≤ h → h ≤ 2 * s ^ (7 / 4 : ℝ) →
        ∃ V : ℝ, c * h ≤ V ∧ V ≤ C * h ∧
          let t := V / s ^ 2
          ‖A' - Matrix.diagonal ![1 + t, 1 + t, (1 + t)⁻¹, (1 + t)⁻¹]‖ ≤
            C * (d + h ^ 2 / s ^ 4 + Real.log s / (ν * s)) := by
  obtain ⟨c, C₀, hc, hC₀, hu⟩ := exists_planar_long_radius_comparison_uniform plane S E hcross hS P hmix
  obtain ⟨x₀, hx⟩ := hu hc₁ hC₁
  refine ⟨x₀, fun x h => ?_⟩
  obtain ⟨C, M, s₀, hC, hM, hs₀, hcmp⟩ := hx x h
  refine ⟨c, max C₀ C, M, s₀, hc, lt_of_lt_of_le hC₀ (le_max_left _ _), hM, hs₀, ?_⟩
  intro k n k' l ν hν r R L R' h Q U hν₀ g g' A s d A' hs hd hlo hhi hr₀ hr₁ hL₀ hL₁ hh₀ hh₁
  obtain ⟨V, hV, hV', hmat⟩ := hcmp k n k' l hν hs hd hlo hhi hr₀ hr₁ hL₀ hL₁ hh₀ hh₁
  have hl := Real.log_nonneg (hs₀.trans hs)
  have hpos := (mul_nonneg hM.le hl).trans hh₀
  have hd₀ : 0 ≤ d := (planar_long_old_mean plane (show 0 < r by positivity) R hν₀).2.1
  have hs' := zero_lt_one.trans_le (hs₀.trans hs)
  exact ⟨V, hV, hV'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos),
    hmat.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (show 0 ≤ d + h ^ 2 / s ^ 4 + Real.log s / (ν * s) by positivity))⟩

end
end SquareIce.FiniteCell.ShortInterval
