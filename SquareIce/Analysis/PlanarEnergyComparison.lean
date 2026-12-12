import SquareIce.Analysis.PlanarEnergyIncrement
import SquareIce.Analysis.PlanarLongRadiusComparison

/-! # The leading term in the long comparison and the transverse energy increment -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory Set InnerProductSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.Components SquareIce.TorusLimit
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.Analysis.RealPlanarRadiusSpectral SquareIce.Analysis.RealRadiusCutoffSpectral
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.Analysis.NonperiodicWalkEnergy SquareIce.Analysis.O2AveragingWeights
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem projected_norm_sq_sub_le {V W : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup W] (P : V → W) (u v : V)
    (hsub : P (u - v) = P u - P v) (hP : ∀ w, ‖P w‖ ^ 2 ≤ 16 * ‖w‖ ^ 2) :
    |‖P u‖ ^ 2 - ‖P v‖ ^ 2| ≤ 16 * ‖u - v‖ * (‖u‖ + ‖v‖) := by
  have h (w : V) : ‖P w‖ ≤ 4 * ‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    linarith only [hP w]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖P u‖ + ‖P v‖)]
  have hd := abs_norm_sub_norm_le (P u) (P v)
  rw [← hsub] at hd
  calc
    _ ≤ (4 * ‖u‖ + 4 * ‖v‖) * (4 * ‖u - v‖) :=
      mul_le_mul (add_le_add (h u) (h v)) (hd.trans (h _)) (by positivity) (by positivity)
    _ = _ := by ring

/-- We estimate the difference of the two squared projection norms
before summing over the coordinate vectors. -/
theorem abs_transverseEnergy_sub_le (D : StationaryModel) (u v : phaseH D) :
    |transverseEnergy D u - transverseEnergy D v| ≤ 32 * ‖u - v‖ * (‖u‖ + ‖v‖) := by
  let W := (forwardGradient D).range.topologicalClosure
  let P (w : phaseH D) := W.starProjection (streamCurrentOne D w)
  let Q (w : phaseH D) := W.starProjection (streamCurrentTwo D w)
  have h (w : phaseH D) : ‖P w‖ ^ 2 + ‖Q w‖ ^ 2 ≤ 16 * ‖w‖ ^ 2 :=
    transverseEnergy_le_sixteen_norm_sq D w
  have hp : P (u - v) = P u - P v := by
    dsimp only [P]
    rw [← map_sub]
    congr 1
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [map_sub]
    abel
  have hq : Q (u - v) = Q u - Q v := by
    dsimp only [Q]
    rw [← map_sub]
    congr 1
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [map_sub]
    abel
  have hp' := projected_norm_sq_sub_le P u v hp
    (fun w => (le_add_of_nonneg_right (sq_nonneg _)).trans (h w))
  have hq' := projected_norm_sq_sub_le Q u v hq
    (fun w => (le_add_of_nonneg_left (sq_nonneg _)).trans (h w))
  change |(‖P u‖ ^ 2 + ‖Q u‖ ^ 2) - (‖P v‖ ^ 2 + ‖Q v‖ ^ 2)| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hp' hq').trans_eq (by ring))

/-- Regularization changes the energy of the intermediate interval by a
bounded amount, uniformly over the length of the comparison. -/
theorem exists_planar_intermediate_energy_bound
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (a : ℕ) (ha : 1 ≤ a) (hap : 16 ≤ (a : ℝ) * S.beta) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ {n i m l : ℕ} {s : ℝ},
      N ≤ n → n ≤ i → i ≤ m → m ≤ l → 1 ≤ s → s ≤ (n : ℝ) →
      Real.log ((2 : ℝ) ^ l / 2 ^ n) ≤ 2 * s ^ (7 / 4 : ℝ) →
      let u := ∑ j ∈ Finset.Ico i m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
        weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
      |transverseEnergy D u - (planarCumulativeEnergy D (2 ^ m) -
        planarCumulativeEnergy D (2 ^ i))| ≤ C := by
  obtain ⟨B, hB, N, _, hnorm⟩ := exists_planar_cutoffTrial_norm_bounds S E hcross hS a ha hap
  let K := 2 + 2 / Real.log 2
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨64 * B ^ 2 * Real.sqrt K, by positivity, N, ?_⟩
  intro n i m l s hn hni him hml hs hsn hh u
  have hs₀ := zero_lt_one.trans_le hs
  have hsi : s ≤ (i : ℝ) := hsn.trans (by exact_mod_cast hni)
  have hlen : Real.log ((2 : ℝ) ^ l / 2 ^ n) ≤ 2 * s ^ 2 := hh.trans
    (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (7 / 4 : ℝ) ≤ 2)).trans_eq
        (Real.rpow_two s)) (by norm_num))
  have hcnt : 2 + ((m - i : ℕ) : ℝ) ≤ K * s ^ 2 := by
    refine le_trans ?_ (dyadic_count_le (hni.trans (him.trans hml)) (one_le_pow₀ hs) hlen)
    exact add_le_add le_rfl (by exact_mod_cast (show m - i ≤ l - n by omega))
  have hroot := Real.sqrt_le_sqrt hcnt
  rw [Real.sqrt_mul hK.le, Real.sqrt_sq hs₀.le] at hroot
  obtain ⟨hu, _, hv, _, _, hd⟩ := hnorm (hn.trans hni) him le_rfl
  have hd' : ‖dyadicInterval D i m - u‖ ≤ B / s :=
    hd.trans (div_le_div_of_nonneg_left hB.le hs₀ hsi)
  have hsum : ‖dyadicInterval D i m‖ + ‖u‖ ≤ 2 * (B * (Real.sqrt K * s)) := by
    rw [two_mul]
    exact add_le_add (hv.trans (mul_le_mul_of_nonneg_left hroot hB.le))
      (hu.trans (mul_le_mul_of_nonneg_left hroot hB.le))
  have he : planarCumulativeEnergy D (2 ^ m) - planarCumulativeEnergy D (2 ^ i) =
      transverseEnergy D (dyadicInterval D i m) :=
    (planarCumulativeEnergy_sub S hS (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) him)).1
  rw [he, abs_sub_comm]
  refine (abs_transverseEnergy_sub_le D _ _).trans ?_
  calc
    _ ≤ 32 * (B / s) * (2 * (B * (Real.sqrt K * s))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd' (by norm_num)) hsum (by positivity) (by positivity)
    _ = _ := by field_simp; ring
private theorem planar_energy_end_intervals
    {D : StationaryModel} {J H B s L V : ℝ} {n i m l x b : ℕ}
    (hJ : 0 < J) (hB : 0 < B)
    (hinc : ∀ {r R : ℝ}, 1 ≤ r → r ≤ R →
      |planarCumulativeEnergy D R - planarCumulativeEnergy D r| ≤ J * (1 + Real.log (R / r)))
    (hni : n ≤ i) (hml : m ≤ l) (hs : 0 < s) (hlog : 1 ≤ Real.log s) (hL : 0 < L)
    (hgap : Real.log ((2 : ℝ) ^ i / 2 ^ n) ≤ H * Real.log s)
    (hm : L / s ^ b / 2 ≤ (2 : ℝ) ^ m) (hratio : (2 : ℝ) ^ l / L < 2 * s ^ x)
    (hmid : |V - (planarCumulativeEnergy D (2 ^ m) - planarCumulativeEnergy D (2 ^ i))| ≤ B) :
    |2 * (V / 2) - (planarCumulativeEnergy D (2 ^ l) - planarCumulativeEnergy D (2 ^ n))| ≤
      (B + J * (2 + H + (Real.log 4 + (x : ℝ) + b))) * Real.log s := by
  have htail : Real.log ((2 : ℝ) ^ l / 2 ^ m) ≤
      (Real.log 4 + (x : ℝ) + b) * Real.log s := by
    have hq : (2 : ℝ) ^ l / 2 ^ m ≤ 4 * s ^ x * s ^ b := by
      rw [div_le_iff₀ (by positivity)]
      calc
        _ ≤ 2 * s ^ x * L := (div_lt_iff₀ hL).mp hratio |>.le
        _ = 4 * s ^ x * s ^ b * (L / s ^ b / 2) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
    refine (Real.log_le_log (by positivity) hq).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    linarith only [le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) hlog]
  have hleft := hinc (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (pow_le_pow_right₀ (by norm_num) hni)
  have hright := hinc (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (pow_le_pow_right₀ (by norm_num) hml)
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hlog hgap) (add_le_add hlog htail)) hJ.le
  rw [abs_le] at hleft hright hmid ⊢
  constructor <;> linarith only [hleft, hright, hmid, hsum, le_mul_of_one_le_right hB.le hlog]

/-- The same long comparison satisfies the increment estimate in the
first step of Proposition 6.9. Both discarded intervals of radii are
included in the logarithmic error. -/
theorem exists_planar_long_radius_comparison_energy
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
          |2 * V - (planarCumulativeEnergy plane.model R' - planarCumulativeEnergy plane.model R)| ≤
            C * Real.log s ∧
          let t := V / s ^ 2
          ‖A' - Matrix.diagonal ![1 + t, 1 + t, (1 + t)⁻¹, (1 + t)⁻¹]‖ ≤
            C * (d + h ^ 2 / s ^ 4 + Real.log s / (ν * s)) := by
  obtain ⟨a, ha⟩ := exists_nat_gt (max 1 (3296 / S.beta))
  have ha₁ : 1 ≤ a := by exact_mod_cast (le_max_left _ _).trans ha.le
  have haβ : 3296 ≤ (a : ℝ) * S.beta := (div_le_iff₀ S.beta_pos).1 ((le_max_right _ _).trans ha.le)
  obtain ⟨c₀, C₀, hc₀, hC₀, hcmp⟩ := exists_planar_long_radius_comparison_with_trials
    plane S E hcross hS P hmix a 4 10 ha₁ haβ le_rfl (by norm_num)
  refine ⟨c₀, C₀, hc₀, hC₀, ?_⟩
  intro c₁ C₁ hc₁ hC₁
  obtain ⟨x₀, hx₀⟩ := hcmp hc₁ hC₁
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨B, hB, N, hmid⟩ :=
    exists_planar_intermediate_energy_bound S E hcross hS a ha₁ (by linarith only [haβ])
  obtain ⟨J, hJ, hinc⟩ := exists_planar_energy_increment S hS
  obtain ⟨C, M, H, s₀, hC, hM, hH, hs₀, htrial⟩ := hx₀ x hx N
  let T := B + J * (2 + H + (Real.log 4 + (x : ℝ) + (10 : ℕ)))
  refine ⟨max C T, M, max s₀ (((1 + Real.log 2) / c₁) ^ 2), hC.trans_le (le_max_left _ _), hM,
    hs₀.trans (le_max_left _ _), ?_⟩
  intro k n k' l ν hν r R L R' h Q U hν₀ g g' A s d A' hs hd hlo hhi hr₀ hr₁ hL₀ hL₁ hh₀ hh₁
  have hs' := (le_max_left _ _).trans hs
  have hs₁ := hs₀.trans hs'
  have hsn := coeff_le_dyadic_index hc₁ hs₁ ((le_max_right _ _).trans hs) hlo
  obtain ⟨i, m, w, hn, hni, him, hml, hm, _, _, _, hlog, _, hd₀, hgap, _, hV, hV', _, _, _, _, hmat⟩ :=
    htrial k n k' l hν hs' hd hlo hhi hr₀ hr₁ hL₀ hL₁ hh₀ hh₁
  have hspos := zero_lt_one.trans_le hs₁
  have hlpos := zero_le_one.trans hlog
  refine ⟨_, hV, hV', ?_, ?_⟩
  · have he := planar_energy_end_intervals hJ hB hinc hni hml hspos hlog
      (show 0 < (L : ℝ) by unfold L; positivity) hgap hm hL₁ (hmid hn hni him hml hs₁ hsn hh₁)
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right C T) hlpos)
  · exact hmat.trans (mul_le_mul_of_nonneg_right (le_max_left C T) (by positivity))

end
end SquareIce.FiniteCell.ShortInterval
