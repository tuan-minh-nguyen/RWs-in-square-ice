import SquareIce.Analysis.MassiveResponsePartitionLimitTails
import SquareIce.Analysis.MassiveResponsePartitionCauchyTailsClient

open Filter Topology
open scoped BigOperators Topology

noncomputable section

open SquareIce SquareIce.FullPlaneWalk
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Environment.Torus SquareIce.TorusLimit
open SquareIce.Analysis.TwoTorusPhysicalSourceObstruction

local notation "D₂" => finiteVolumeStationaryModel 2

/-- The non-dyadic Wave-89 partition has limit zero, proved from divergence of
its affine denominator rather than inferred from series-tail convergence. -/
theorem wave90NonDyadicMass_tendsto_zero :
    Tendsto wave89NonDyadicMass atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htwice : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    hnat.const_mul_atTop (by norm_num)
  have hden : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 3) atTop atTop :=
    htwice.atTop_add tendsto_const_nhds
  change Tendsto (fun n : ℕ => 5 / (2 * (n : ℝ) + 3)) atTop (𝓝 0)
  exact hden.const_div_atTop 5

/-- A non-dyadic partition with positive mass floor one:
`8/3, 2, 12/7, 14/9, ...`. -/
def wave90FlooredNonDyadicMass (n : ℕ) : ℝ := 1 + wave89NonDyadicMass n

theorem wave90FlooredNonDyadicMass_pos (n : ℕ) : 0 < wave90FlooredNonDyadicMass n := by
  have h := wave89NonDyadicMass_pos n
  dsimp only [wave90FlooredNonDyadicMass]
  linarith

theorem wave90FlooredNonDyadicMass_anti (n : ℕ) :
    wave90FlooredNonDyadicMass (n + 1) ≤ wave90FlooredNonDyadicMass n := by
  have h := wave89NonDyadicMass_anti n
  dsimp only [wave90FlooredNonDyadicMass]
  linarith

theorem wave90FlooredNonDyadicMass_tendsto :
    Tendsto wave90FlooredNonDyadicMass atTop (𝓝 1) := by
  have h := wave90NonDyadicMass_tendsto_zero.const_add 1
  change Tendsto (fun n => 1 + wave89NonDyadicMass n) atTop (𝓝 1)
  simpa only [add_zero] using h

theorem wave90FlooredNonDyadicMass_values :
    wave90FlooredNonDyadicMass 0 = 8 / 3 ∧
      wave90FlooredNonDyadicMass 1 = 2 ∧
      wave90FlooredNonDyadicMass 2 = 12 / 7 ∧
      wave90FlooredNonDyadicMass 3 = 14 / 9 := by
  norm_num [wave90FlooredNonDyadicMass, wave89NonDyadicMass]

/-- On the nonzero two-torus source and at tail index one, the new limit-aware
budget is strictly smaller than Wave 89's unreduced first-tail-mass budget:
`2 * ‖phi 0‖² < 4 * ‖phi 0‖²`. -/
theorem wave90TwoTorus_floored_tail_strictly_improves :
    2 * (wave90FlooredNonDyadicMass 1 - 1) * ‖(D₂).phi 0‖ ^ 2 <
      2 * wave90FlooredNonDyadicMass 1 * ‖(D₂).phi 0‖ ^ 2 := by
  have hnorm : 0 < ‖(D₂).phi 0‖ := norm_pos_iff.mpr finiteVolume_two_phi_zero_ne_zero
  rw [show wave90FlooredNonDyadicMass 1 = 2 by
    norm_num [wave90FlooredNonDyadicMass, wave89NonDyadicMass]]
  norm_num
  nlinarith [sq_pos_of_pos hnorm]

/-- After one nonzero source increment, the remaining signed series is the
actual `tsum` minus that explicit first summand. -/
theorem wave90TwoTorus_floored_source_tail_identity :
    (∑' n : ℕ, wave90FlooredNonDyadicMass (n + 1) * wave90FlooredNonDyadicMass n *
      ((D₂).massiveResponse (wave90FlooredNonDyadicMass_pos (n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (wave90FlooredNonDyadicMass_pos n) ((D₂).phi 0))) -
      (wave90FlooredNonDyadicMass 1 * wave90FlooredNonDyadicMass 0 *
        ((D₂).massiveResponse (wave90FlooredNonDyadicMass_pos 1) ((D₂).phi 0) -
          (D₂).massiveResponse (wave90FlooredNonDyadicMass_pos 0) ((D₂).phi 0))) =
      ∑' n : ℕ, wave90FlooredNonDyadicMass (1 + n + 1) *
        wave90FlooredNonDyadicMass (1 + n) *
        ((D₂).massiveResponse (wave90FlooredNonDyadicMass_pos (1 + n + 1)) ((D₂).phi 0) -
          (D₂).massiveResponse (wave90FlooredNonDyadicMass_pos (1 + n)) ((D₂).phi 0)) := by
  simpa only [Finset.sum_range_one] using
    (D₂).tsum_sub_sum_massMul_massiveResponse_sub_eq_tail
      ((D₂).phi 0) wave90FlooredNonDyadicMass wave90FlooredNonDyadicMass_pos
      wave90FlooredNonDyadicMass_anti 1

/-- The same exact one-term decomposition for the literal anisotropic trace. -/
theorem wave90TwoTorus_floored_trace_tail_identity :
    (∑' n : ℕ, wave90FlooredNonDyadicMass (n + 1) * wave90FlooredNonDyadicMass n *
      (massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos (n + 1)) -
        massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos n))) -
      (wave90FlooredNonDyadicMass 1 * wave90FlooredNonDyadicMass 0 *
        (massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos 1) -
          massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos 0))) =
      ∑' n : ℕ, wave90FlooredNonDyadicMass (1 + n + 1) *
        wave90FlooredNonDyadicMass (1 + n) *
        (massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos (1 + n + 1)) -
          massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos (1 + n))) := by
  simpa only [Finset.sum_range_one] using
    tsum_sub_sum_massMul_massiveResponseTrace_sub_eq_tail D₂
      wave90FlooredNonDyadicMass wave90FlooredNonDyadicMass_pos
      wave90FlooredNonDyadicMass_anti 1

/-- Both actual shifted absolute tails at index one are summable and retain
the improved coefficient two on the concrete floored partition. -/
theorem wave90TwoTorus_floored_absolute_tail_budgets :
    (Summable (fun n : ℕ => wave90FlooredNonDyadicMass (1 + n + 1) *
      wave90FlooredNonDyadicMass (1 + n) *
      |(D₂).massiveResponse (wave90FlooredNonDyadicMass_pos (1 + n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (wave90FlooredNonDyadicMass_pos (1 + n)) ((D₂).phi 0)|) ∧
    (∑' n : ℕ, wave90FlooredNonDyadicMass (1 + n + 1) *
      wave90FlooredNonDyadicMass (1 + n) *
      |(D₂).massiveResponse (wave90FlooredNonDyadicMass_pos (1 + n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (wave90FlooredNonDyadicMass_pos (1 + n)) ((D₂).phi 0)|) ≤
      2 * ‖(D₂).phi 0‖ ^ 2) ∧
    (Summable (fun n : ℕ => wave90FlooredNonDyadicMass (1 + n + 1) *
      wave90FlooredNonDyadicMass (1 + n) *
      |massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos (1 + n + 1)) -
        massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos (1 + n))|) ∧
    (∑' n : ℕ, wave90FlooredNonDyadicMass (1 + n + 1) *
      wave90FlooredNonDyadicMass (1 + n) *
      |massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos (1 + n + 1)) -
        massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos (1 + n))|) ≤
      2 * (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2)) := by
  have hs := (D₂).summable_and_tsum_massMul_abs_massiveResponse_sub_tail_le_mass_sub_limit
    ((D₂).phi 0) wave90FlooredNonDyadicMass wave90FlooredNonDyadicMass_pos
    wave90FlooredNonDyadicMass_anti wave90FlooredNonDyadicMass_tendsto 1
  have ht := summable_and_tsum_massMul_abs_massiveResponseTrace_sub_tail_le_mass_sub_limit D₂
    wave90FlooredNonDyadicMass wave90FlooredNonDyadicMass_pos
    wave90FlooredNonDyadicMass_anti wave90FlooredNonDyadicMass_tendsto 1
  rw [show 2 * (wave90FlooredNonDyadicMass 1 - 1) = 2 by
    norm_num [wave90FlooredNonDyadicMass, wave89NonDyadicMass]] at hs ht
  exact ⟨hs, ht⟩

/-- Explicit one-term source partial sum versus its actual `tsum`: retaining
the positive limiting mass gives the exact numerical coefficient two. -/
theorem wave90TwoTorus_floored_source_partial_sum_error :
    |(∑' n : ℕ, wave90FlooredNonDyadicMass (n + 1) * wave90FlooredNonDyadicMass n *
      ((D₂).massiveResponse (wave90FlooredNonDyadicMass_pos (n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (wave90FlooredNonDyadicMass_pos n) ((D₂).phi 0))) -
      (wave90FlooredNonDyadicMass 1 * wave90FlooredNonDyadicMass 0 *
        ((D₂).massiveResponse (wave90FlooredNonDyadicMass_pos 1) ((D₂).phi 0) -
          (D₂).massiveResponse (wave90FlooredNonDyadicMass_pos 0) ((D₂).phi 0)))| ≤
      2 * ‖(D₂).phi 0‖ ^ 2 := by
  have h := (D₂).abs_tsum_sub_sum_massMul_massiveResponse_sub_le_mass_sub_limit
    ((D₂).phi 0) wave90FlooredNonDyadicMass wave90FlooredNonDyadicMass_pos
    wave90FlooredNonDyadicMass_anti wave90FlooredNonDyadicMass_tendsto 1
  rw [show 2 * (wave90FlooredNonDyadicMass 1 - 1) = 2 by
    norm_num [wave90FlooredNonDyadicMass, wave89NonDyadicMass]] at h
  simpa only [Finset.sum_range_one] using h

/-- Explicit one-term trace partial sum versus its actual `tsum`, with both
anisotropic source norms and coefficient two retained. -/
theorem wave90TwoTorus_floored_trace_partial_sum_error :
    |(∑' n : ℕ, wave90FlooredNonDyadicMass (n + 1) * wave90FlooredNonDyadicMass n *
      (massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos (n + 1)) -
        massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos n))) -
      (wave90FlooredNonDyadicMass 1 * wave90FlooredNonDyadicMass 0 *
        (massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos 1) -
          massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos 0)))| ≤
      2 * (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) := by
  have h := abs_tsum_sub_sum_massMul_massiveResponseTrace_sub_le_mass_sub_limit D₂
    wave90FlooredNonDyadicMass wave90FlooredNonDyadicMass_pos
    wave90FlooredNonDyadicMass_anti wave90FlooredNonDyadicMass_tendsto 1
  rw [show 2 * (wave90FlooredNonDyadicMass 1 - 1) = 2 by
    norm_num [wave90FlooredNonDyadicMass, wave89NonDyadicMass]] at h
  simpa only [Finset.sum_range_one] using h

/-- The normalized two-torus trace error has dimension-free budget four.  The
old unreduced first-tail-mass argument on this same floored partition would
only give eight after using `‖phi i‖ ≤ 1`. -/
theorem wave90TwoTorus_floored_trace_partial_sum_error_four :
    |(∑' n : ℕ, wave90FlooredNonDyadicMass (n + 1) * wave90FlooredNonDyadicMass n *
      (massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos (n + 1)) -
        massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos n))) -
      (wave90FlooredNonDyadicMass 1 * wave90FlooredNonDyadicMass 0 *
        (massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos 1) -
          massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos 0)))| ≤ 4 := by
  have h := wave90TwoTorus_floored_trace_partial_sum_error
  have h0 : ‖(D₂).phi 0‖ ^ 2 ≤ 1 := by
    have hn := norm_phi_le_one D₂ 0
    nlinarith [norm_nonneg ((D₂).phi 0)]
  have h1 : ‖(D₂).phi 1‖ ^ 2 ≤ 1 := by
    have hn := norm_phi_le_one D₂ 1
    nlinarith [norm_nonneg ((D₂).phi 1)]
  linarith
