import SquareIce.Analysis.MassiveResponsePartitionCauchyTails
import SquareIce.Analysis.TwoTorusPhysicalSourceObstruction
import SquareIce.Analysis.ReversibleDyadicIntegralLadder

open Filter Topology
open scoped BigOperators Topology

noncomputable section

open SquareIce SquareIce.FullPlaneWalk
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Environment.Torus SquareIce.TorusLimit
open SquareIce.Analysis.TwoTorusPhysicalSourceObstruction

local notation "D₂" => finiteVolumeStationaryModel 2

/-- A non-dyadic partition `5/3, 1, 5/7, 5/9, ...`. -/
def wave89NonDyadicMass (n : ℕ) : ℝ := 5 / (2 * (n : ℝ) + 3)

theorem wave89NonDyadicMass_pos (n : ℕ) : 0 < wave89NonDyadicMass n := by
  simp only [wave89NonDyadicMass]
  positivity

theorem wave89NonDyadicMass_anti (n : ℕ) :
    wave89NonDyadicMass (n + 1) ≤ wave89NonDyadicMass n := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  simp only [wave89NonDyadicMass, Nat.cast_add, Nat.cast_one]
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1) + 3)
    (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 3)).2
  nlinarith

theorem wave89NonDyadicMass_values :
    wave89NonDyadicMass 0 = 5 / 3 ∧ wave89NonDyadicMass 1 = 1 ∧
      wave89NonDyadicMass 2 = 5 / 7 ∧ wave89NonDyadicMass 3 = 5 / 9 := by
  norm_num [wave89NonDyadicMass]

/-- At the first actual partition step, the new mixed weight is strictly
between the previous lower-square weight and the unavailable upper-square
weight: `1 < 5/3 < 25/9`. -/
theorem wave89FirstStep_weights_strict :
    (wave89NonDyadicMass 1) ^ 2 <
      wave89NonDyadicMass 1 * wave89NonDyadicMass 0 ∧
    wave89NonDyadicMass 1 * wave89NonDyadicMass 0 <
      (wave89NonDyadicMass 0) ^ 2 := by
  norm_num [wave89NonDyadicMass]

/-- The concrete source is nonzero and has positive response at mass `5/3`;
the new mixed endpoint estimate therefore has a non-vacuous client. -/
theorem wave89TwoTorus_nonzero_mixed_endpoint :
    (D₂).phi 0 ≠ 0 ∧
    0 < (D₂).massiveResponse (wave89NonDyadicMass_pos 0) ((D₂).phi 0) ∧
    wave89NonDyadicMass 1 * wave89NonDyadicMass 0 *
      |(D₂).massiveResponse (wave89NonDyadicMass_pos 1) ((D₂).phi 0) -
        (D₂).massiveResponse (wave89NonDyadicMass_pos 0) ((D₂).phi 0)| ≤
      2 * (wave89NonDyadicMass 0 - wave89NonDyadicMass 1) * ‖(D₂).phi 0‖ ^ 2 := by
  exact ⟨finiteVolume_two_phi_zero_ne_zero,
    (D₂).massiveResponse_pos (wave89NonDyadicMass_pos 0)
      finiteVolume_two_phi_zero_ne_zero,
    (D₂).massMul_abs_massiveResponse_mass_sub_le_mass_gap
      (wave89NonDyadicMass_pos 0) (wave89NonDyadicMass_pos 1)
      (wave89NonDyadicMass_anti 0) ((D₂).phi 0)⟩

/-- The literal anisotropic trace satisfies the same mixed-weight endpoint
estimate on the actual two-torus and non-dyadic masses. -/
theorem wave89TwoTorus_nonzero_mixed_trace_endpoint :
    wave89NonDyadicMass 1 * wave89NonDyadicMass 0 *
      |massiveResponseTrace D₂ (wave89NonDyadicMass_pos 1) -
        massiveResponseTrace D₂ (wave89NonDyadicMass_pos 0)| ≤
      2 * (wave89NonDyadicMass 0 - wave89NonDyadicMass 1) *
        (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) :=
  massMul_abs_massiveResponseTrace_mass_sub_le_mass_gap D₂
    (wave89NonDyadicMass_pos 0) (wave89NonDyadicMass_pos 1)
    (wave89NonDyadicMass_anti 0)

/-- Three mixed-weight increments on the actual non-dyadic partition have
budget `2 * (5/3 - 5/9) = 20/9` times the nonzero source-norm square. -/
theorem wave89TwoTorus_mixed_finite_source :
    (∑ n ∈ Finset.range 3, wave89NonDyadicMass (n + 1) * wave89NonDyadicMass n *
      |(D₂).massiveResponse (wave89NonDyadicMass_pos (n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (wave89NonDyadicMass_pos n) ((D₂).phi 0)|) ≤
      (20 / 9 : ℝ) * ‖(D₂).phi 0‖ ^ 2 := by
  rw [show (20 / 9 : ℝ) * ‖(D₂).phi 0‖ ^ 2 =
    2 * (wave89NonDyadicMass 0 - wave89NonDyadicMass 3) * ‖(D₂).phi 0‖ ^ 2 by
      norm_num [wave89NonDyadicMass]]
  exact (D₂).sum_massMul_abs_massiveResponse_sub_le_mass_range
    ((D₂).phi 0) wave89NonDyadicMass wave89NonDyadicMass_pos
    wave89NonDyadicMass_anti 3

/-- The corresponding three trace increments retain both anisotropic norms. -/
theorem wave89TwoTorus_mixed_finite_trace :
    (∑ n ∈ Finset.range 3, wave89NonDyadicMass (n + 1) * wave89NonDyadicMass n *
      |massiveResponseTrace D₂ (wave89NonDyadicMass_pos (n + 1)) -
        massiveResponseTrace D₂ (wave89NonDyadicMass_pos n)|) ≤
      (20 / 9 : ℝ) * (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) := by
  rw [show (20 / 9 : ℝ) * (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) =
    2 * (wave89NonDyadicMass 0 - wave89NonDyadicMass 3) *
      (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) by
        norm_num [wave89NonDyadicMass]]
  exact sum_massMul_abs_massiveResponseTrace_sub_le_mass_range D₂
    wave89NonDyadicMass wave89NonDyadicMass_pos wave89NonDyadicMass_anti 3

/-- The whole mixed-weight absolute source variation has the exact numerical
initial-mass factor `2 * (5/3) = 10/3`. -/
theorem wave89TwoTorus_mixed_full_source_variation :
    Summable (fun n : ℕ => wave89NonDyadicMass (n + 1) * wave89NonDyadicMass n *
      |(D₂).massiveResponse (wave89NonDyadicMass_pos (n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (wave89NonDyadicMass_pos n) ((D₂).phi 0)|) ∧
    (∑' n : ℕ, wave89NonDyadicMass (n + 1) * wave89NonDyadicMass n *
      |(D₂).massiveResponse (wave89NonDyadicMass_pos (n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (wave89NonDyadicMass_pos n) ((D₂).phi 0)|) ≤
      (10 / 3 : ℝ) * ‖(D₂).phi 0‖ ^ 2 := by
  have h := (D₂).summable_and_tsum_massMul_abs_massiveResponse_sub_le
    ((D₂).phi 0) wave89NonDyadicMass wave89NonDyadicMass_pos wave89NonDyadicMass_anti
  rw [show wave89NonDyadicMass 0 = 5 / 3 by norm_num [wave89NonDyadicMass]] at h
  norm_num at h
  exact h

/-- The whole mixed-weight absolute trace variation likewise has initial-mass
factor `10/3`, with the two anisotropic source norms kept separate. -/
theorem wave89TwoTorus_mixed_full_trace_variation :
    Summable (fun n : ℕ => wave89NonDyadicMass (n + 1) * wave89NonDyadicMass n *
      |massiveResponseTrace D₂ (wave89NonDyadicMass_pos (n + 1)) -
        massiveResponseTrace D₂ (wave89NonDyadicMass_pos n)|) ∧
    (∑' n : ℕ, wave89NonDyadicMass (n + 1) * wave89NonDyadicMass n *
      |massiveResponseTrace D₂ (wave89NonDyadicMass_pos (n + 1)) -
        massiveResponseTrace D₂ (wave89NonDyadicMass_pos n)|) ≤
      (10 / 3 : ℝ) * (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) := by
  have h := summable_and_tsum_massMul_abs_massiveResponseTrace_sub_le
    D₂ wave89NonDyadicMass wave89NonDyadicMass_pos wave89NonDyadicMass_anti
  rw [show wave89NonDyadicMass 0 = 5 / 3 by norm_num [wave89NonDyadicMass]] at h
  norm_num at h
  exact h

/-- On the nonzero two-torus source, the signed mixed-weight partial sums are
Cauchy and converge to a limit with absolute budget `10/3 * ‖phi 0‖²`. -/
theorem wave89TwoTorus_mixed_signed_source_limit :
    let f : ℕ → ℝ := fun n => wave89NonDyadicMass (n + 1) * wave89NonDyadicMass n *
      ((D₂).massiveResponse (wave89NonDyadicMass_pos (n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (wave89NonDyadicMass_pos n) ((D₂).phi 0))
    Summable f ∧ CauchySeq (fun N => ∑ n ∈ Finset.range N, f n) ∧
      Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop (𝓝 (∑' n, f n)) ∧
      |∑' n, f n| ≤ (10 / 3 : ℝ) * ‖(D₂).phi 0‖ ^ 2 := by
  have h := (D₂).summable_cauchySeq_tendsto_and_abs_tsum_massMul_massiveResponse_sub_le
    ((D₂).phi 0) wave89NonDyadicMass wave89NonDyadicMass_pos wave89NonDyadicMass_anti
  rw [show wave89NonDyadicMass 0 = 5 / 3 by norm_num [wave89NonDyadicMass]] at h
  norm_num at h
  exact h

/-- The literal anisotropic signed trace series has the same limit structure
with budget `10/3` times the sum of its two source-norm squares. -/
theorem wave89TwoTorus_mixed_signed_trace_limit :
    let f : ℕ → ℝ := fun n => wave89NonDyadicMass (n + 1) * wave89NonDyadicMass n *
      (massiveResponseTrace D₂ (wave89NonDyadicMass_pos (n + 1)) -
        massiveResponseTrace D₂ (wave89NonDyadicMass_pos n))
    Summable f ∧ CauchySeq (fun N => ∑ n ∈ Finset.range N, f n) ∧
      Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop (𝓝 (∑' n, f n)) ∧
      |∑' n, f n| ≤ (10 / 3 : ℝ) * (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) := by
  have h := summable_cauchySeq_tendsto_and_abs_tsum_massMul_massiveResponseTrace_sub_le
    D₂ wave89NonDyadicMass wave89NonDyadicMass_pos wave89NonDyadicMass_anti
  rw [show wave89NonDyadicMass 0 = 5 / 3 by norm_num [wave89NonDyadicMass]] at h
  norm_num at h
  exact h

/-- Starting at index one means starting at mass one. The whole remaining
source tail is summable and has exact budget `2 * ‖phi 0‖²`. -/
theorem wave89TwoTorus_mixed_tail_source :
    Summable (fun n : ℕ => wave89NonDyadicMass (1 + n + 1) * wave89NonDyadicMass (1 + n) *
      |(D₂).massiveResponse (wave89NonDyadicMass_pos (1 + n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (wave89NonDyadicMass_pos (1 + n)) ((D₂).phi 0)|) ∧
    (∑' n : ℕ, wave89NonDyadicMass (1 + n + 1) * wave89NonDyadicMass (1 + n) *
      |(D₂).massiveResponse (wave89NonDyadicMass_pos (1 + n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (wave89NonDyadicMass_pos (1 + n)) ((D₂).phi 0)|) ≤
      2 * ‖(D₂).phi 0‖ ^ 2 := by
  have h := (D₂).summable_and_tsum_massMul_abs_massiveResponse_sub_tail_le
    ((D₂).phi 0) wave89NonDyadicMass wave89NonDyadicMass_pos wave89NonDyadicMass_anti 1
  rw [show wave89NonDyadicMass 1 = 1 by norm_num [wave89NonDyadicMass]] at h
  norm_num at h
  exact h

/-- The shifted literal trace tail has dimension-free budget exactly four.
No isotropy or equality of the two axis responses is assumed. -/
theorem wave89TwoTorus_mixed_tail_trace_four :
    Summable (fun n : ℕ => wave89NonDyadicMass (1 + n + 1) * wave89NonDyadicMass (1 + n) *
      |massiveResponseTrace D₂ (wave89NonDyadicMass_pos (1 + n + 1)) -
        massiveResponseTrace D₂ (wave89NonDyadicMass_pos (1 + n))|) ∧
    (∑' n : ℕ, wave89NonDyadicMass (1 + n + 1) * wave89NonDyadicMass (1 + n) *
      |massiveResponseTrace D₂ (wave89NonDyadicMass_pos (1 + n + 1)) -
        massiveResponseTrace D₂ (wave89NonDyadicMass_pos (1 + n))|) ≤ 4 := by
  have h := summable_and_tsum_massMul_abs_massiveResponseTrace_sub_tail_le
    D₂ wave89NonDyadicMass wave89NonDyadicMass_pos wave89NonDyadicMass_anti 1
  rw [show wave89NonDyadicMass 1 = 1 by norm_num [wave89NonDyadicMass]] at h
  norm_num at h
  have h0 : ‖(D₂).phi 0‖ ^ 2 ≤ 1 := by
    have hn := norm_phi_le_one D₂ 0
    nlinarith [norm_nonneg ((D₂).phi 0)]
  have h1 : ‖(D₂).phi 1‖ ^ 2 ≤ 1 := by
    have hn := norm_phi_le_one D₂ 1
    nlinarith [norm_nonneg ((D₂).phi 1)]
  exact ⟨h.1, by linarith [h.2]⟩

/-- Both the nonzero source and literal anisotropic trace mixed-weight tails
actually tend to zero on the concrete non-dyadic partition. -/
theorem wave89TwoTorus_mixed_tail_tendsto :
    Tendsto (fun N : ℕ => ∑' n : ℕ,
      wave89NonDyadicMass (N + n + 1) * wave89NonDyadicMass (N + n) *
      |(D₂).massiveResponse (wave89NonDyadicMass_pos (N + n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (wave89NonDyadicMass_pos (N + n)) ((D₂).phi 0)|)
      atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => ∑' n : ℕ,
      wave89NonDyadicMass (N + n + 1) * wave89NonDyadicMass (N + n) *
      |massiveResponseTrace D₂ (wave89NonDyadicMass_pos (N + n + 1)) -
        massiveResponseTrace D₂ (wave89NonDyadicMass_pos (N + n))|) atTop (𝓝 0) := by
  exact ⟨(D₂).tendsto_tsum_massMul_abs_massiveResponse_sub_tail
      ((D₂).phi 0) wave89NonDyadicMass wave89NonDyadicMass_pos wave89NonDyadicMass_anti,
    tendsto_tsum_massMul_abs_massiveResponseTrace_sub_tail D₂
      wave89NonDyadicMass wave89NonDyadicMass_pos wave89NonDyadicMass_anti⟩
