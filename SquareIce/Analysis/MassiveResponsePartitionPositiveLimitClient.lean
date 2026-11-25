import SquareIce.Analysis.MassiveResponsePartitionPositiveLimit
import SquareIce.Analysis.MassiveResponsePartitionLimitTailsClient

open Filter Topology
open scoped BigOperators Topology

set_option autoImplicit false

noncomputable section

open SquareIce SquareIce.FullPlaneWalk
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Environment.Torus SquareIce.TorusLimit
open SquareIce.Analysis.TwoTorusPhysicalSourceObstruction

local notation "D₂" => finiteVolumeStationaryModel 2

/-- Actual two-torus source response along the non-dyadic floored partition. -/
def wave91TwoTorusSourcePath (n : ℕ) : ℝ :=
  (D₂).massiveResponse (wave90FlooredNonDyadicMass_pos n) ((D₂).phi 0)

/-- Literal anisotropic trace along the same partition. -/
def wave91TwoTorusTracePath (n : ℕ) : ℝ :=
  massiveResponseTrace D₂ (wave90FlooredNonDyadicMass_pos n)

/-- Actual source response at the positive endpoint mass one. -/
def wave91TwoTorusSourceEndpoint : ℝ :=
  (D₂).massiveResponse (show (0 : ℝ) < 1 by norm_num) ((D₂).phi 0)

/-- Actual anisotropic trace at the same endpoint. -/
def wave91TwoTorusTraceEndpoint : ℝ :=
  massiveResponseTrace D₂ (show (0 : ℝ) < 1 by norm_num)

local notation "R" => wave91TwoTorusSourcePath
local notation "T" => wave91TwoTorusTracePath
local notation "Rlim" => wave91TwoTorusSourceEndpoint
local notation "Tlim" => wave91TwoTorusTraceEndpoint

/-- The nonzero two-torus source has strictly positive response at the actual
positive endpoint mass one. -/
theorem wave91TwoTorus_nonzero_positive_endpoint :
    (D₂).phi 0 ≠ 0 ∧ 0 < Rlim := by
  exact ⟨finiteVolume_two_phi_zero_ne_zero,
    (D₂).massiveResponse_pos (show (0 : ℝ) < 1 by norm_num)
      finiteVolume_two_phi_zero_ne_zero⟩

/-- On the non-dyadic floored two-torus partition, the unweighted source
variation after index two has coefficient `10/7` on the source-norm square. -/
theorem wave91TwoTorus_floored_unweighted_source_variation :
    Summable (fun n : ℕ => |R (2 + n + 1) - R (2 + n)|) ∧
      (1 : ℝ) ^ 2 * (∑' n : ℕ, |R (2 + n + 1) - R (2 + n)|) ≤
        (10 / 7 : ℝ) * ‖(D₂).phi 0‖ ^ 2 := by
  have h := (D₂).summable_and_tsum_abs_massiveResponse_sub_tail_mul_floor_sq_le
    ((D₂).phi 0) wave90FlooredNonDyadicMass wave90FlooredNonDyadicMass_pos
    wave90FlooredNonDyadicMass_anti wave90FlooredNonDyadicMass_tendsto
    (show (0 : ℝ) < 1 by norm_num) 2
  refine ⟨?_, ?_⟩
  · simpa only [wave91TwoTorusSourcePath] using h.1
  · calc
      (1 : ℝ) ^ 2 * (∑' n : ℕ, |R (2 + n + 1) - R (2 + n)|) ≤
          2 * (wave90FlooredNonDyadicMass 2 - 1) * ‖(D₂).phi 0‖ ^ 2 := by
        simpa only [wave91TwoTorusSourcePath] using h.2
      _ = (10 / 7 : ℝ) * ‖(D₂).phi 0‖ ^ 2 := by
        norm_num [wave90FlooredNonDyadicMass, wave89NonDyadicMass]

/-- The literal anisotropic trace has the same concrete positive-floor
unweighted variation, with both source norms and coefficient `10/7`. -/
theorem wave91TwoTorus_floored_unweighted_trace_variation :
    Summable (fun n : ℕ => |T (2 + n + 1) - T (2 + n)|) ∧
      (1 : ℝ) ^ 2 * (∑' n : ℕ, |T (2 + n + 1) - T (2 + n)|) ≤
        (10 / 7 : ℝ) * (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) := by
  have h := summable_and_tsum_abs_massiveResponseTrace_sub_tail_mul_floor_sq_le
    D₂ wave90FlooredNonDyadicMass wave90FlooredNonDyadicMass_pos
    wave90FlooredNonDyadicMass_anti wave90FlooredNonDyadicMass_tendsto
    (show (0 : ℝ) < 1 by norm_num) 2
  refine ⟨?_, ?_⟩
  · simpa only [wave91TwoTorusTracePath] using h.1
  · calc
      (1 : ℝ) ^ 2 * (∑' n : ℕ, |T (2 + n + 1) - T (2 + n)|) ≤
          2 * (wave90FlooredNonDyadicMass 2 - 1) *
            (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) := by
        simpa only [wave91TwoTorusTracePath] using h.2
      _ = (10 / 7 : ℝ) * (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) := by
        norm_num [wave90FlooredNonDyadicMass, wave89NonDyadicMass]

/-- The actual two-torus source response is Cauchy and converges to its value
at mass one, with an absolutely summable unweighted increment series and an
exact tail after its second endpoint. -/
theorem wave91TwoTorus_floored_source_endpoint_limit :
    Summable (fun n : ℕ => R (n + 1) - R n) ∧ CauchySeq R ∧
      Tendsto R atTop (𝓝 Rlim) ∧
      Rlim - R 1 = ∑' n : ℕ, (R (1 + n + 1) - R (1 + n)) := by
  have h := (D₂).summable_cauchySeq_tendsto_massiveResponse_of_positive_limit
    ((D₂).phi 0) wave90FlooredNonDyadicMass wave90FlooredNonDyadicMass_pos
    wave90FlooredNonDyadicMass_anti wave90FlooredNonDyadicMass_tendsto
    (show (0 : ℝ) < 1 by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 1⟩

/-- The anisotropic two-torus trace retains its two physical axes in the same
positive-endpoint limit and exact unweighted increment representation. -/
theorem wave91TwoTorus_floored_trace_endpoint_limit :
    Summable (fun n : ℕ => T (n + 1) - T n) ∧ CauchySeq T ∧
      Tendsto T atTop (𝓝 Tlim) ∧
      Tlim - T 1 = ∑' n : ℕ, (T (1 + n + 1) - T (1 + n)) := by
  have h := summable_cauchySeq_tendsto_massiveResponseTrace_of_positive_limit
    D₂ wave90FlooredNonDyadicMass wave90FlooredNonDyadicMass_pos
    wave90FlooredNonDyadicMass_anti wave90FlooredNonDyadicMass_tendsto
    (show (0 : ℝ) < 1 by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 1⟩

/-- The actual source error between mass `12/7` and its mass-one endpoint has
explicit nonzero-source budget `(10/7) * ‖phi 0‖²`. -/
theorem wave91TwoTorus_floored_source_endpoint_remainder :
    |Rlim - R 2| ≤ (10 / 7 : ℝ) * ‖(D₂).phi 0‖ ^ 2 := by
  have h := (D₂).abs_massiveResponse_limit_sub_mul_floor_sq_le_mass_gap
    ((D₂).phi 0) wave90FlooredNonDyadicMass wave90FlooredNonDyadicMass_pos
    wave90FlooredNonDyadicMass_anti wave90FlooredNonDyadicMass_tendsto
    (show (0 : ℝ) < 1 by norm_num) 2
  calc
    |Rlim - R 2| = (1 : ℝ) ^ 2 * |Rlim - R 2| := by norm_num
    _ ≤ 2 * (wave90FlooredNonDyadicMass 2 - 1) * ‖(D₂).phi 0‖ ^ 2 := by
      simpa only [wave91TwoTorusSourcePath, wave91TwoTorusSourceEndpoint] using h
    _ = (10 / 7 : ℝ) * ‖(D₂).phi 0‖ ^ 2 := by
      norm_num [wave90FlooredNonDyadicMass, wave89NonDyadicMass]

/-- The trace endpoint error has the explicit anisotropic `10/7` budget and a
dimension-free `20/7` consequence. -/
theorem wave91TwoTorus_floored_trace_endpoint_remainder :
    |Tlim - T 2| ≤ (10 / 7 : ℝ) * (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) ∧
      |Tlim - T 2| ≤ (20 / 7 : ℝ) := by
  have h := abs_massiveResponseTrace_limit_sub_mul_floor_sq_le_mass_gap
    D₂ wave90FlooredNonDyadicMass wave90FlooredNonDyadicMass_pos
    wave90FlooredNonDyadicMass_anti wave90FlooredNonDyadicMass_tendsto
    (show (0 : ℝ) < 1 by norm_num) 2
  have h' : |Tlim - T 2| ≤ (10 / 7 : ℝ) *
      (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) := by
    calc
      |Tlim - T 2| = (1 : ℝ) ^ 2 * |Tlim - T 2| := by norm_num
      _ ≤ 2 * (wave90FlooredNonDyadicMass 2 - 1) *
          (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) := by
        simpa only [wave91TwoTorusTracePath, wave91TwoTorusTraceEndpoint] using h
      _ = (10 / 7 : ℝ) * (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) := by
        norm_num [wave90FlooredNonDyadicMass, wave89NonDyadicMass]
  have h0 : ‖(D₂).phi 0‖ ^ 2 ≤ 1 := by
    have hn := norm_phi_le_one D₂ 0
    nlinarith [norm_nonneg ((D₂).phi 0)]
  have h1 : ‖(D₂).phi 1‖ ^ 2 ≤ 1 := by
    have hn := norm_phi_le_one D₂ 1
    nlinarith [norm_nonneg ((D₂).phi 1)]
  refine ⟨h', h'.trans (show (10 / 7 : ℝ) *
    (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) ≤ (20 / 7 : ℝ) by nlinarith)⟩
