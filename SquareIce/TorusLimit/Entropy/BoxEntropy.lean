import SquareIce.TorusLimit.Entropy.GridDecomposition
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators Topology
open Filter Set Topology
open SquareIce Environment Environment.Torus
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

namespace SquareIce.TorusLimit.Entropy

noncomputable section

/-- Natural logarithm of the number of proper colourings of `B_{n+1}`. -/
def boxLogCount (n : ℕ) : ℝ := Real.log (Fintype.card (BoxColoring n))

/-- Colouring entropy per site, with denominator `(n+1)^2`. -/
def boxEntropyRatio (n : ℕ) : ℝ := boxLogCount n / ((n : ℝ) + 1) ^ 2

/-- The upper comparator at fixed block index `m`. -/
def boxEntropyComparator (n m : ℕ) : ℝ :=
  (((gridQuotient n m : ℕ) : ℝ) / ((n : ℝ) + 1)) ^ 2 * boxLogCount m +
    (2 * ((m : ℝ) + 1) * Real.log 3) / ((n : ℝ) + 1)

@[simp] theorem card_boxColoring_pos (n : ℕ) : 0 < Fintype.card (BoxColoring n) :=
  Fintype.card_pos

@[simp] theorem boxLogCount_nonneg (n : ℕ) : 0 ≤ boxLogCount n := by
  apply Real.log_nonneg
  have h := card_boxColoring_pos n
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt h))

@[simp] theorem boxEntropyRatio_nonneg (n : ℕ) : 0 ≤ boxEntropyRatio n := by
  exact div_nonneg (boxLogCount_nonneg n) (by positivity)

/-- logarithmic form of the proved subbox/remainder cardinality inequality. -/
theorem boxEntropyRatio_le_comparator (n m : ℕ) :
    boxEntropyRatio n ≤ boxEntropyComparator n m := by
  have hcard := card_boxColoring_le_pow_mul_three_pow n m
  have hpos : (0 : ℝ) < (Fintype.card (BoxColoring n) : ℝ) := by
    exact_mod_cast card_boxColoring_pos n
  have hcardReal : (Fintype.card (BoxColoring n) : ℝ) ≤
      (Fintype.card (BoxColoring m) : ℝ) ^ ((n + 1) / (m + 1)) ^ 2 *
        (3 : ℝ) ^ (2 * (m + 1) * (n + 1)) := by
    exact_mod_cast hcard
  have hlog := Real.log_le_log hpos hcardReal
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  change boxLogCount n ≤ _ at hlog
  calc
    boxEntropyRatio n ≤
        (((gridQuotient n m : ℕ) : ℝ) ^ 2 * boxLogCount m +
          (2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) * Real.log 3)) /
          (((n : ℝ) + 1) ^ 2) := by
      apply (div_le_div_iff_of_pos_right (by positivity)).2
      exact hlog
    _ = boxEntropyComparator n m := by
      unfold boxEntropyComparator
      dsimp only [gridQuotient]
      field_simp

/-- `(N/M)/N = (1-(N mod M)/N)/M` for every positive side `N=n+1`. -/
theorem gridQuotient_div_side (n m : ℕ) :
    (((gridQuotient n m : ℕ) : ℝ) / ((n : ℝ) + 1)) =
      (1 - ((((n + 1) % (m + 1) : ℕ) : ℝ) / ((n : ℝ) + 1))) / ((m : ℝ) + 1) := by
  have hdecomp : (((m : ℝ) + 1) * (gridQuotient n m : ℕ)) +
      ((((n + 1) % (m + 1) : ℕ) : ℝ)) = ((n : ℝ) + 1) := by
    dsimp only [gridQuotient]
    exact_mod_cast Nat.div_add_mod (n + 1) (m + 1)
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  nlinarith [hdecomp]

/-- Positive side length tends to infinity. -/
theorem tendsto_boxSide_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
  exact tendsto_atTop_mono (fun n : ℕ => by
    exact_mod_cast Nat.le_succ n) tendsto_natCast_atTop_atTop

/-- The remainder contribution divided by side length vanishes. -/
theorem tendsto_gridMod_div_boxSide (m : ℕ) :
    Tendsto (fun n : ℕ => (((n + 1) % (m + 1) : ℕ) : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
  exact squeeze_zero (g := fun n : ℕ => ((m : ℝ) + 1) / ((n : ℝ) + 1))
    (fun n => by positivity) (fun n => by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.le_of_lt (Nat.mod_lt (n + 1) (Nat.succ_pos m)))
    (tendsto_const_nhds.div_atTop tendsto_boxSide_atTop)

/-- Quotient by block size divided by ambient side converges to `1/M`. -/
theorem tendsto_gridQuotient_div_side (m : ℕ) :
    Tendsto (fun n : ℕ => (gridQuotient n m : ℕ) / ((n : ℝ) + 1))
      atTop (𝓝 (1 / ((m : ℝ) + 1))) := by
  have hr := tendsto_gridMod_div_boxSide m
  have ht : Tendsto
      (fun n : ℕ => (1 - (((n + 1) % (m + 1) : ℕ) : ℝ) / ((n : ℝ) + 1)) /
        ((m : ℝ) + 1)) atTop (𝓝 (1 / ((m : ℝ) + 1))) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using (hone.sub hr).div_const ((m : ℝ) + 1)
  refine ht.congr' (Filter.Eventually.of_forall fun n => ?_)
  exact (gridQuotient_div_side n m).symm

/-- The fixed-block comparator converges to the block entropy ratio. -/
theorem tendsto_boxEntropyComparator (m : ℕ) :
    Tendsto (fun n => boxEntropyComparator n m) atTop (𝓝 (boxEntropyRatio m)) := by
  have hq := tendsto_gridQuotient_div_side m
  have hconst : Tendsto (fun _ : ℕ => boxLogCount m) atTop (𝓝 (boxLogCount m)) :=
    tendsto_const_nhds
  have hmain := (hq.pow 2).mul hconst
  have hrem : Tendsto
      (fun n : ℕ => (2 * ((m : ℝ) + 1) * Real.log 3) / ((n : ℝ) + 1))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_boxSide_atTop
  have h := hmain.add hrem
  change Tendsto (fun n => boxEntropyComparator n m) atTop _
  convert h using 1
  · rfl
  · unfold boxEntropyRatio
    field_simp
    congr 1
    ring

/-- The intrinsic entropy per site, defined directly from the proved finite
sequence rather than as an axis or law input. -/
def boxTopologicalEntropy : ℝ := sInf (Set.range boxEntropyRatio)

/-- Fekete-style convergence of finite-box proper-colouring entropy per site. -/
theorem tendsto_boxEntropyRatio :
    Tendsto boxEntropyRatio atTop (𝓝 boxTopologicalEntropy) := by
  have hbdd : BddBelow (Set.range boxEntropyRatio) := by
    refine ⟨0, ?_⟩
    rintro x ⟨n, rfl⟩
    exact boxEntropyRatio_nonneg n
  have hbelow (n : ℕ) : boxTopologicalEntropy ≤ boxEntropyRatio n := by
    exact csInf_le hbdd (Set.mem_range_self n)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards with n
    exact ha.trans_le (hbelow n)
  · intro L hL
    obtain ⟨x, hx, hxL⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hL
    obtain ⟨m, rfl⟩ := hx
    have hev := (tendsto_boxEntropyComparator m).eventually (gt_mem_nhds hxL)
    filter_upwards [hev] with n hn
    exact (boxEntropyRatio_le_comparator n m).trans_lt hn

end

end SquareIce.TorusLimit.Entropy
