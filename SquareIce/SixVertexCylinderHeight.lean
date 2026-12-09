import SquareIce.SixVertexCylinderConfig
import SquareIce.DiscretePrimitive

set_option warningAsError true

/-!
# Heights for the six-vertex cylinder

We integrate the arrow field on the strip covering the cylinder. The height
increment in one turn around the cylinder is the number of down arrows minus
the number of up arrows in a row. This gives the single-valued height in the
balanced sector of Duminil-Copin, Karrila, Manolescu and Oulamara,
DOI 10.4171/JEMS/1436, Section 4.1, and retains the increment of tilted sectors.
-/

open Finset
open scoped BigOperators
open SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

noncomputable section

variable {N m k : ℕ} [NeZero N]

/-- The column of the cylinder corresponding to an integer in the covering strip. -/
def cylinderColumn (N : ℕ) [NeZero N] (i : ℤ) : Fin N :=
  (ZMod.finEquiv N).symm (i : ZMod N)

private theorem cylinderColumn_succ (i : ℤ) :
    cylinderColumn N (i + 1) = nxt (cylinderColumn N i) := by
  unfold cylinderColumn
  rw [Int.cast_add, Int.cast_one, map_add, map_one]
  exact (finRotate_apply ((ZMod.finEquiv N).symm (i : ZMod N))).symm

private theorem cylinderColumn_period (i : ℤ) :
    cylinderColumn N (i + N) = cylinderColumn N i := by
  simp [cylinderColumn, Int.cast_add]

private theorem cylinderColumn_cast (i : Fin N) : cylinderColumn N i.val = i := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
      change (↑(i.val : ℤ) : ZMod (n + 1)) = i
      rw [Int.cast_natCast]
      exact Fin.cast_val_eq_self i

/-- The height increment east across the vertical arrow in column `i`. -/
def CylinderSectorConfig.east (ω : CylinderSectorConfig N m k) (i : ℤ) (j : Fin (m + 1)) : ℤ :=
  1 - 2 * toInt (decide (cylinderColumn N i ∈ (ω.1 j).1))

/-- The height increment north across the horizontal arrow just west of column `i`. -/
def CylinderSectorConfig.north (ω : CylinderSectorConfig N m k) (i : ℤ) (j : Fin m) : ℤ :=
  2 * toInt (ω.2 j (prv (cylinderColumn N i))) - 1

private theorem CylinderSectorConfig.closed {ω : CylinderSectorConfig N m k} (hω : ω.IceRule)
    (i : ℤ) (j : Fin m) :
    ω.east i j.succ - ω.east i j.castSucc = ω.north (i + 1) j - ω.north i j := by
  have h := hω j (cylinderColumn N i)
  simp only [CylinderSectorConfig.east, CylinderSectorConfig.north, cylinderColumn_succ,
    Equiv.symm_apply_apply]
  omega

/-- The height on the covering strip, set to zero at the bottom face in column zero. -/
def CylinderSectorConfig.height (ω : CylinderSectorConfig N m k) (i : ℤ) (j : Fin (m + 1)) : ℤ :=
  (∑ l ∈ Finset.range j.val, if hl : l < m then ω.north 0 ⟨l, hl⟩ else 0) +
    intSum (fun x => ω.east x j) i

@[simp] theorem CylinderSectorConfig.height_zero (ω : CylinderSectorConfig N m k) :
    ω.height 0 0 = 0 := by
  simp [CylinderSectorConfig.height]

theorem CylinderSectorConfig.height_east (ω : CylinderSectorConfig N m k)
    (i : ℤ) (j : Fin (m + 1)) : ω.height (i + 1) j - ω.height i j = ω.east i j := by
  simp only [CylinderSectorConfig.height, intSum_succ]
  omega

theorem CylinderSectorConfig.height_north {ω : CylinderSectorConfig N m k} (hω : ω.IceRule)
    (i : ℤ) (j : Fin m) : ω.height i j.succ - ω.height i j.castSucc = ω.north i j := by
  have h := intSum_succ_sub (fun x => ω.north x j) i
  have he : intSum (fun x => ω.east x j.succ) i - intSum (fun x => ω.east x j.castSucc) i =
      ω.north i j - ω.north 0 j := by
    rw [← intSum_sub]
    simp_rw [CylinderSectorConfig.closed hω]
    exact h
  simp only [CylinderSectorConfig.height, Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ,
    dif_pos j.isLt]
  rw [show (⟨j.val, j.isLt⟩ : Fin m) = j from Fin.ext rfl]
  omega

theorem CylinderSectorConfig.abs_height_east (ω : CylinderSectorConfig N m k)
    (i : ℤ) (j : Fin (m + 1)) : |ω.height (i + 1) j - ω.height i j| = 1 := by
  rw [ω.height_east]
  unfold CylinderSectorConfig.east
  cases decide (cylinderColumn N i ∈ (ω.1 j).1) <;> norm_num [toInt]

theorem CylinderSectorConfig.abs_height_north {ω : CylinderSectorConfig N m k} (hω : ω.IceRule)
    (i : ℤ) (j : Fin m) : |ω.height i j.succ - ω.height i j.castSucc| = 1 := by
  rw [CylinderSectorConfig.height_north hω]
  unfold CylinderSectorConfig.north
  cases ω.2 j (prv (cylinderColumn N i)) <;> norm_num [toInt]

private theorem CylinderSectorConfig.height_at_width (ω : CylinderSectorConfig N m k)
    (j : Fin (m + 1)) : ω.height N j - ω.height 0 j = (N : ℤ) - 2 * k := by
  simp only [CylinderSectorConfig.height, intSum_zero, add_zero, add_sub_cancel_left]
  change intSum (fun x => ω.east x j) (Int.ofNat N) = _
  rw [intSum_ofNat, ← Fin.sum_univ_eq_sum_range]
  simp only [CylinderSectorConfig.east, cylinderColumn_cast, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum : (∑ i : Fin N, toInt (decide (i ∈ (ω.1 j).1))) = (k : ℤ) := by
    simp only [toInt_decide_mem, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, (ω.1 j).2]
  rw [hsum]

/-- The exact height change around the cylinder at every face. -/
theorem CylinderSectorConfig.height_period (ω : CylinderSectorConfig N m k)
    (i : ℤ) (j : Fin (m + 1)) : ω.height (i + N) j - ω.height i j = (N : ℤ) - 2 * k := by
  let f (x : ℤ) := (ω.height (x + N) j - ω.height x j) - ((N : ℤ) - 2 * k)
  have h₀ : f 0 = 0 := by
    dsimp [f]
    rw [zero_add, ω.height_at_width, sub_self]
  have hstep (x : ℤ) : f (x + 1) - f x = 0 := by
    have h₁ := ω.height_east (x + N) j
    have h₂ := ω.height_east x j
    rw [show x + N + 1 = x + 1 + N by omega] at h₁
    simp only [CylinderSectorConfig.east, cylinderColumn_period] at h₁ h₂
    dsimp [f]
    omega
  have h := eq_intSum h₀ hstep i
  have hz : intSum (fun _ => 0) i = 0 := by cases i <;> simp [intSum]
  rw [hz] at h
  dsimp [f] at h
  omega

/-- Exactly the balanced sector admits a periodic normalized height on the cylinder. -/
theorem CylinderSectorConfig.height_periodic_iff (ω : CylinderSectorConfig N m k) :
    Function.Periodic (fun i => ω.height i) (N : ℤ) ↔ N = 2 * k := by
  constructor
  · intro h
    have he := congrFun (h 0) (0 : Fin (m + 1))
    have hw := ω.height_at_width (0 : Fin (m + 1))
    simp only [zero_add] at he
    omega
  · intro h i
    funext j
    change ω.height (i + N) j = ω.height i j
    have hw := ω.height_period i j
    omega

/-- The two directed increments determine the normalized height. -/
theorem CylinderSectorConfig.height_unique (ω : CylinderSectorConfig N m k) (hω : ω.IceRule)
    {f : ℤ → Fin (m + 1) → ℤ} (h₀ : f 0 0 = 0)
    (he : ∀ i j, f (i + 1) j - f i j = ω.east i j)
    (hn : ∀ i j, f i j.succ - f i j.castSucc = ω.north i j) : f = ω.height := by
  have hb (j : Fin (m + 1)) : f 0 j = ω.height 0 j := by
    induction j using Fin.induction with
    | zero => simpa using h₀
    | succ j ih => linarith [hn 0 j, CylinderSectorConfig.height_north hω 0 j]
  funext i j
  have h := eq_intSum (f := fun x => f x j - ω.height x j) (a := fun _ => 0)
    (by rw [hb, sub_self]) (fun x => by linarith [he x j, ω.height_east x j]) i
  have hz : intSum (fun _ => 0) i = 0 := by cases i <;> simp [intSum]
  omega

end

end SquareIce.Environment.Torus.SixVertexRowTrace
