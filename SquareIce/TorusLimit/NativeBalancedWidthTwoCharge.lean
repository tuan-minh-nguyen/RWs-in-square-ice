import SquareIce.TorusLimit.NativeBalancedOrderedTwoRow
import Mathlib

set_option autoImplicit false

/-!
# Charge-marked transfer on width-two rectangular square-ice tori

This module uses the literal `2 × (l+1)` rectangular carrier.  On width two,
the two vertical-column winding sums coincide.  Consequently balancedness is
exactly vanishing total horizontal charge, which is selected by one polynomial
coefficient.  This supplies a larger-transverse finite-volume enumeration
mechanism; it is not an all-transverse realization theorem.
-/

open scoped BigOperators ENNReal ProbabilityTheory Polynomial
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedWidthTwoCharge

open InfiniteVolume EnvironmentCompact OrderedBalancedSliceEstimate
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexRowTrace
open SquareIce.TorusLimit.NativeBalancedOrderedTwoRow
open SquareIce.TorusLimit.NativeBalancedTwoRowExact

noncomputable section

/-- The sign of a Boolean arrow in the root orientation. -/
def boolSign (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem arrowIntValue_eq_boolSign (a : Arrow) :
    arrowIntValue a = boolSign (Arrow.equivBool a) := by
  cases a <;> rfl

@[simp] theorem boolSign_eq_two_toInt_sub_one (b : Bool) :
    boolSign b = 2 * toInt b - 1 := by
  cases b <;> simp [boolSign, toInt]

/-- The horizontal winding of one vertical column. -/
def columnWinding {L : ℕ} (ω : ArrowConfig 2 L) (i : Fin 2) : ℤ :=
  ∑ j : Fin L, boolSign (ω.horiz (i, j))

/-- Both column windings agree on every width-two rectangular ice torus. -/
theorem columnWinding_eq {L : ℕ} (ω : ArrowConfig 2 L) (hω : ω.IceRule) :
    columnWinding ω 0 = columnWinding ω 1 := by
  have hflux (j : Fin L) :
      toInt (ω.horiz (0, j)) = toInt (ω.horiz (1, j)) +
        toInt (ω.vert (0, prv j)) - toInt (ω.vert (0, j)) := by
    have h := (inDegree_eq_two_iff
      (ω.horiz (prv (0 : Fin 2), j)) (ω.horiz (0, j))
      (ω.vert (0, prv j)) (ω.vert (0, j))).1 (hω (0, j))
    simpa only [prv_zero_two] using h
  have hs : (∑ j : Fin L, toInt (ω.horiz (0, j))) =
      ∑ j : Fin L, toInt (ω.horiz (1, j)) := by
    calc
      (∑ j : Fin L, toInt (ω.horiz (0, j))) =
          ∑ j : Fin L, (toInt (ω.horiz (1, j)) +
            toInt (ω.vert (0, prv j)) - toInt (ω.vert (0, j))) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hflux j
      _ = (∑ j : Fin L, toInt (ω.horiz (1, j))) +
          (∑ j : Fin L, toInt (ω.vert (0, prv j))) -
          ∑ j : Fin L, toInt (ω.vert (0, j)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = ∑ j : Fin L, toInt (ω.horiz (1, j)) := by
        rw [show (∑ j : Fin L, toInt (ω.vert (0, prv j))) =
          ∑ j : Fin L, toInt (ω.vert (0, j)) from
            Equiv.sum_comp (finRotate L).symm
              (fun j => toInt (ω.vert (0, j)))]
        ring
  unfold columnWinding
  simp_rw [boolSign_eq_two_toInt_sub_one, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hs]

/-- Boolean form of the actual root rectangular balanced predicate. -/
theorem rectBalanced_iff_columnWinding {l : ℕ}
    (ω : RectIceEnvironment 2 (l + 1)) :
    RectBalanced ω ↔ ∀ i : Fin 2, columnWinding (rectToArrowConfig ω.1) i = 0 := by
  unfold RectBalanced columnWinding
  simp only [rectToArrowConfig, arrowIntValue_eq_boolSign]
  let e : Fin 2 ≃ ZMod 2 := (ZMod.finEquiv 2).toEquiv
  exact (Equiv.forall_congr e (fun _ => Iff.rfl)).symm

/-- Shifted charge of one horizontal row.  It is `0`, `1`, or `2`
according as the two horizontal arrows are both backward, opposed, or both
forward. -/
def rowCharge (h : Fin 2 → Bool) : ℕ :=
  if h 0 = h 1 then (if h 0 then 2 else 0) else 1

@[simp] theorem rowCharge_apply (a b : Bool) :
    rowCharge (fun i => if i = 0 then a else b) =
      if a = b then (if a then 2 else 0) else 1 := by
  simp [rowCharge]

/-- The sum of the two row winding signs is twice the shifted charge minus two. -/
theorem signedSum_rowCharge (h : Fin 2 → Bool) :
    boolSign (h 0) + boolSign (h 1) = 2 * (rowCharge h : ℤ) - 2 := by
  have hfun : h = fun i => if i = 0 then h 0 else h 1 := by
    funext i
    fin_cases i <;> simp
  rw [hfun]
  cases h 0 <;> cases h 1 <;> simp [rowCharge, boolSign]

/-- Total shifted charge of all horizontal rows. -/
def totalCharge {L : ℕ} (ω : ArrowConfig 2 L) : ℕ :=
  ∑ j : Fin L, rowCharge (fun i => ω.horiz (i, j))

/-- The sum of both column windings is determined by total shifted charge. -/
theorem columnWinding_add {L : ℕ} (ω : ArrowConfig 2 L) :
    columnWinding ω 0 + columnWinding ω 1 =
      2 * (totalCharge ω : ℤ) - 2 * L := by
  rw [show columnWinding ω 0 + columnWinding ω 1 =
    ∑ j : Fin L, (boolSign (ω.horiz (0, j)) + boolSign (ω.horiz (1, j))) by
      unfold columnWinding
      rw [← Finset.sum_add_distrib]]
  have hcharge (j : Fin L) :
      boolSign (ω.horiz (0, j)) + boolSign (ω.horiz (1, j)) =
        2 * (rowCharge (fun i => ω.horiz (i, j)) : ℤ) - 2 := by
    simpa using signedSum_rowCharge (fun i => ω.horiz (i, j))
  simp_rw [hcharge]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold totalCharge
  push_cast
  ring

/-- On an actual width-two ice state, balancedness is exactly total charge `L`. -/
theorem rectBalanced_iff_totalCharge {l : ℕ} (ω : RectIceEnvironment 2 (l + 1)) :
    RectBalanced ω ↔ totalCharge (rectToArrowConfig ω.1) = l + 1 := by
  let a := rectToArrowConfig ω.1
  have hice : a.IceRule := by
    exact (rectIceEnvironmentArrowEquiv 1 l ω).2
  have hw := columnWinding_eq a hice
  have hs := columnWinding_add a
  rw [rectBalanced_iff_columnWinding]
  have h0 : columnWinding a 0 = 0 ↔ totalCharge a = l + 1 := by
    constructor
    · intro h
      have hz : columnWinding a 0 + columnWinding a 1 = 0 := by
        rw [← hw, h, add_zero]
      have ht' : (totalCharge a : ℤ) = (l + 1 : ℕ) := by
        push_cast at hs ⊢
        linarith
      exact_mod_cast ht'
    · intro h
      rw [h] at hs
      push_cast at hs
      have hz : columnWinding a 0 + columnWinding a 1 = 0 := by linarith
      linarith
  constructor
  · intro h
    exact h0.1 (h 0)
  · intro h i
    have hz := h0.2 h
    change columnWinding a i = 0
    fin_cases i
    · exact hz
    · exact hw ▸ hz

/-- Exact equivalence between the genuine balanced root carrier and the
unit-charge slice of computational width-two states. -/
def rectBalancedEnvironmentChargeEquiv (l : ℕ) :
    RectBalancedEnvironment 2 (l + 1) ≃
      {ω : {ω : ArrowConfig 2 (l + 1) // ω.IceRule} // totalCharge ω.1 = l + 1} := by
  let e := rectIceEnvironmentArrowEquiv 1 l
  exact Equiv.subtypeEquiv e (fun ω => by
    change RectBalanced ω ↔ totalCharge (rectToArrowConfig ω.1) = l + 1
    exact rectBalanced_iff_totalCharge ω)

/-- Generating polynomial of all actual width-two ice states according to
shifted horizontal charge. -/
def chargePartition (l : ℕ) : Polynomial ℤ :=
  ∑ ω : {ω : ArrowConfig 2 (l + 1) // ω.IceRule},
    Polynomial.X ^ totalCharge ω.1

/-- The middle coefficient of the actual generating polynomial is exactly the
balanced cardinality on the root rectangular carrier. -/
theorem coeff_chargePartition (l : ℕ) :
    (chargePartition l).coeff (l + 1) =
      Fintype.card (RectBalancedEnvironment 2 (l + 1)) := by
  classical
  rw [Fintype.card_congr (rectBalancedEnvironmentChargeEquiv l)]
  unfold chargePartition
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  have hc := (Fintype.card_subtype
    (fun ω : {ω : ArrowConfig 2 (l + 1) // ω.IceRule} =>
      totalCharge ω.1 = l + 1)).symm
  exact_mod_cast (by simpa only [eq_comm] using hc)

end

end SquareIce.TorusLimit.NativeBalancedWidthTwoCharge
