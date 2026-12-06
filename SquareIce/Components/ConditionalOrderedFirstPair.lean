import SquareIce.Components.N2CrossingFiniteEnergy
import SquareIce.Components.O1FullPlaneConditionalDKKLM

set_option autoImplicit false
set_option warningAsError true

/-!
# A conditional first-pair bound for literal ordered east crossings

The left-boundary finite-energy mechanism in `CrossingFirstMoment` is applied
here directly to `HasOrderedCrossings ... 0 1 (2*m)`, rather than to the
separate `AlternatingEastCrossingCountAtLeast` event.  The calculation gives a
single uniform decrement, not the exponential-in-`m` conclusion of DKKLM
Lemma 19.1 and not a full-plane source-law estimate.
-/

open scoped BigOperators ENNReal
open MeasureTheory
open scoped Classical
namespace SquareIce.CrossingFirstMoment.OrderedFirstPair

open SquareIce Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.UnpinnedDKKLM.FullPlaneConditional

noncomputable section

/-- An all-plus left boundary rules out every positive-start ordered east
crossing family containing a whole pair.  The second path has sign `-1` and
starts on that same boundary. -/
theorem not_hasOrderedCrossings_east_of_leftBoundaryAllPlus
    {h : Lattice → ℤ} {x : Lattice} {n m : ℕ}
    (hp : LeftBoundaryAllPlus h x n) (hm : 1 ≤ m) :
    ¬ HasOrderedCrossings h x n 0 1 (2 * m) := by
  rintro ⟨starts, _horder, hpaths⟩
  let i : Fin (2 * m) := ⟨1, by omega⟩
  obtain ⟨path, w, hhead, _hlast, hstart, _hend, hsupp, hsigned⟩ := hpaths i
  have hsign : (if (i : ℕ) % 2 = 0 then (1 : ℤ) else -1) = -1 := by
    simp [i]
  rw [hsign] at hsigned
  have hzmem : starts i ∈ path := List.mem_of_head? hhead
  have hzsigned := List.forall_iff_forall_mem.mp hsigned.1 (starts i) hzmem
  have hzR : Components.integerToPlane (starts i) ∈ crossingRectangle x n 0 :=
    hsupp (starts i) hzmem
  have hcoord := (mem_crossingRectangle_iff (x := x) (z := starts i) (n := n) 0).mp hzR
  norm_num [crossingProgress, crossingOrder, crossingStart] at hstart hcoord
  have hzleft : starts i ∈ eastLeftBoundary x n := by
    rw [mem_eastLeftBoundary]
    omega
  have hpz := hp ⟨starts i, hzleft⟩ hzsigned.1
  rw [hzsigned.2] at hpz
  norm_num at hpz


/-- The normalized uniform first-pair bound for the literal ordered east
crossing event, with the same local finite-energy premise as
`expect_alternating_le_one_sub_inv_pow`. -/
theorem expect_hasOrderedCrossings_east_le_one_sub_inv_pow
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (h : Ω → Lattice → ℤ) (x : Lattice) (n m k : ℕ) (hm : 1 ≤ m)
    (hbranch : LeftBoundaryPlusBranching h x n k) :
    (𝔼 ω : Ω, if HasOrderedCrossings (h ω) x n 0 1 (2 * m)
      then (1 : ℝ) else 0) ≤ 1 - ((k : ℝ) ^ (48 * n + 1))⁻¹ := by
  have hb := inv_pow_le_expect_allPlus hbranch
  have hcard : Fintype.card {u // u ∈ eastLeftBoundary x n} = 48 * n + 1 := by
    rw [Fintype.card_coe, card_eastLeftBoundary]
  rw [hcard] at hb
  have hb : (((k : ℝ) ^ (48 * n + 1))⁻¹) ≤
      (𝔼 ω : Ω, if LeftBoundaryAllPlus (h ω) x n then (1 : ℝ) else 0) := by
    calc
      (((k : ℝ) ^ (48 * n + 1))⁻¹) ≤ _ := hb
      _ = _ := expect_ite_decidable_congr _ _ _ _ _
  have hpoint (ω : Ω) :
      (if HasOrderedCrossings (h ω) x n 0 1 (2 * m) then (1 : ℝ) else 0) +
      (if LeftBoundaryAllPlus (h ω) x n then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hA : HasOrderedCrossings (h ω) x n 0 1 (2 * m)
    · have hnB : ¬ LeftBoundaryAllPlus (h ω) x n := by
        intro hB
        exact not_hasOrderedCrossings_east_of_leftBoundaryAllPlus hB hm hA
      rw [if_pos hA, if_neg hnB]
      norm_num
    · by_cases hB : LeftBoundaryAllPlus (h ω) x n
      · rw [if_neg hA, if_pos hB]
        norm_num
      · rw [if_neg hA, if_neg hB]
        norm_num
  have hsum :
      (𝔼 ω : Ω, if HasOrderedCrossings (h ω) x n 0 1 (2 * m)
        then (1 : ℝ) else 0) +
      (𝔼 ω : Ω, if LeftBoundaryAllPlus (h ω) x n then (1 : ℝ) else 0) ≤ 1 := by
    calc
      _ = (𝔼 ω : Ω, (
          (if HasOrderedCrossings (h ω) x n 0 1 (2 * m)
            then (1 : ℝ) else 0) +
          (if LeftBoundaryAllPlus (h ω) x n then (1 : ℝ) else 0))) :=
        (Finset.expect_add_distrib Finset.univ _ _).symm
      _ ≤ (𝔼 _ω : Ω, (1 : ℝ)) := Finset.expect_le_expect (fun ω _hω => hpoint ω)
      _ = 1 := Fintype.expect_const _
  linarith

/-- The same estimate is strictly below one whenever `2 ≤ k`. -/
theorem expect_hasOrderedCrossings_east_lt_one
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (h : Ω → Lattice → ℤ) (x : Lattice) (n m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hbranch : LeftBoundaryPlusBranching h x n k) :
    (𝔼 ω : Ω, if HasOrderedCrossings (h ω) x n 0 1 (2 * m)
      then (1 : ℝ) else 0) < 1 := by
  have hbound := expect_hasOrderedCrossings_east_le_one_sub_inv_pow h x n m k hm hbranch
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hpow : (1 : ℝ) < (k : ℝ) ^ (48 * n + 1) := one_lt_pow₀ hkR (by omega)
  have hinvpos : 0 < ((k : ℝ) ^ (48 * n + 1))⁻¹ :=
    inv_pos.mpr (zero_lt_one.trans hpow)
  linarith

/-- Evaluation of the uniform conditional ratio by the conditioned
cardinality.  No independence or ratio-free probability estimate is assumed. -/
theorem uniform_inter_div_eq_card_div
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (C A : Set Ω) [Fintype C] [Fintype {ω // ω ∈ C ∩ A}] [Nonempty C] :
    (PMF.uniformOfFintype Ω).toMeasure (C ∩ A) /
        (PMF.uniformOfFintype Ω).toMeasure C =
      (Fintype.card {ω // ω ∈ C ∩ A} : ℝ≥0∞) / Fintype.card C := by
  classical
  rw [PMF.toMeasure_uniformOfFintype_apply (C ∩ A) (Set.toFinite _).measurableSet,
    PMF.toMeasure_uniformOfFintype_apply C (Set.toFinite _).measurableSet]
  have hC : (Fintype.card C : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := C))
  have hden : (Fintype.card C : ℝ≥0∞) / Fintype.card Ω ≠ 0 := by
    exact ENNReal.div_ne_zero.mpr ⟨hC, by finiteness⟩
  rw [show Fintype.card ↑(C ∩ A) = Fintype.card {ω // ω ∈ C ∩ A} from
    Fintype.card_congr' rfl]
  apply (ENNReal.div_eq_div_iff
    (a := (Fintype.card C : ℝ≥0∞))
    (b := (Fintype.card C : ℝ≥0∞) / Fintype.card Ω)
    (c := (Fintype.card {ω // ω ∈ C ∩ A} : ℝ≥0∞) / Fintype.card Ω)
    (d := (Fintype.card {ω // ω ∈ C ∩ A} : ℝ≥0∞))
    hC (by finiteness) hden (by finiteness)).mpr
  simp only [div_eq_mul_inv]
  ac_rfl

/-- A uniform indicator expectation is the corresponding real conditioned
cardinality ratio. -/
lemma uniform_subtype_expect_indicator_eq_card_div
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Ω → Prop) :
    (𝔼 ω : Ω, if p ω then (1 : ℝ) else 0) =
      (Fintype.card {ω // p ω} : ℝ) / Fintype.card Ω := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  calc
    (∑ ω : Ω, if p ω then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun ω : Ω => p ω).card : ℝ) := by
      exact Finset.sum_boole (R := ℝ) (fun ω : Ω => p ω) Finset.univ
    _ = (Fintype.card {ω // p ω} : ℝ) := by
      rw [Fintype.card_subtype]

/-- The same statement is a conditional probability on any nonempty finite
conditioned carrier.  The subtype's uniform expectation normalizes by the
conditioned carrier, not by the original carrier. -/
theorem conditioned_expect_hasOrderedCrossings_east_le
    {Ω : Type*} [Fintype Ω] (C : Set Ω) [Fintype C] [Nonempty C]
    (h : Ω → Lattice → ℤ) (x : Lattice) (n m k : ℕ) (hm : 1 ≤ m)
    (hbranch : LeftBoundaryPlusBranching (fun ω : C => h ω.1) x n k) :
    (𝔼 ω : C, if HasOrderedCrossings (h ω.1) x n 0 1 (2 * m)
      then (1 : ℝ) else 0) ≤ 1 - ((k : ℝ) ^ (48 * n + 1))⁻¹ :=
  expect_hasOrderedCrossings_east_le_one_sub_inv_pow
    (fun ω : C => h ω.1) x n m k hm hbranch


/-- ENNReal conditional-probability form of the literal ordered first-pair
bound.  This has the same normalization `μ(C ∩ A) / μC` as the rectangle field
of `FullPlaneConditional.ConditionalInput`, but it is a finite uniform-law
statement only and does not assert the published exponential tail. -/
theorem uniform_conditional_hasOrderedCrossings_east_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (C : Set Ω) [Fintype C] [Nonempty C]
    (h : Ω → Lattice → ℤ) (x : Lattice) (n m k : ℕ) (hm : 1 ≤ m)
    (hbranch : LeftBoundaryPlusBranching (fun ω : C => h ω.1) x n k) :
    let A : Set Ω := {ω | HasOrderedCrossings (h ω) x n 0 1 (2 * m)}
    (PMF.uniformOfFintype Ω).toMeasure (C ∩ A) /
        (PMF.uniformOfFintype Ω).toMeasure C ≤
      ENNReal.ofReal (1 - ((k : ℝ) ^ (48 * n + 1))⁻¹) := by
  classical
  let A : Set Ω := {ω | HasOrderedCrossings (h ω) x n 0 1 (2 * m)}
  let p : C → Prop := fun ω => HasOrderedCrossings (h ω.1) x n 0 1 (2 * m)
  let e : {ω // ω ∈ C ∩ A} ≃ {ω : C // p ω} := Equiv.mk
    (fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩)
    (fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩)
    (fun z => rfl) (fun z => rfl)
  change (PMF.uniformOfFintype Ω).toMeasure (C ∩ A) /
      (PMF.uniformOfFintype Ω).toMeasure C ≤ _
  rw [uniform_inter_div_eq_card_div C A, Fintype.card_congr e]
  have hcard : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hexpect := conditioned_expect_hasOrderedCrossings_east_le
    C h x n m k hm hbranch
  have hformula := uniform_subtype_expect_indicator_eq_card_div p
  calc
    (Fintype.card {ω : C // p ω} : ℝ≥0∞) / Fintype.card C =
        ENNReal.ofReal ((Fintype.card {ω : C // p ω} : ℝ) / Fintype.card C) := by
      rw [ENNReal.ofReal_div_of_pos hcard]
      simp only [ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (𝔼 ω : C, if p ω then (1 : ℝ) else 0) := by
      rw [hformula]
    _ ≤ ENNReal.ofReal (1 - ((k : ℝ) ^ (48 * n + 1))⁻¹) := by
      exact ENNReal.ofReal_le_ofReal hexpect


#print axioms not_hasOrderedCrossings_east_of_leftBoundaryAllPlus
#print axioms expect_hasOrderedCrossings_east_le_one_sub_inv_pow
#print axioms expect_hasOrderedCrossings_east_lt_one
#print axioms uniform_inter_div_eq_card_div
#print axioms uniform_subtype_expect_indicator_eq_card_div
#print axioms conditioned_expect_hasOrderedCrossings_east_le
#print axioms uniform_conditional_hasOrderedCrossings_east_le

end
end SquareIce.CrossingFirstMoment.OrderedFirstPair
