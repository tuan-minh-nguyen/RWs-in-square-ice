import SquareIce.Components.ActualComponentBandBridge

/-!
# Finite-range realization of an actual component band: exact obstruction

`FiniteRangeFaceField` asks for finiteness of the range of a map into the
*whole function space* `Lattice → ℝ`, together with exact covariance under all
translations.  This is much stronger than boundedness or finite same-scale
fibres.  Translation restricts to a permutation of that finite range.  We prove
the resulting common-period obstruction for the literal `ActualBandData.value`.

For a finite marked family this gives an exact characterization: a realization
exists if and only if the literal band is identically zero.  The forward
implication uses the proved finite support of the actual component potentials.
The last section constructs the zero realization, including the scale regime
where the radius inequalities make every fibre empty.  No construction for a
nonzero band, and no band covariance theorem, is asserted here.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce
namespace ComponentBandBridge

open Components InfiniteVolume InfiniteVolume.StationaryCellTrial

noncomputable section

namespace FiniteRangeFaceField

/-- Spatial translation as a permutation of the finite range of whole face
functions.  Covariance proves that the translated function is again in the
range; the inverse is translation by `-z`. -/
def shiftRange (G : FiniteRangeFaceField) (z : Lattice) :
    (Set.range G.data.toFun) ≃ (Set.range G.data.toFun) where
  toFun H := ⟨fun x => H.1 (x + z), by
    obtain ⟨ω, hω⟩ := H.2
    refine ⟨translate z ω, ?_⟩
    funext x
    rw [G.covariant, hω]⟩
  invFun H := ⟨fun x => H.1 (x - z), by
    obtain ⟨ω, hω⟩ := H.2
    refine ⟨translate (-z) ω, ?_⟩
    funext x
    rw [show x - z = x + (-z) by abel]
    rw [G.covariant, hω]⟩
  left_inv H := by
    apply Subtype.ext
    funext x
    dsimp
    abel
  right_inv H := by
    apply Subtype.ext
    funext x
    dsimp
    abel

@[simp] lemma shiftRange_apply (G : FiniteRangeFaceField) (z : Lattice)
    (H : Set.range G.data.toFun) (x : Lattice) :
    (shiftRange G z H).1 x = H.1 (x + z) := rfl

/-- Iterating the range permutation translates by the corresponding integer
multiple of `z`. -/
lemma shiftRange_pow_apply (G : FiniteRangeFaceField) (z : Lattice)
    (n : ℕ) (H : Set.range G.data.toFun) (x : Lattice) :
    ((shiftRange G z ^ n) H).1 x = H.1 (x + (n : ℤ) • z) := by
  induction n generalizing H x with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change ((shiftRange G z ^ n) H).1 (x + z) = H.1 (x + ((n + 1 : ℕ) : ℤ) • z)
      rw [ih]
      push_cast
      rw [add_zsmul, one_zsmul]
      abel

/-- Every finite-range covariant face field has a common nonzero-integer
period in every prescribed direction.  The same period works for all
environments and all faces. -/
theorem exists_common_period (G : FiniteRangeFaceField) (z : Lattice) :
    ∃ n : ℕ, 0 < n ∧ ∀ ω x,
      G.data.toFun ω (x + (n : ℤ) • z) = G.data.toFun ω x := by
  classical
  let _ := G.data.finite_range.fintype
  let e := shiftRange G z
  refine ⟨orderOf e, orderOf_pos e, ?_⟩
  intro ω x
  let H : Set.range G.data.toFun := ⟨G.data.toFun ω, ⟨ω, rfl⟩⟩
  calc
    G.data.toFun ω (x + (orderOf e : ℤ) • z) = ((e ^ orderOf e) H).1 x :=
      (shiftRange_pow_apply G z (orderOf e) H x).symm
    _ = ((1 : Equiv.Perm (Set.range G.data.toFun)) H).1 x := by
      rw [pow_orderOf_eq_one]
    _ = G.data.toFun ω x := rfl

/-- In particular, there is one nonzero horizontal lattice vector which is a
period of every function in the range. -/
theorem exists_nonzero_horizontal_period (G : FiniteRangeFaceField) :
    ∃ z : Lattice, z ≠ 0 ∧ ∀ ω x,
      G.data.toFun ω (x + z) = G.data.toFun ω x := by
  obtain ⟨n, hn, h⟩ := FiniteRangeFaceField.exists_common_period G (1, 0)
  refine ⟨((n : ℤ), 0), ?_, ?_⟩
  · intro hz
    have : (n : ℤ) = 0 := congrArg Prod.fst hz
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) this
  · intro ω x
    simpa using h ω x

end FiniteRangeFaceField

namespace SameScaleFiniteRangeRealization

variable {ι : Type*} {B : ActualBandData ι} (R : SameScaleFiniteRangeRealization B)

/-- A realization of the literal band forces a common period in every fixed
lattice direction, simultaneously for all environments and faces. -/
theorem exists_common_period (R : SameScaleFiniteRangeRealization B) (z : Lattice) :
    ∃ n : ℕ, 0 < n ∧ ∀ (ω : Environment) (x : Lattice),
      B.value (x + (n : ℤ) • z) ω = B.value x ω := by
  obtain ⟨n, hn, h⟩ := FiniteRangeFaceField.exists_common_period R.field z
  refine ⟨n, hn, ?_⟩
  intro ω x
  rw [← R.value_eq, ← R.value_eq]
  exact h ω x

/-- Necessary condition for any realization: the actual signed band has a
single nonzero horizontal period valid on every environment. -/
theorem exists_nonzero_horizontal_period
    (R : SameScaleFiniteRangeRealization B) :
    ∃ z : Lattice, z ≠ 0 ∧ ∀ (ω : Environment) (x : Lattice),
      B.value (x + z) ω = B.value x ω := by
  obtain ⟨z, hz, h⟩ := FiniteRangeFaceField.exists_nonzero_horizontal_period R.field
  refine ⟨z, hz, ?_⟩
  intro ω x
  rw [← R.value_eq, ← R.value_eq]
  exact h ω x

/-- If the literal band has no common nonzero period at all, the current
`SameScaleFiniteRangeRealization` interface is uninhabited. -/
theorem isEmpty_of_no_common_period
    (hnonperiodic : ∀ z : Lattice, z ≠ 0 → ∃ (ω : Environment) (x : Lattice),
      B.value (x + z) ω ≠ B.value x ω) :
    IsEmpty (SameScaleFiniteRangeRealization B) where
  false R := by
    obtain ⟨z, hz, hper⟩ := SameScaleFiniteRangeRealization.exists_nonzero_horizontal_period R
    obtain ⟨ω, x, hne⟩ := hnonperiodic z hz
    exact hne (hper ω x)

end SameScaleFiniteRangeRealization

namespace ActualBandData

variable {ι : Type*} (B : ActualBandData ι)

/-- Below radius `1/2`, the same-scale inequalities are incompatible with the
proved lower bound `1 ≤ dualRadius`. -/
lemma components_eq_empty_of_two_scale_lt_one
    (ht : 2 * B.scale < 1) (x : Lattice) (ω : Environment) :
    B.components x ω = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hband := (B.mem_components).mp hi
  have hr := one_le_dualRadius (normalizedHeight ω) (B.seed i)
    (B.finiteComponent ω i)
  linarith [hband.2.2]

lemma value_eq_zero_of_two_scale_lt_one
    (ht : 2 * B.scale < 1) (x : Lattice) (ω : Environment) :
    B.value x ω = 0 := by
  rw [B.value_eq_sum, B.components_eq_empty_of_two_scale_lt_one ht]
  simp

/-- For a finite marked family, the whole band has finite support in space at
each fixed environment: it is contained in the finite union of the actual
component-potential supports. -/
theorem finite_support_value [Finite ι] (ω : Environment) :
    (Function.support (fun x => B.value x ω)).Finite := by
  classical
  have hU : (⋃ i, Function.support (componentPotential (normalizedHeight ω)
      (B.seed i) (B.finiteComponent ω i))).Finite :=
    Set.finite_iUnion (fun i => componentPotential_finite _ _ _)
  apply hU.subset
  intro x hx
  simp only [Function.mem_support] at hx
  simp only [Set.mem_iUnion, Function.mem_support]
  by_contra h
  simp only [not_exists, not_ne_iff] at h
  apply hx
  rw [B.value_eq_sum]
  simp [h]

end ActualBandData

namespace SameScaleFiniteRangeRealization

variable {ι : Type*} {B : ActualBandData ι}

/-- A realized finite-family band is identically zero.  For each environment
its spatial support is finite, while the realization supplies a nonzero common
period; iterating that period would embed `ℕ` in the support. -/
theorem value_eq_zero_of_finite [Finite ι]
    (R : SameScaleFiniteRangeRealization B) (ω : Environment) (x : Lattice) :
    B.value x ω = 0 := by
  classical
  obtain ⟨z, hz, hper⟩ := R.exists_nonzero_horizontal_period
  by_contra hx
  have hp : Function.Periodic (fun y => B.value y ω) z := hper ω
  let f : ℕ → Lattice := fun k => x + k • z
  have hmem : ∀ k, f k ∈ Function.support (fun y => B.value y ω) := by
    intro k
    change B.value (x + k • z) ω ≠ 0
    have hval : B.value (x + k • z) ω = B.value x ω := hp.nsmul k x
    rw [hval]
    exact hx
  have hf : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    have hzsmul : a • z = b • z := add_left_cancel hab
    have hzsmul' : (a : ℤ) • z = (b : ℤ) • z := by
      simpa only [Nat.cast_smul_eq_nsmul] using hzsmul
    have hzero : (((a : ℤ) - (b : ℤ)) • z) = 0 := by
      rw [sub_smul, hzsmul', sub_self]
    rcases smul_eq_zero.mp hzero with hab' | hz'
    · have hc : (a : ℤ) = (b : ℤ) := sub_eq_zero.mp hab'
      exact_mod_cast hc
    · exact (hz hz').elim
  have hrangeInf : (Set.range f).Infinite := by
    rw [← Set.image_univ]
    exact Set.infinite_univ.image hf.injOn
  have hrangeFin : (Set.range f).Finite :=
    (B.finite_support_value ω).subset (by
      rintro y ⟨k, rfl⟩
      exact hmem k)
  exact hrangeInf.not_finite hrangeFin

/-- Consequently no nonzero band on a finite marked family can inhabit the
current realization interface. -/
theorem isEmpty_of_finite_and_nonzero [Finite ι]
    (hne : ∃ (ω : Environment) (x : Lattice), B.value x ω ≠ 0) :
    IsEmpty (SameScaleFiniteRangeRealization B) where
  false R := by
    obtain ⟨ω, x, hx⟩ := hne
    exact hx (value_eq_zero_of_finite R ω x)

end SameScaleFiniteRangeRealization

/-- The identically zero finite-range face field. -/
def zeroFiniteRangeFaceField : FiniteRangeFaceField where
  data :=
    { toFun := fun _ _ => 0
      measurable_toFun := measurable_const
      finite_range := Set.finite_singleton (0 : Lattice → ℝ) |>.subset (by
        rintro _ ⟨ω, rfl⟩
        rfl) }
  covariant := by intros; rfl

/-- The zero field realizes precisely an identically zero literal band. -/
def realizationOfValueEqZero {ι : Type*} (B : ActualBandData ι)
    (hzero : ∀ (ω : Environment) (x : Lattice), B.value x ω = 0) :
    SameScaleFiniteRangeRealization B where
  field := zeroFiniteRangeFaceField
  value_eq ω x := by
    change 0 = B.value x ω
    exact (hzero ω x).symm

/-- An actual realization in the scale regime where the literal band is
identically zero.  This says nothing about positive, nonempty bands. -/
def realizationOfTwoScaleLtOne {ι : Type*} (B : ActualBandData ι)
    (ht : 2 * B.scale < 1) : SameScaleFiniteRangeRealization B :=
  realizationOfValueEqZero B (fun ω x =>
    B.value_eq_zero_of_two_scale_lt_one ht x ω)

/-- Exact finite-family refinement: the present interface can realize only the
zero band, and every identically zero literal band is realized by the zero
field. -/
theorem nonempty_realization_iff_value_eq_zero {ι : Type*} [Finite ι]
    (B : ActualBandData ι) :
    Nonempty (SameScaleFiniteRangeRealization B) ↔
      ∀ (ω : Environment) (x : Lattice), B.value x ω = 0 := by
  constructor
  · rintro ⟨R⟩
    exact SameScaleFiniteRangeRealization.value_eq_zero_of_finite R
  · intro hzero
    exact ⟨realizationOfValueEqZero B hzero⟩

#print axioms FiniteRangeFaceField.shiftRange
#print axioms FiniteRangeFaceField.shiftRange_pow_apply
#print axioms FiniteRangeFaceField.exists_common_period
#print axioms FiniteRangeFaceField.exists_nonzero_horizontal_period
#print axioms SameScaleFiniteRangeRealization.exists_common_period
#print axioms SameScaleFiniteRangeRealization.exists_nonzero_horizontal_period
#print axioms SameScaleFiniteRangeRealization.isEmpty_of_no_common_period
#print axioms ActualBandData.components_eq_empty_of_two_scale_lt_one
#print axioms ActualBandData.value_eq_zero_of_two_scale_lt_one
#print axioms ActualBandData.finite_support_value
#print axioms SameScaleFiniteRangeRealization.value_eq_zero_of_finite
#print axioms SameScaleFiniteRangeRealization.isEmpty_of_finite_and_nonzero
#print axioms zeroFiniteRangeFaceField
#print axioms realizationOfValueEqZero
#print axioms realizationOfTwoScaleLtOne
#print axioms nonempty_realization_iff_value_eq_zero

end
end ComponentBandBridge
end SquareIce
