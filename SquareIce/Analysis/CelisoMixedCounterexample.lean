import SquareIce.Components.ActualCelisoSymmetry
import SquareIce.TorusLimit.FiniteExpectation

/-!
# The actual mixed forward-gradient entry need not vanish

The transposition identity in `ActualCelisoSymmetry` proves equality of the
 diagonal entries, but it gives no cancellation of the mixed entry.  We write
 the mixed entry in literal torus-arrow coordinates and evaluate it on the
 actual unconditioned `2 × 2` square-ice torus.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.CelisoSymmetry

open InfiniteVolume

lemma heightGradient_zero_eq_neg_arrow (x : Lattice) (ω : Environment) :
    heightGradient 0 x ω = -(arrow 1 ω (x + InfiniteVolume.step 0) : ℝ) := by
  have h := (normalizedHeight_rep ω (x + InfiniteVolume.step 0)).2
  have hx : x + InfiniteVolume.step 0 - (1, 0) = x := by abel
  rw [hx] at h
  have hc : (arrow 1 ω (x + InfiniteVolume.step 0) : ℝ) =
      (normalizedHeight ω x : ℝ) - normalizedHeight ω (x + InfiniteVolume.step 0) := by
    exact_mod_cast h
  unfold heightGradient
  linear_combination hc

lemma heightGradient_one_eq_arrow (x : Lattice) (ω : Environment) :
    heightGradient 1 x ω = (arrow 0 ω (x + InfiniteVolume.step 1) : ℝ) := by
  have h := (normalizedHeight_rep ω (x + InfiniteVolume.step 1)).1
  have hx : x + InfiniteVolume.step 1 - (0, 1) = x := by abel
  rw [hx] at h
  unfold heightGradient
  exact_mod_cast h.symm

lemma measurable_heightGradient (i : Axis) (x : Lattice) :
    Measurable (heightGradient i x) := by
  fin_cases i
  · change Measurable (heightGradient 0 x)
    rw [show heightGradient 0 x = fun ω => -(arrow 1 ω (x + InfiniteVolume.step 0) : ℝ) from
      funext (heightGradient_zero_eq_neg_arrow x)]
    exact (Int.cast_continuous.measurable.comp (measurable_arrow 1 (x + InfiniteVolume.step 0))).neg
  · change Measurable (heightGradient 1 x)
    rw [show heightGradient 1 x = fun ω => (arrow 0 ω (x + InfiniteVolume.step 1) : ℝ) from
      funext (heightGradient_one_eq_arrow x)]
    exact Int.cast_continuous.measurable.comp (measurable_arrow 0 (x + InfiniteVolume.step 1))

lemma heightGradientProductMoment_zero_one_eq_average (n : ℕ) [NeZero n]
    (x : Lattice) :
    heightGradientProductMoment (TorusLimit.finiteVolumeMeasure n) 0 1 x x =
      (∑ ω : IceEnvironment n,
        (-(ω.1.arrow (TorusLimit.vertexMod n (x + InfiniteVolume.step 0)) 1).value) *
          (ω.1.arrow (TorusLimit.vertexMod n (x + InfiniteVolume.step 1)) 0).value) /
        Fintype.card (IceEnvironment n) := by
  unfold heightGradientProductMoment
  rw [TorusLimit.integral_finiteVolumeMeasure_eq_average]
  · simp_rw [heightGradient_zero_eq_neg_arrow, heightGradient_one_eq_arrow,
      TorusLimit.periodicLift_arrow, TorusLimit.coe_arrowIntValue]
  · exact (measurable_heightGradient 0 x).mul (measurable_heightGradient 1 x)

end SquareIce.CelisoSymmetry

namespace SquareIce.CelisoSymmetry.TwoByTwo

/-- Integer form of the ice rule on the `2 × 2` torus.  Unlike the general
real-valued predicate, this form has a computable finite decision procedure. -/
def iceAtInt (ω : Vertex 2 → Fin 2 → Arrow) (x : Vertex 2) : Prop :=
  (∑ i, ((TorusLimit.arrowIntValue (ω x i) : ℤ) -
    TorusLimit.arrowIntValue (ω (x - Torus.step 2 i) i))) = 0

/-- The raw arrow fields satisfying the integer ice rule. -/
def IceRaw (ω : Vertex 2 → Fin 2 → Arrow) : Prop := ∀ x, iceAtInt ω x

/-- A computably enumerable presentation of the actual finite state space. -/
def Raw := {ω : Vertex 2 → Fin 2 → Arrow // IceRaw ω}

instance : DecidablePred IceRaw := by
  unfold IceRaw iceAtInt
  infer_instance

instance : Fintype Raw := Subtype.fintype _

lemma iceAtInt_iff (ω : Vertex 2 → Fin 2 → Arrow) (x : Vertex 2) :
    iceAtInt ω x ↔ IceAt (Configuration.mk ω) x := by
  constructor
  · intro h
    unfold IceAt
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    simpa only [Int.cast_sum, Int.cast_sub, TorusLimit.coe_arrowIntValue,
      Int.cast_zero] using h'
  · intro h
    unfold IceAt at h
    simp only [← TorusLimit.coe_arrowIntValue] at h
    exact_mod_cast h

/-- The computable raw presentation is exactly the actual uniform-torus state
space; no alternative or auxiliary finite model is used in the count. -/
def rawEquiv : Raw ≃ IceEnvironment 2 where
  toFun ω := ⟨⟨ω.1⟩, fun x => (iceAtInt_iff ω.1 x).mp (ω.2 x)⟩
  invFun ω := ⟨ω.1.arrow, fun x => (iceAtInt_iff ω.1.arrow x).mpr (ω.2 x)⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_raw : Fintype.card Raw = 18 := by decide

lemma card_iceEnvironment : Fintype.card (IceEnvironment 2) = 18 := by
  rw [← card_raw]
  exact Fintype.card_congr rawEquiv.symm

/-- The mixed forward-gradient numerator in raw integer-arrow coordinates. -/
def mixedNumeratorInt (ω : Raw) : ℤ :=
  -(TorusLimit.arrowIntValue
      (ω.1 (TorusLimit.vertexMod 2 ((0, 0) + InfiniteVolume.step 0)) 1)) *
    TorusLimit.arrowIntValue
      (ω.1 (TorusLimit.vertexMod 2 ((0, 0) + InfiniteVolume.step 1)) 0)

/-- Kernel-checked enumeration of all eighteen genuine torus configurations. -/
lemma sum_mixedNumeratorInt : (∑ ω : Raw, mixedNumeratorInt ω) = 2 := by decide

lemma sum_mixedNumeratorInt_real : (∑ ω : Raw, (mixedNumeratorInt ω : ℝ)) = 2 := by
  exact_mod_cast sum_mixedNumeratorInt

end SquareIce.CelisoSymmetry.TwoByTwo

namespace SquareIce.CelisoSymmetry

open InfiniteVolume

/-- The actual unconditioned `2 × 2` square-ice torus is a finite-cell
counterexample to cancellation of the mixed forward-gradient entry. -/
theorem heightGradientProductMoment_finiteVolume_two :
    heightGradientProductMoment (TorusLimit.finiteVolumeMeasure 2) 0 1 0 0 = 1 / 9 := by
  rw [heightGradientProductMoment_zero_one_eq_average, TwoByTwo.card_iceEnvironment]
  have hcomp (r : TwoByTwo.Raw) :
      (TwoByTwo.mixedNumeratorInt r : ℝ) =
        (-((TwoByTwo.rawEquiv r).1.arrow
          (TorusLimit.vertexMod 2 ((0, 0) + InfiniteVolume.step 0)) 1).value) *
          ((TwoByTwo.rawEquiv r).1.arrow
            (TorusLimit.vertexMod 2 ((0, 0) + InfiniteVolume.step 1)) 0).value := by
    simp [TwoByTwo.rawEquiv, TwoByTwo.mixedNumeratorInt,
      ← TorusLimit.coe_arrowIntValue]
    rfl
  rw [← Fintype.sum_equiv TwoByTwo.rawEquiv _ _ hcomp,
    TwoByTwo.sum_mixedNumeratorInt_real]
  norm_num

/-- Each oriented forward height increment has absolute value one. -/
lemma heightGradient_sq_eq_one (i : Axis) (x : Lattice) (ω : Environment) :
    (heightGradient i x ω) ^ 2 = 1 := by
  fin_cases i
  · change (heightGradient 0 x ω) ^ 2 = 1
    rw [heightGradient_zero_eq_neg_arrow]
    rcases arrow_pm 1 ω (x + InfiniteVolume.step 0) with h | h <;>
      rw [h] <;> norm_num
  · change (heightGradient 1 x ω) ^ 2 = 1
    rw [heightGradient_one_eq_arrow]
    rcases arrow_pm 0 ω (x + InfiniteVolume.step 1) with h | h <;>
      rw [h] <;> norm_num

/-- On the same counterexample torus, both diagonal entries are exactly one.
Thus transpose isotropy holds while the mixed entry is nonzero. -/
theorem integral_heightGradient_sq_finiteVolume_eq_one (n : ℕ) [NeZero n]
    (i : Axis) (x : Lattice) :
    (∫ ω, (heightGradient i x ω) ^ 2 ∂TorusLimit.finiteVolumeMeasure n) = 1 := by
  simp_rw [heightGradient_sq_eq_one]
  simp

/-- Translation propagates the counterexample to every lattice base point.
In particular, averaging over a checkerboard translation cannot remove it. -/
theorem heightGradientProductMoment_finiteVolume_two_all (x : Lattice) :
    heightGradientProductMoment (TorusLimit.finiteVolumeMeasure 2) 0 1 x x = 1 / 9 := by
  have h := heightGradientProductMoment_translate
    (measurePreserving_translate_finiteVolume 2) 0 1 (0 : Lattice) (0 : Lattice) x
  simp only [zero_add] at h
  rw [h]
  exact heightGradientProductMoment_finiteVolume_two

theorem heightGradientProductMoment_finiteVolume_two_ne_zero :
    heightGradientProductMoment (TorusLimit.finiteVolumeMeasure 2) 0 1 0 0 ≠ 0 := by
  rw [heightGradientProductMoment_finiteVolume_two]
  norm_num

#print axioms heightGradient_zero_eq_neg_arrow
#print axioms heightGradient_one_eq_arrow
#print axioms heightGradientProductMoment_zero_one_eq_average
#print axioms TwoByTwo.card_iceEnvironment
#print axioms TwoByTwo.sum_mixedNumeratorInt
#print axioms heightGradientProductMoment_finiteVolume_two
#print axioms integral_heightGradient_sq_finiteVolume_eq_one
#print axioms heightGradientProductMoment_finiteVolume_two_all
#print axioms heightGradientProductMoment_finiteVolume_two_ne_zero

end SquareIce.CelisoSymmetry
