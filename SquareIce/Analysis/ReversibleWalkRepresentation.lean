import SquareIce.Analysis.ReversibleExplicitSimpleWalk
import SquareIce.Analysis.ReversibleSimpleWalk

/-!
# Transport between the two explicit simple-walk path representations

The frozen geometric-time package indexes its four steps by `Fin 4`, while
the integrated finite-path package uses `Axis × Bool`.  This module gives a
computable equivalence between them and transports endpoints, finite sums,
real expectations, and vector averages.  It does not construct a stopped
measure and adds no height or integrability hypothesis.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.ReversibleWalkRepresentation

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Analysis.ReversibleHeightResolvent

noncomputable section

/-- The order `+e₀, -e₀, +e₁, -e₁` on `Fin 4` is the signed-axis
representation used by the integrated walk. -/
def finFourChoiceEquiv : Fin 4 ≃ Axis × Bool where
  toFun := ![((0 : Axis), true), ((0 : Axis), false),
    ((1 : Axis), true), ((1 : Axis), false)]
  invFun
    | (0, true) => 0
    | (0, false) => 1
    | (1, true) => 2
    | (1, false) => 3
  left_inv u := by fin_cases u <;> rfl
  right_inv d := by
    rcases d with ⟨i, b⟩
    fin_cases i <;> cases b <;> rfl

/-- Pointwise transport of a finite path. -/
def pathEquiv (n : ℕ) : (Fin n → Fin 4) ≃ (Fin n → Axis × Bool) :=
  Equiv.piCongrRight (fun _ : Fin n => finFourChoiceEquiv)

/-- The explicit equivalence preserves each signed lattice step. -/
lemma walkStep_finFourChoiceEquiv (u : Fin 4) :
    ReversibleHeightResolvent.SimpleWalk.walkStep (finFourChoiceEquiv u) =
      ReversibleSimpleWalk.walkStep u := by
  fin_cases u <;> rfl

/-- The transported finite path has exactly the frozen package's endpoint. -/
theorem walkEndpoint_pathEquiv {n : ℕ} (p : Fin n → Fin 4) :
    ReversibleHeightResolvent.SimpleWalk.walkEndpoint (pathEquiv n p) =
      ReversibleSimpleWalk.walkPosition p := by
  unfold ReversibleHeightResolvent.SimpleWalk.walkEndpoint
    ReversibleSimpleWalk.walkPosition
  apply Finset.sum_congr rfl
  intro i hi
  exact walkStep_finFourChoiceEquiv (p i)

/-- Reindexing by `pathEquiv` identifies the two unnormalized finite-path
sums in any additive commutative group. -/
theorem walkSum_eq_finFour_sum {A : Type*} [AddCommGroup A]
    (F : Lattice → A) (n : ℕ) :
    ReversibleHeightResolvent.SimpleWalk.walkSum F n =
      ∑ p : Fin n → Fin 4, F (ReversibleSimpleWalk.walkPosition p) := by
  unfold ReversibleHeightResolvent.SimpleWalk.walkSum
  calc
    (∑ q : Fin n → Axis × Bool,
        F (ReversibleHeightResolvent.SimpleWalk.walkEndpoint q)) =
        ∑ p : Fin n → Fin 4,
          F (ReversibleHeightResolvent.SimpleWalk.walkEndpoint (pathEquiv n p)) :=
      ((pathEquiv n).sum_comp (fun q =>
        F (ReversibleHeightResolvent.SimpleWalk.walkEndpoint q))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [walkEndpoint_pathEquiv]

/-- Frozen `walkExpected` and integrated `walkExpectation` are the same real
expectation, including the common factor `(1/4)^n`. -/
theorem walkExpectation_eq_walkExpected (F : Lattice → ℝ) (n : ℕ) :
    ReversibleHeightResolvent.SimpleWalk.walkExpectation F n =
      ReversibleSimpleWalk.walkExpected F n := by
  unfold ReversibleHeightResolvent.SimpleWalk.walkExpectation
    ReversibleSimpleWalk.walkExpected
  rw [walkSum_eq_finFour_sum]

/-- Vector form of finite-path transport, before specializing to translated
observables. -/
theorem walkVectorAverage_eq_finFour_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (F : Lattice → E) (n : ℕ) :
    ReversibleHeightResolvent.SimpleWalk.walkVectorAverage F n =
      (1 / 4 : ℂ) ^ n •
        ∑ p : Fin n → Fin 4, F (ReversibleSimpleWalk.walkPosition p) := by
  unfold ReversibleHeightResolvent.SimpleWalk.walkVectorAverage
  rw [walkSum_eq_finFour_sum]

/-- The frozen translated-observable average is definitionally the integrated
vector average after the path reindexing. -/
theorem walkVectorAverage_translate_eq_walkTranslateAverage
    (D : StationaryModel) (f : D.H) (n : ℕ) :
    ReversibleHeightResolvent.SimpleWalk.walkVectorAverage
        (fun z => D.translateL z f) n =
      ReversibleSimpleWalk.walkTranslateAverage D n f := by
  rw [walkVectorAverage_eq_finFour_sum]
  unfold ReversibleSimpleWalk.walkTranslateAverage
  congr 1
  push_cast
  rfl

/-- The two exact operator-power formulas have the same right-hand side. -/
theorem latticeAverage_pow_eq_simpleWalkOperator_pow
    (D : StationaryModel) (f : D.H) (n : ℕ) :
    (ReversibleHeightResolvent.latticeAverage D ^ n) f =
      (ReversibleHeightIdentity.simpleWalkOperator D ^ n) f := by
  rw [ReversibleHeightResolvent.SimpleWalk.latticeAverage_pow_eq_walkVectorAverage,
    ReversibleSimpleWalk.simpleWalkOperator_pow_apply,
    walkVectorAverage_translate_eq_walkTranslateAverage]

end

end SquareIce.Analysis.ReversibleWalkRepresentation
