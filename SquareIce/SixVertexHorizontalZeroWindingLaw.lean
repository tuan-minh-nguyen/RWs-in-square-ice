import SquareIce.SixVertexWindingDictionary
import SquareIce.TorusLimit.BalancedConditioning

/-!
# The uniform horizontal-zero-winding law

This module gives the horizontal-zero-winding sector its own normalized finite
uniform law.  Its inclusion pushforward is the actual uniform finite-torus law
conditioned on `ZeroHorizontalWinding`.  On an even nonzero torus, the
normalizer is the literal unit-weight restricted partition function
`Z6Vn 1 n n (n / 2)`.  The probability of balancedness under this law is then
the both-zero-winding cardinality divided by that restricted partition
function.

Vertical half-filling is used only through the established equivalence with
horizontal zero winding.  No convergence, conditional sign law, or comparison
with the balanced-conditioned law is asserted.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexWindingDictionary
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.TorusLimit

noncomputable section

/-- The horizontal-zero-winding sector has the discrete finite measurable
structure used by its uniform law. -/
instance horizontalZeroWindingMeasurableSpace (n : ℕ) [NeZero n] :
    MeasurableSpace (HorizontalZeroWindingEnvironment n) := ⊤

instance horizontalZeroWindingMeasurableSingletonClass (n : ℕ) [NeZero n] :
    MeasurableSingletonClass (HorizontalZeroWindingEnvironment n) :=
  ⟨fun _ => trivial⟩

/-- The positive even checkerboard lies in the horizontal-zero-winding sector,
independently of the transposed balanced-sector construction. -/
noncomputable instance horizontalZeroWindingPositiveEvenNonempty (k : ℕ) :
    Nonempty (HorizontalZeroWindingEnvironment (2 * (k + 1))) :=
  ⟨⟨checkerEnvironment (2 * (k + 1)), (checker_zeroWinding (k + 1)).2⟩⟩

/-- The normalized uniform law on the horizontal-zero-winding sector. -/
noncomputable def horizontalZeroWindingMeasure (n : ℕ) [NeZero n]
    [Nonempty (HorizontalZeroWindingEnvironment n)] :
    Measure (HorizontalZeroWindingEnvironment n) :=
  (PMF.uniformOfFintype _).toMeasure

instance horizontalZeroWindingMeasure_isProbability (n : ℕ) [NeZero n]
    [Nonempty (HorizontalZeroWindingEnvironment n)] :
    IsProbabilityMeasure (horizontalZeroWindingMeasure n) := by
  unfold horizontalZeroWindingMeasure
  infer_instance

/-- Real probabilities under the horizontal-zero-winding uniform law are
explicit cardinality ratios. -/
lemma horizontalZeroWindingMeasure_real_apply_card (n : ℕ) [NeZero n]
    [Nonempty (HorizontalZeroWindingEnvironment n)]
    (s : Set (HorizontalZeroWindingEnvironment n)) [Fintype s] :
    (horizontalZeroWindingMeasure n).real s =
      (Fintype.card s : ℝ) / Fintype.card (HorizontalZeroWindingEnvironment n) := by
  classical
  rw [Measure.real_def]
  unfold horizontalZeroWindingMeasure
  erw [PMF.toMeasure_uniformOfFintype_apply s trivial]
  simp

/-- Inclusion pushes the horizontal-zero-winding uniform law forward to the
actual uniform torus law conditioned on horizontal zero winding. -/
theorem horizontalZeroWindingMeasure_map_val (n : ℕ) [NeZero n]
    [Nonempty (HorizontalZeroWindingEnvironment n)] :
    Measure.map (fun ω : HorizontalZeroWindingEnvironment n => ω.1)
        (horizontalZeroWindingMeasure n) =
      (uniformMeasure n)[|{ω | ZeroHorizontalWinding ω}] := by
  let _ : Fintype {ω : IceEnvironment n // ZeroHorizontalWinding ω} :=
    horizontalZeroWindingFintype n
  let _ : Nonempty {ω : IceEnvironment n // ZeroHorizontalWinding ω} :=
    ‹Nonempty (HorizontalZeroWindingEnvironment n)›
  let _ : MeasurableSpace {ω : IceEnvironment n // ZeroHorizontalWinding ω} :=
    horizontalZeroWindingMeasurableSpace n
  let _ : MeasurableSingletonClass
      {ω : IceEnvironment n // ZeroHorizontalWinding ω} :=
    horizontalZeroWindingMeasurableSingletonClass n
  simpa only [horizontalZeroWindingMeasure, uniformMeasure, uniformPMF,
    HorizontalZeroWindingEnvironment] using
    (uniformPmfMeasure_map_subtype (α := IceEnvironment n)
      (ZeroHorizontalWinding (n := n)) Measurable.of_discrete
      (show MeasurableSet {ω : IceEnvironment n | ZeroHorizontalWinding ω} from
        trivial))

/-- On an even nonzero torus, the restricted unit partition function is the
exact normalizer of every event under the horizontal-zero-winding law. -/
theorem horizontalZeroWindingMeasure_real_apply_eq_Z6Vn (n : ℕ) [NeZero n]
    [Nonempty (HorizontalZeroWindingEnvironment n)] (hn : Even n)
    (s : Set (HorizontalZeroWindingEnvironment n)) [Fintype s] :
    (horizontalZeroWindingMeasure n).real s =
      (Fintype.card s : ℝ) / Z6Vn 1 n n (n / 2) := by
  rw [horizontalZeroWindingMeasure_real_apply_card,
    Z6Vn_unit_half_eq_card_horizontalZeroWinding n hn]

/-- The balanced configurations inside the horizontal-zero-winding sector.
This is a presentation of the both-zero-winding sector, not a new independence
or product law. -/
def HorizontalZeroWindingBalancedEnvironment (n : ℕ) [NeZero n] :=
  {ω : HorizontalZeroWindingEnvironment n // Balanced ω.1}

noncomputable instance horizontalZeroWindingBalancedFintype (n : ℕ) [NeZero n] :
    Fintype (HorizontalZeroWindingBalancedEnvironment n) := by
  classical
  exact Subtype.fintype _

/-- Horizontal zero winding followed by balancedness is equivalent to the
actual conjunction of both zero-winding constraints. -/
def horizontalZeroWindingBalancedEquiv (n : ℕ) [NeZero n] :
    HorizontalZeroWindingBalancedEnvironment n ≃ ZeroWindingEnvironment n where
  toFun ω := ⟨ω.1.1, ⟨ω.2, ω.1.2⟩⟩
  invFun ω := ⟨⟨ω.1, ω.2.2⟩, ω.2.1⟩
  left_inv ω := by rfl
  right_inv ω := by rfl

@[simp] lemma card_horizontalZeroWindingBalancedEnvironment (n : ℕ) [NeZero n] :
    Fintype.card (HorizontalZeroWindingBalancedEnvironment n) =
      Fintype.card (ZeroWindingEnvironment n) :=
  Fintype.card_congr (horizontalZeroWindingBalancedEquiv n)

/-- Balancedness sampled after horizontal-zero-winding conditioning. -/
noncomputable def horizontalConditionedBalancedProbability (n : ℕ) [NeZero n]
    [Nonempty (HorizontalZeroWindingEnvironment n)] : ℝ :=
  (horizontalZeroWindingMeasure n).real {ω | Balanced ω.1}

/-- The exact reverse-conditioning probability: under the uniform
horizontal-zero-winding law, balancedness has probability equal to the
both-zero-winding count divided by the literal half-row partition function. -/
theorem horizontalConditionedBalancedProbability_eq (n : ℕ) [NeZero n]
    [Nonempty (HorizontalZeroWindingEnvironment n)] (hn : Even n) :
    horizontalConditionedBalancedProbability n =
      (Fintype.card (ZeroWindingEnvironment n) : ℝ) /
        Z6Vn 1 n n (n / 2) := by
  classical
  let _ : Fintype {ω : HorizontalZeroWindingEnvironment n // Balanced ω.1} :=
    horizontalZeroWindingBalancedFintype n
  unfold horizontalConditionedBalancedProbability
  rw [horizontalZeroWindingMeasure_real_apply_eq_Z6Vn n hn]
  have hcard : Fintype.card {ω : HorizontalZeroWindingEnvironment n |
      Balanced ω.1} = Fintype.card (ZeroWindingEnvironment n) := by
    change Fintype.card (HorizontalZeroWindingBalancedEnvironment n) = _
    exact card_horizontalZeroWindingBalancedEnvironment n
  rw [hcard]

end

end SquareIce.TorusLimit
