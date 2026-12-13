import SquareIce.SixVertex.Winding.HorizontalZeroWindingLaw
import SquareIce.TorusLimit.FiniteExpectation

/-!
# The normalized both-winding law through the horizontal sector

The existing `zeroWindingMeasure` is the uniform law on both zero-winding
constraints.  This module identifies its inclusion pushforward with the
second step of conditioning the horizontal-zero-winding law on balancedness.
It also gives the corresponding exact reweighting formula for every real
observable.  On an even nonzero torus the Radon--Nikodym weight is written
with the literal unit-weight source normalizer `Z6Vn 1 n n (n / 2)`.

Everything here is a finite uniform-measure identity.  No torus limit,
infinite-volume Gibbs law, or independence statement is asserted.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexWindingDictionary
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.TorusLimit

noncomputable section

open Classical

instance horizontalZeroWindingBalancedMeasurableSpace (n : ℕ) [NeZero n] :
    MeasurableSpace (HorizontalZeroWindingBalancedEnvironment n) := ⊤

instance horizontalZeroWindingBalancedMeasurableSingletonClass (n : ℕ)
    [NeZero n] :
    MeasurableSingletonClass (HorizontalZeroWindingBalancedEnvironment n) :=
  ⟨fun _ => trivial⟩

/-- Inclusion of a both-zero-winding configuration in the horizontal-zero
sector.  Its first component supplies precisely the remaining balanced event. -/
def zeroWindingToHorizontalZeroWinding (n : ℕ) [NeZero n]
    (ω : ZeroWindingEnvironment n) : HorizontalZeroWindingEnvironment n :=
  ⟨ω.1, ω.2.2⟩

/-- Uniform finite probability measures are preserved by an equivalence,
including when its source and target are different subtype presentations. -/
private lemma uniformPmfMeasure_map_equiv_between
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (e : α ≃ β) :
    Measure.map e (PMF.uniformOfFintype α).toMeasure =
      (PMF.uniformOfFintype β).toMeasure := by
  classical
  ext s hs
  let _ := Fintype.ofFinite s
  let _ := Fintype.ofFinite (e ⁻¹' s)
  rw [Measure.map_apply Measurable.of_discrete hs]
  rw [PMF.toMeasure_uniformOfFintype_apply _ hs,
    PMF.toMeasure_uniformOfFintype_apply _ (hs.preimage Measurable.of_discrete)]
  have he : (e ⁻¹' s : Set α) ≃ s := e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr he, Fintype.card_congr e]

/-- The normalized both-zero-winding law, included in the horizontal-zero
sector, is exactly the horizontal law conditioned on balancedness. -/
theorem zeroWindingMeasure_map_horizontalZeroWinding (n : ℕ) [NeZero n]
    [Nonempty (HorizontalZeroWindingEnvironment n)]
    [Nonempty (ZeroWindingEnvironment n)] :
    Measure.map (zeroWindingToHorizontalZeroWinding n) (zeroWindingMeasure n) =
      (horizontalZeroWindingMeasure n)[|{ω | Balanced ω.1}] := by
  let e := (horizontalZeroWindingBalancedEquiv n).symm
  let _ : Nonempty (HorizontalZeroWindingBalancedEnvironment n) :=
    ⟨e (Classical.choice ‹Nonempty (ZeroWindingEnvironment n)›)⟩
  let _ : Fintype {ω : HorizontalZeroWindingEnvironment n // Balanced ω.1} :=
    horizontalZeroWindingBalancedFintype n
  let _ : Nonempty {ω : HorizontalZeroWindingEnvironment n // Balanced ω.1} :=
    ‹Nonempty (HorizontalZeroWindingBalancedEnvironment n)›
  let _ : MeasurableSpace {ω : HorizontalZeroWindingEnvironment n // Balanced ω.1} :=
    horizontalZeroWindingBalancedMeasurableSpace n
  let _ : MeasurableSingletonClass
      {ω : HorizontalZeroWindingEnvironment n // Balanced ω.1} :=
    horizontalZeroWindingBalancedMeasurableSingletonClass n
  change Measure.map ((fun ω : HorizontalZeroWindingBalancedEnvironment n => ω.1) ∘ e)
    (PMF.uniformOfFintype (ZeroWindingEnvironment n)).toMeasure = _
  rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rw [uniformPmfMeasure_map_equiv_between e]
  exact uniformPmfMeasure_map_subtype
    (α := HorizontalZeroWindingEnvironment n) (fun ω => Balanced ω.1)
    Measurable.of_discrete
    (show MeasurableSet {ω : HorizontalZeroWindingEnvironment n | Balanced ω.1}
      from trivial)

/-- The finite Radon--Nikodym weight which selects balanced configurations in
the horizontal-zero sector and changes its unit normalization to the uniform
both-zero-winding normalization. -/
def bothWindingHorizontalWeight (n : ℕ) [NeZero n]
    (ω : HorizontalZeroWindingEnvironment n) : ℝ :=
  if Balanced ω.1 then
    Z6Vn 1 n n (n / 2) / Fintype.card (ZeroWindingEnvironment n)
  else 0

lemma bothWindingHorizontalWeight_nonneg (n : ℕ) [NeZero n] (hn : Even n)
    [Nonempty (HorizontalZeroWindingEnvironment n)]
    (ω : HorizontalZeroWindingEnvironment n) :
    0 ≤ bothWindingHorizontalWeight n ω := by
  unfold bothWindingHorizontalWeight
  split_ifs
  · rw [Z6Vn_unit_half_eq_card_horizontalZeroWinding n hn]
    positivity
  · exact le_rfl

/-- Every expectation under the horizontal-zero-winding law has the literal
restricted-partition-function denominator. -/
theorem integral_horizontalZeroWindingMeasure_eq_Z6Vn (n : ℕ) [NeZero n]
    [Nonempty (HorizontalZeroWindingEnvironment n)] (hn : Even n)
    (f : HorizontalZeroWindingEnvironment n → ℝ) :
    ∫ ω, f ω ∂horizontalZeroWindingMeasure n =
        (∑ ω, f ω) / Z6Vn 1 n n (n / 2) := by
  unfold horizontalZeroWindingMeasure
  rw [integral_uniformPmfMeasure,
    Z6Vn_unit_half_eq_card_horizontalZeroWinding n hn]

/-- The balanced indicator sum on the horizontal-zero sector is the sum over
both-zero-winding configurations, via the existing subtype equivalence. -/
private lemma sum_horizontalZeroWinding_balanced_indicator (n : ℕ) [NeZero n]
    (g : IceEnvironment n → ℝ) :
    (∑ ω : HorizontalZeroWindingEnvironment n,
        if Balanced ω.1 then g ω.1 else 0) =
      ∑ ω : ZeroWindingEnvironment n, g ω.1 := by
  classical
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype
    (p := fun ω : HorizontalZeroWindingEnvironment n => Balanced ω.1)
    (F := horizontalZeroWindingBalancedFintype n)
    (Finset.univ.filter fun ω : HorizontalZeroWindingEnvironment n => Balanced ω.1)
    (by simp) (fun ω => g ω.1)]
  exact Equiv.sum_comp (horizontalZeroWindingBalancedEquiv n)
    (fun ω : ZeroWindingEnvironment n => g ω.1)

/-- Exact observable-level bridge from horizontal-zero-winding conditioning to
both-zero-winding conditioning.  The weight and the measure on the left are
those of the horizontal sector; the right side is the actual uniform law on
both winding constraints. -/
theorem integral_bothWindingHorizontalWeight (n : ℕ) [NeZero n]
    [Nonempty (HorizontalZeroWindingEnvironment n)]
    [Nonempty (ZeroWindingEnvironment n)] (hn : Even n)
    (f : IceEnvironment n → ℝ) :
    ∫ ω, bothWindingHorizontalWeight n ω * f ω.1
        ∂horizontalZeroWindingMeasure n =
      ∫ ω, f ω.1 ∂zeroWindingMeasure n := by
  have hZ : (Fintype.card (ZeroWindingEnvironment n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero :
      Fintype.card (ZeroWindingEnvironment n) ≠ 0)
  have hQ : Z6Vn 1 n n (n / 2) ≠ 0 := by
    rw [Z6Vn_unit_half_eq_card_horizontalZeroWinding n hn]
    exact_mod_cast (Fintype.card_ne_zero :
      Fintype.card (HorizontalZeroWindingEnvironment n) ≠ 0)
  rw [integral_horizontalZeroWindingMeasure_eq_Z6Vn n hn]
  unfold zeroWindingMeasure
  rw [integral_uniformPmfMeasure]
  have hsum :
      (∑ ω : HorizontalZeroWindingEnvironment n,
          bothWindingHorizontalWeight n ω * f ω.1) =
        (Z6Vn 1 n n (n / 2) / Fintype.card (ZeroWindingEnvironment n)) *
          ∑ ω : ZeroWindingEnvironment n, f ω.1 := by
    calc
      (∑ ω : HorizontalZeroWindingEnvironment n,
          bothWindingHorizontalWeight n ω * f ω.1) =
          ∑ ω : HorizontalZeroWindingEnvironment n,
            if Balanced ω.1 then
              (Z6Vn 1 n n (n / 2) / Fintype.card (ZeroWindingEnvironment n)) *
                f ω.1
            else 0 := by
        apply Finset.sum_congr rfl
        intro ω _hω
        by_cases hω : Balanced ω.1 <;> simp [bothWindingHorizontalWeight, hω]
      _ = ∑ ω : ZeroWindingEnvironment n,
          (Z6Vn 1 n n (n / 2) / Fintype.card (ZeroWindingEnvironment n)) *
            f ω.1 :=
        sum_horizontalZeroWinding_balanced_indicator n
          (fun x => (Z6Vn 1 n n (n / 2) /
            Fintype.card (ZeroWindingEnvironment n)) * f x)
      _ = (Z6Vn 1 n n (n / 2) / Fintype.card (ZeroWindingEnvironment n)) *
          ∑ ω : ZeroWindingEnvironment n, f ω.1 := by
        rw [Finset.mul_sum]
  rw [hsum]
  field_simp

/-- In particular the source-normalized weight has horizontal expectation one,
not merely a formal inverse-normalization convention. -/
theorem integral_bothWindingHorizontalWeight_one (n : ℕ) [NeZero n]
    [Nonempty (HorizontalZeroWindingEnvironment n)]
    [Nonempty (ZeroWindingEnvironment n)] (hn : Even n) :
    ∫ ω, bothWindingHorizontalWeight n ω ∂horizontalZeroWindingMeasure n = 1 := by
  simpa using integral_bothWindingHorizontalWeight n hn (fun _ => (1 : ℝ))

/-- The reverse-conditioning probability is strictly positive on every even
nonzero torus with the two explicit sector laws. -/
theorem horizontalConditionedBalancedProbability_pos (n : ℕ) [NeZero n]
    [Nonempty (HorizontalZeroWindingEnvironment n)]
    [Nonempty (ZeroWindingEnvironment n)] (hn : Even n) :
    0 < horizontalConditionedBalancedProbability n := by
  rw [horizontalConditionedBalancedProbability_eq n hn,
    Z6Vn_unit_half_eq_card_horizontalZeroWinding n hn]
  positivity

end

end SquareIce.TorusLimit
