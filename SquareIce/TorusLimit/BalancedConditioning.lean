import SquareIce.TorusLimit.ZeroWindingWeakLimit
import Mathlib.Probability.ConditionalProbability

/-!
# Balanced conditioning and the two zero-winding constraints

DKKLM's balanced event on a rectangular square-ice torus says that every
vertical column has equally many left and right horizontal arrows. On the
square tori used here this is exactly the first component of `ZeroWinding`.
The second component is an additional condition, not part of balancedness.

This file proves the two period-height characterizations, identifies the
uniform subtype laws with conditioning of the actual unconditioned torus law,
and gives the corresponding exact identities after periodic lifting. No
infinite-volume identification is asserted.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

noncomputable section

/-- DKKLM's balanced condition on a square torus: the signed sum of horizontal
arrows vanishes in every vertical column. -/
def Balanced {n : ℕ} [NeZero n] (ω : IceEnvironment n) : Prop :=
  ∀ a : ZMod n, ∑ b : ZMod n, arrowIntValue (ω.1.arrow (a, b) 0) = 0

/-- The additional zero-winding condition in the horizontal direction. -/
def ZeroHorizontalWinding {n : ℕ} [NeZero n] (ω : IceEnvironment n) : Prop :=
  ∀ b : ZMod n, ∑ a : ZMod n, arrowIntValue (ω.1.arrow (a, b) 1) = 0

/-- The actual balanced six-vertex state space. -/
def BalancedEnvironment (n : ℕ) [NeZero n] :=
  {ω : IceEnvironment n // Balanced ω}

lemma zeroWinding_iff_balanced_and_zeroHorizontalWinding {n : ℕ} [NeZero n]
    (ω : IceEnvironment n) :
    ZeroWinding ω ↔ Balanced ω ∧ ZeroHorizontalWinding ω := Iff.rfl

/-- Preservation of horizontal arrows reduces balancedness to one column. -/
theorem balanced_iff_base {n : ℕ} [NeZero n] (ω : IceEnvironment n) :
    Balanced ω ↔ ∑ b : ZMod n, arrowIntValue (ω.1.arrow (0, b) 0) = 0 := by
  constructor
  · intro h
    exact h 0
  · intro h a
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
    induction k with
    | zero => simpa using h
    | succ k ih =>
        have hs := columnSum_pred ω ((k + 1 : ℕ) : ZMod n)
        have hp : (((k + 1 : ℕ) : ZMod n) - 1) = (k : ZMod n) := by
          push_cast
          ring
        rw [hp, ih] at hs
        exact hs.symm

/-- The second winding condition likewise reduces to its base row. -/
theorem zeroHorizontalWinding_iff_base {n : ℕ} [NeZero n] (ω : IceEnvironment n) :
    ZeroHorizontalWinding ω ↔
      ∑ a : ZMod n, arrowIntValue (ω.1.arrow (a, 0) 1) = 0 := by
  constructor
  · intro h
    exact h 0
  · intro h b
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective b
    induction k with
    | zero => simpa using h
    | succ k ih =>
        have hs := rowSum_pred ω ((k + 1 : ℕ) : ZMod n)
        have hp : (((k + 1 : ℕ) : ZMod n) - 1) = (k : ZMod n) := by
          push_cast
          ring
        rw [hp, ih] at hs
        exact hs.symm

/-- Balancedness is exactly vanishing height gain across the vertical period.
It imposes no condition on the horizontal period. -/
theorem balanced_iff_vertical_period {n : ℕ} [NeZero n] (ω : IceEnvironment n) :
    Balanced ω ↔ normalizedHeight (periodicLift ω) (0, (n : ℤ)) = 0 := by
  rw [periodicLift_vertical_period]
  exact balanced_iff_base ω

/-- Both zero-winding conditions are balancedness together with vanishing
height gain across the horizontal period. -/
theorem zeroWinding_iff_balanced_and_horizontal_period {n : ℕ} [NeZero n]
    (ω : IceEnvironment n) :
    ZeroWinding ω ↔ Balanced ω ∧
      normalizedHeight (periodicLift ω) ((n : ℤ), 0) = 0 := by
  rw [periodicLift_horizontal_period]
  constructor
  · intro h
    exact ⟨h.1, by rw [h.2 0, neg_zero]⟩
  · rintro ⟨hb, hh⟩
    rw [zeroWinding_iff_balanced_and_zeroHorizontalWinding]
    refine ⟨hb, (zeroHorizontalWinding_iff_base ω).2 ?_⟩
    exact neg_eq_zero.mp hh

noncomputable instance balancedFintype (n : ℕ) [NeZero n] :
    Fintype (BalancedEnvironment n) := by
  classical
  exact Subtype.fintype _

instance balancedMeasurableSpace (n : ℕ) [NeZero n] :
    MeasurableSpace (BalancedEnvironment n) := ⊤

instance balancedMeasurableSingletonClass (n : ℕ) [NeZero n] :
    MeasurableSingletonClass (BalancedEnvironment n) := ⟨fun _ => trivial⟩

/-- The normalized uniform law on the balanced sector. -/
noncomputable def balancedMeasure (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] : Measure (BalancedEnvironment n) :=
  (PMF.uniformOfFintype _).toMeasure

instance balancedMeasure_isProbability (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] :
    IsProbabilityMeasure (balancedMeasure n) := by
  unfold balancedMeasure
  infer_instance

/-- The balanced torus law pushed forward to full-plane cylinder space. -/
noncomputable def balancedFiniteVolumeMeasure (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] : Measure Environment :=
  Measure.map (fun ω : BalancedEnvironment n => periodicLift ω.1)
    (balancedMeasure n)

instance balancedFiniteVolumeMeasure_isProbability (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] :
    IsProbabilityMeasure (balancedFiniteVolumeMeasure n) := by
  unfold balancedFiniteVolumeMeasure
  exact Measure.isProbabilityMeasure_map
    ((measurable_periodicLift n).comp Measurable.of_discrete).aemeasurable

/-- The positive even checkerboard witnesses nonemptiness of the balanced
sector, just as it does for the smaller both-zero-winding sector. -/
noncomputable instance balancedPositiveEvenNonempty (k : ℕ) :
    Nonempty (BalancedEnvironment (2 * (k + 1))) :=
  ⟨⟨checkerEnvironment (2 * (k + 1)), (checker_zeroWinding (k + 1)).1⟩⟩

/-- A uniform law on a nonempty subtype is the conditioning of the uniform law
on the ambient finite type. This is a finite cardinality identity, including
the exact ENNReal normalizations. -/
lemma uniformPmfMeasure_map_subtype
    {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : α → Prop) [Fintype (Subtype p)] [Nonempty (Subtype p)]
    [MeasurableSpace (Subtype p)] [MeasurableSingletonClass (Subtype p)]
    (hval : Measurable (Subtype.val : Subtype p → α))
    (hp : MeasurableSet {x | p x}) :
    Measure.map Subtype.val (PMF.uniformOfFintype (Subtype p)).toMeasure =
      (PMF.uniformOfFintype α).toMeasure[|{x | p x}] := by
  classical
  ext s hs
  letI := Fintype.ofFinite (Subtype.val ⁻¹' s : Set (Subtype p))
  letI := Fintype.ofFinite (({x | p x} ∩ s : Set α))
  rw [Measure.map_apply hval hs]
  rw [PMF.toMeasure_uniformOfFintype_apply _ (hs.preimage hval)]
  rw [ProbabilityTheory.cond_apply hp]
  rw [PMF.toMeasure_uniformOfFintype_apply _ hp]
  rw [PMF.toMeasure_uniformOfFintype_apply _ (hp.inter hs)]
  have he : (Subtype.val ⁻¹' s : Set (Subtype p)) ≃
      ({x | p x} ∩ s : Set α) :=
    Equiv.subtypeSubtypeEquivSubtypeInter p (fun x => x ∈ s)
  rw [Fintype.card_congr he]
  have hApos : 0 < Fintype.card α := Fintype.card_pos
  have hA : (Fintype.card α : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hApos)
  have hA' : (Fintype.card α : ℝ≥0∞) ≠ ∞ := by simp
  rw [ENNReal.inv_div (Or.inl hA') (Or.inl hA)]
  have hcard : Fintype.card ({x | p x} : Set α) = Fintype.card (Subtype p) :=
    Fintype.card_congr (Equiv.refl _)
  simp only [div_eq_mul_inv, hcard]
  calc
    (Fintype.card ({x | p x} ∩ s : Set α) : ℝ≥0∞) *
          (Fintype.card (Subtype p) : ℝ≥0∞)⁻¹ =
        1 * ((Fintype.card ({x | p x} ∩ s : Set α) : ℝ≥0∞) *
          (Fintype.card (Subtype p) : ℝ≥0∞)⁻¹) := (one_mul _).symm
    _ = ((Fintype.card α : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) *
          ((Fintype.card ({x | p x} ∩ s : Set α) : ℝ≥0∞) *
            (Fintype.card (Subtype p) : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hA hA']
    _ = ((Fintype.card α : ℝ≥0∞) * (Fintype.card (Subtype p) : ℝ≥0∞)⁻¹) *
          ((Fintype.card ({x | p x} ∩ s : Set α) : ℝ≥0∞) *
            (Fintype.card α : ℝ≥0∞)⁻¹) := by ac_rfl

/-- Inclusion of the zero-winding subtype pushes its uniform law to the actual
uniform torus law conditioned on both zero-winding constraints. -/
theorem zeroWindingMeasure_map_val (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    Measure.map (fun ω : ZeroWindingEnvironment n => ω.1) (zeroWindingMeasure n) =
      (uniformMeasure n)[|{ω | ZeroWinding ω}] := by
  letI : Fintype {ω : IceEnvironment n // ZeroWinding ω} := zeroWindingFintype n
  letI : Nonempty {ω : IceEnvironment n // ZeroWinding ω} :=
    ‹Nonempty (ZeroWindingEnvironment n)›
  letI : MeasurableSpace {ω : IceEnvironment n // ZeroWinding ω} :=
    zeroWindingMeasurableSpace n
  letI : MeasurableSingletonClass {ω : IceEnvironment n // ZeroWinding ω} :=
    zeroWindingMeasurableSingletonClass n
  simpa only [zeroWindingMeasure, uniformMeasure, uniformPMF,
    ZeroWindingEnvironment] using
    (uniformPmfMeasure_map_subtype (α := IceEnvironment n) (ZeroWinding (n := n))
      Measurable.of_discrete
      (show MeasurableSet {ω : IceEnvironment n | ZeroWinding ω} from trivial))

/-- Inclusion of the balanced subtype pushes its uniform law to DKKLM's
balanced-conditioned uniform torus law. -/
theorem balancedMeasure_map_val (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] :
    Measure.map (fun ω : BalancedEnvironment n => ω.1) (balancedMeasure n) =
      (uniformMeasure n)[|{ω | Balanced ω}] := by
  letI : Fintype {ω : IceEnvironment n // Balanced ω} := balancedFintype n
  letI : Nonempty {ω : IceEnvironment n // Balanced ω} :=
    ‹Nonempty (BalancedEnvironment n)›
  letI : MeasurableSpace {ω : IceEnvironment n // Balanced ω} :=
    balancedMeasurableSpace n
  letI : MeasurableSingletonClass {ω : IceEnvironment n // Balanced ω} :=
    balancedMeasurableSingletonClass n
  simpa only [balancedMeasure, uniformMeasure, uniformPMF,
    BalancedEnvironment] using
    (uniformPmfMeasure_map_subtype (α := IceEnvironment n) (Balanced (n := n))
      Measurable.of_discrete
      (show MeasurableSet {ω : IceEnvironment n | Balanced ω} from trivial))

/-- The actual zero-winding cylinder law is the periodic pushforward of the
unconditioned torus law conditioned on both zero-winding constraints. -/
theorem zeroWindingFiniteVolumeMeasure_eq_cond (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    zeroWindingFiniteVolumeMeasure n =
      Measure.map (periodicLift : IceEnvironment n → Environment)
        ((uniformMeasure n)[|{ω | ZeroWinding ω}]) := by
  unfold zeroWindingFiniteVolumeMeasure
  change Measure.map ((periodicLift : IceEnvironment n → Environment) ∘
    (fun ω : ZeroWindingEnvironment n => ω.1)) (zeroWindingMeasure n) = _
  rw [← Measure.map_map (measurable_periodicLift n) Measurable.of_discrete]
  rw [zeroWindingMeasure_map_val]

/-- The balanced cylinder law used as DKKLM's finite-volume input is exactly
the balanced-conditioned unconditioned torus law after periodic lifting. -/
theorem balancedFiniteVolumeMeasure_eq_cond (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] :
    balancedFiniteVolumeMeasure n =
      Measure.map (periodicLift : IceEnvironment n → Environment)
        ((uniformMeasure n)[|{ω | Balanced ω}]) := by
  unfold balancedFiniteVolumeMeasure
  change Measure.map ((periodicLift : IceEnvironment n → Environment) ∘
    (fun ω : BalancedEnvironment n => ω.1)) (balancedMeasure n) = _
  rw [← Measure.map_map (measurable_periodicLift n) Measurable.of_discrete]
  rw [balancedMeasure_map_val]

/-- Conditioning first on DKKLM balancedness and then on the other winding
constraint is exactly conditioning on `ZeroWinding`. -/
theorem uniformMeasure_cond_balanced_cond_zeroHorizontalWinding
    (n : ℕ) [NeZero n] :
    (uniformMeasure n)[|{ω | Balanced ω}][|{ω | ZeroHorizontalWinding ω}] =
      (uniformMeasure n)[|{ω | ZeroWinding ω}] := by
  have hB : MeasurableSet {ω : IceEnvironment n | Balanced ω} := trivial
  have hH : MeasurableSet {ω : IceEnvironment n | ZeroHorizontalWinding ω} := trivial
  rw [ProbabilityTheory.cond_cond_eq_cond_inter hB hH]
  congr 1

/-- The exact finite conditional tower, after lifting to cylinder space. -/
theorem zeroWindingFiniteVolumeMeasure_eq_balanced_then_horizontal_cond
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)] :
    zeroWindingFiniteVolumeMeasure n =
      Measure.map (periodicLift : IceEnvironment n → Environment)
        ((uniformMeasure n)[|{ω | Balanced ω}][|{ω | ZeroHorizontalWinding ω}]) := by
  rw [uniformMeasure_cond_balanced_cond_zeroHorizontalWinding]
  exact zeroWindingFiniteVolumeMeasure_eq_cond n

end
end SquareIce.TorusLimit
