import SquareIce.TorusLimit.FiberRadius
import SquareIce.TorusLimit.BoundarySignProbability

/-!
# Signed absolute-profile consistency on positively wired tori

Actual positively wired zero-winding configurations are packaged as an
absolute profile together with its free component signs. The uniform wired
law is the `2^k`-weighted mixture of uniform sign laws. We insert an arbitrary
absolute-profile event into this fiber-tower formula. Disjoint free-sign bands
then factor conditionally and have zero cross covariance; a band second
moment is its frozen-geometry energy. No independence between profiles,
full-plane Gibbs uniqueness, or polynomial radius tail is assumed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

set_option linter.constructorNameAsVariable false

noncomputable section

local instance wiredRadiusSignPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- An actual compatible absolute profile and its free component signs. -/
abbrev WiredSignedProfile (n : ℕ) [NeZero n] (B : Set (Vertex n)) :=
  Σ ξ : PositiveBoundaryProfile n B, (FreeComponent ξ.1 B → Bool)

/-- Height reconstruction followed by the exact boundary sign-fiber
 equivalence, starting from the actual zero-winding square-ice sector. -/
noncomputable def wiredSignedProfileEquiv (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) :
    PositiveBoundaryZeroWindingEnvironment n B ≃ WiredSignedProfile n B :=
  (zeroWindingPositiveBoundaryEquiv n B).trans <|
    (positiveBoundaryHeightEquiv n B).trans <|
      Equiv.sigmaCongrRight (fun ξ : PositiveBoundaryProfile n B =>
        boundaryHeightFiberEquiv ξ.1 B ξ.2)

@[simp] lemma wiredSignedProfileEquiv_abs {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ω : PositiveBoundaryZeroWindingEnvironment n B) :
    (wiredSignedProfileEquiv n B ω).1.1 = positiveBoundaryAbsoluteHeight ω :=
  rfl

/-- A choice of finitely many free signs at every compatible profile. -/
abbrev WiredSignSelection (n : ℕ) [NeZero n] (B : Set (Vertex n)) :=
  ∀ ξ : PositiveBoundaryProfile n B, Finset (FreeComponent ξ.1 B)

/-- Profile-dependent real coefficients for a finite free-sign band. -/
abbrev WiredSignCoefficients (n : ℕ) [NeZero n] (B : Set (Vertex n)) :=
  ∀ ξ : PositiveBoundaryProfile n B, FreeComponent ξ.1 B → ℝ

/-- The signed band evaluated on an actual packaged configuration. -/
noncomputable def wiredSignBand {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    (s : WiredSignSelection n B) (a : WiredSignCoefficients n B)
    (q : WiredSignedProfile n B) : ℝ :=
  ComponentSigns.band (s q.1) (a q.1) q.2

/-- **Exact inserted-event fiber-tower law.** Conditioning on an arbitrary
absolute-profile event preserves the uniform free-sign law on each fiber. -/
theorem integral_positiveBoundaryZeroWinding_event_signAverage
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : NonnegativeTorusHeight n → Prop) [DecidablePred A]
    (H : ∀ ξ : PositiveBoundaryProfile n B,
      (FreeComponent ξ.1 B → Bool) → ℝ) :
    (∫ ω, (if A (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        H (wiredSignedProfileEquiv n B ω).1 (wiredSignedProfileEquiv n B ω).2
      ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B,
        if A ξ.1 then positiveBoundaryWeight ξ * (𝔼 τ, H ξ τ) else 0) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  classical
  let e := wiredSignedProfileEquiv n B
  have hsum :
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        (if A (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
          H (e ω).1 (e ω).2) =
        ∑ q : WiredSignedProfile n B,
          (if A q.1.1 then (1 : ℝ) else 0) * H q.1 q.2 := by
    apply Fintype.sum_equiv e
    intro ω
    rfl
  unfold positiveBoundaryZeroWindingMeasure
  rw [integral_uniformPmfMeasure, hsum, Fintype.sum_sigma]
  rw [Fintype.card_congr (zeroWindingPositiveBoundaryEquiv n B),
    card_positiveBoundaryHeight_cast]
  apply congrArg (fun z : ℝ => z /
    ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ)
  apply Finset.sum_congr rfl
  intro ξ _hξ
  by_cases hA : A ξ.1
  · simp only [hA, if_true, one_mul]
    calc
      (∑ τ : FreeComponent ξ.1 B → Bool, H ξ τ) =
          (Fintype.card (FreeComponent ξ.1 B → Bool) : ℝ) * (𝔼 τ, H ξ τ) :=
        (Fintype.card_mul_expect _).symm
      _ = positiveBoundaryWeight ξ * (𝔼 τ, H ξ τ) := by
        simp [positiveBoundaryWeight, Fintype.card_bool, Nat.cast_pow]
  · simp [hA]

/-- Conditional on each absolute profile, arbitrary observables of disjoint
free-sign bands factor exactly. This is not independence of profile geometries. -/
theorem integral_positiveBoundaryZeroWinding_event_disjoint_band_factor
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : NonnegativeTorusHeight n → Prop) [DecidablePred A]
    (s t : WiredSignSelection n B)
    (hst : ∀ ξ, Disjoint (s ξ) (t ξ))
    (a b : WiredSignCoefficients n B) (F G : ℝ → ℝ) :
    (∫ ω, (if A (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        F (wiredSignBand s a (wiredSignedProfileEquiv n B ω)) *
        G (wiredSignBand t b (wiredSignedProfileEquiv n B ω))
      ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B,
        if A ξ.1 then positiveBoundaryWeight ξ *
          ((𝔼 τ : FreeComponent ξ.1 B → Bool,
              F (ComponentSigns.band (s ξ) (a ξ) τ)) *
            (𝔼 τ : FreeComponent ξ.1 B → Bool,
              G (ComponentSigns.band (t ξ) (b ξ) τ))) else 0) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  classical
  let H : ∀ ξ : PositiveBoundaryProfile n B,
      (FreeComponent ξ.1 B → Bool) → ℝ := fun ξ τ =>
    F (ComponentSigns.band (s ξ) (a ξ) τ) *
      G (ComponentSigns.band (t ξ) (b ξ) τ)
  have htower := integral_positiveBoundaryZeroWinding_event_signAverage n B A H
  dsimp only [H] at htower
  simp only [wiredSignBand, mul_assoc]
  rw [htower]
  apply congrArg (fun z : ℝ => z /
    ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ)
  apply Finset.sum_congr rfl
  intro ξ _hξ
  by_cases hA : A ξ.1
  · simp only [hA, if_true]
    rw [ComponentSigns.expect_disjoint_band_observable_mul (hst ξ)]
  · simp [hA]

/-- Disjoint linear free-sign bands remain orthogonal after restriction to
any absolute-profile event. -/
theorem integral_positiveBoundaryZeroWinding_event_disjoint_bands
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : NonnegativeTorusHeight n → Prop) [DecidablePred A]
    (s t : WiredSignSelection n B)
    (hst : ∀ ξ, Disjoint (s ξ) (t ξ))
    (a b : WiredSignCoefficients n B) :
    (∫ ω, (if A (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        wiredSignBand s a (wiredSignedProfileEquiv n B ω) *
        wiredSignBand t b (wiredSignedProfileEquiv n B ω)
      ∂positiveBoundaryZeroWindingMeasure n B) = 0 := by
  classical
  have hfactor := integral_positiveBoundaryZeroWinding_event_disjoint_band_factor
    n B A s t hst a b id id
  simp only [id_eq, wiredSignBand, mul_assoc] at hfactor ⊢
  rw [hfactor]
  simp only [div_eq_zero_iff]
  left
  apply Finset.sum_eq_zero
  intro ξ _hξ
  by_cases hA : A ξ.1
  · simp [hA, ComponentSigns.expect_band_zero]
  · simp [hA]

/-- The second moment restricted to an absolute-profile event is the weighted
sum of exact frozen-profile energies. -/
theorem integral_positiveBoundaryZeroWinding_event_band_sq
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : NonnegativeTorusHeight n → Prop) [DecidablePred A]
    (s : WiredSignSelection n B) (a : WiredSignCoefficients n B) :
    (∫ ω, (if A (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        (wiredSignBand s a (wiredSignedProfileEquiv n B ω)) ^ 2
      ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B,
        if A ξ.1 then positiveBoundaryWeight ξ *
          ComponentSigns.energy (s ξ) (a ξ) else 0) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  classical
  let H : ∀ ξ : PositiveBoundaryProfile n B,
      (FreeComponent ξ.1 B → Bool) → ℝ := fun ξ τ =>
    (ComponentSigns.band (s ξ) (a ξ) τ) ^ 2
  have htower := integral_positiveBoundaryZeroWinding_event_signAverage n B A H
  dsimp only [H] at htower
  simp only [wiredSignBand]
  rw [htower]
  apply congrArg (fun z : ℝ => z /
    ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ)
  apply Finset.sum_congr rfl
  intro ξ _hξ
  by_cases hA : A ξ.1
  · simp [hA, ComponentSigns.expect_band_sq]
  · simp [hA]

/-- The literal finite-component radius band of the actual full-plane
component construction, evaluated on an absolute profile. -/
def AbsoluteFiniteRadiusBand {n : ℕ} (seed : Lattice) (R L : ℝ) :
    NonnegativeTorusHeight n → Prop := fun ξ =>
  ∃ hC : (complementComponent ξ.1.1.1 seed).Finite,
    R < dualRadius ξ.1.1.1 seed hC ∧ dualRadius ξ.1.1.1 seed hC ≤ L

lemma absoluteFiniteRadiusBand_iff {n : ℕ} (seed : Lattice) (R L : ℝ)
    (ξ : NonnegativeTorusHeight n) :
    AbsoluteFiniteRadiusBand seed R L ξ ↔
      AbsoluteFiniteRadiusGt seed R ξ ∧ ¬ AbsoluteFiniteRadiusGt seed L ξ := by
  classical
  constructor
  · rintro ⟨hC, hR, hL⟩
    refine ⟨⟨hC, hR⟩, ?_⟩
    rintro ⟨hD, hLd⟩
    exact (not_lt_of_ge hL) hLd
  · rintro ⟨⟨hC, hR⟩, hL⟩
    refine ⟨hC, hR, le_of_not_gt ?_⟩
    intro hRL
    exact hL ⟨hC, hRL⟩

/-- The corresponding strict-lower/closed-upper band in an actual full-plane
environment. -/
def FiniteRadiusBandAt (seed : Lattice) (R L : ℝ) (ω : Environment) : Prop :=
  FiniteRadiusGtAt seed R ω ∧ ¬ FiniteRadiusGtAt seed L ω

lemma measurableSet_finiteRadiusBandAt (seed : Lattice) (R L : ℝ) :
    MeasurableSet {ω | FiniteRadiusBandAt seed R L ω} := by
  exact (measurableSet_finiteRadiusGtAt seed R).inter
    (measurableSet_finiteRadiusGtAt seed L).compl

lemma finiteRadiusBand_periodicLift_iff_absolute {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ω : PositiveBoundaryZeroWindingEnvironment n B)
    (seed : Lattice) (R L : ℝ) :
    FiniteRadiusBandAt seed R L (periodicLift ω.1.1) ↔
      AbsoluteFiniteRadiusBand seed R L (positiveBoundaryAbsoluteHeight ω) := by
  rw [absoluteFiniteRadiusBand_iff, FiniteRadiusBandAt,
    finiteRadiusGt_periodicLift_iff_absolute,
    finiteRadiusGt_periodicLift_iff_absolute]

/-- Exact actual wired-measure law of the `(R,L]` finite-component band. -/
theorem positiveBoundaryFiniteVolumeMeasure_real_finiteRadiusBand
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R L : ℝ) :
    (positiveBoundaryFiniteVolumeMeasure n B).real
        {ω | FiniteRadiusBandAt seed R L ω} =
      (∑ ξ : PositiveBoundaryProfile n B,
          positiveBoundaryEventWeight (AbsoluteFiniteRadiusBand seed R L) ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  classical
  rw [Measure.real_def, positiveBoundaryFiniteVolumeMeasure,
    Measure.map_apply (measurable_positiveBoundaryLift n B)
      (measurableSet_finiteRadiusBandAt seed R L)]
  have hset :
      (fun ω : PositiveBoundaryZeroWindingEnvironment n B => periodicLift ω.1.1) ⁻¹'
          {ω | FiniteRadiusBandAt seed R L ω} =
        {ω | AbsoluteFiniteRadiusBand seed R L (positiveBoundaryAbsoluteHeight ω)} := by
    ext ω
    exact finiteRadiusBand_periodicLift_iff_absolute ω seed R L
  rw [hset, ← Measure.real_def,
    ← integral_indicator_one (MeasurableSet.of_discrete),
    ← integral_positiveBoundaryZeroWinding_event n B
      (AbsoluteFiniteRadiusBand seed R L)]
  apply integral_congr_ae
  filter_upwards [] with ω
  by_cases hω : AbsoluteFiniteRadiusBand seed R L (positiveBoundaryAbsoluteHeight ω) <;>
    simp [Set.indicator, hω]

/-- Exact second-moment identity on the literal `(R,L]` radius stratum. -/
theorem integral_positiveBoundaryZeroWinding_radiusBand_band_sq
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R L : ℝ)
    (s : WiredSignSelection n B) (a : WiredSignCoefficients n B) :
    (∫ ω, (if AbsoluteFiniteRadiusBand seed R L
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        (wiredSignBand s a (wiredSignedProfileEquiv n B ω)) ^ 2
      ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B,
        if AbsoluteFiniteRadiusBand seed R L ξ.1 then positiveBoundaryWeight ξ *
          ComponentSigns.energy (s ξ) (a ξ) else 0) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  exact integral_positiveBoundaryZeroWinding_event_band_sq
    n B (AbsoluteFiniteRadiusBand seed R L) s a

/-- Exact cancellation on the literal top-valued actual radius-tail stratum. -/
theorem integral_positiveBoundaryZeroWinding_radiusTail_disjoint_bands
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (L : ℝ)
    (s t : WiredSignSelection n B)
    (hst : ∀ ξ, Disjoint (s ξ) (t ξ))
    (a b : WiredSignCoefficients n B) :
    (∫ ω, (if AbsoluteComponentRadiusGt seed L
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        wiredSignBand s a (wiredSignedProfileEquiv n B ω) *
        wiredSignBand t b (wiredSignedProfileEquiv n B ω)
      ∂positiveBoundaryZeroWindingMeasure n B) = 0 := by
  exact integral_positiveBoundaryZeroWinding_event_disjoint_bands
    n B (AbsoluteComponentRadiusGt seed L) s t hst a b

end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.wiredSignedProfileEquiv
#print axioms SquareIce.TorusLimit.integral_positiveBoundaryZeroWinding_event_signAverage
#print axioms SquareIce.TorusLimit.integral_positiveBoundaryZeroWinding_event_disjoint_band_factor
#print axioms SquareIce.TorusLimit.integral_positiveBoundaryZeroWinding_event_disjoint_bands
#print axioms SquareIce.TorusLimit.integral_positiveBoundaryZeroWinding_event_band_sq
#print axioms SquareIce.TorusLimit.absoluteFiniteRadiusBand_iff
#print axioms SquareIce.TorusLimit.measurableSet_finiteRadiusBandAt
#print axioms SquareIce.TorusLimit.finiteRadiusBand_periodicLift_iff_absolute
#print axioms SquareIce.TorusLimit.positiveBoundaryFiniteVolumeMeasure_real_finiteRadiusBand
#print axioms SquareIce.TorusLimit.integral_positiveBoundaryZeroWinding_radiusBand_band_sq
#print axioms SquareIce.TorusLimit.integral_positiveBoundaryZeroWinding_radiusTail_disjoint_bands
