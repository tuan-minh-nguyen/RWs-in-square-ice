import Mathlib.Order.WithBotTop
import SquareIce.TorusLimit.TorusPositiveBoundaryLaw

/-!
# Finite torus heights with `B_pos ⊔ B_sym` interval boundary data

This is the finite-torus `|h|`-adapted model of Duminil-Copin--Harel--
Laslier--Raoufi--Ray, arXiv:1911.00092v2, Proposition 2.2 and Remark 2.3.
The constrained set need not lie on a geometric exterior boundary.  Every
`kappa_v` is a closed interval in `EInt = ℤ ∪ {-∞,+∞}`, intersected with `ℤ`.
The two pieces are disjoint by construction.  On `Bpos` the interval is
contained in `{1,2,...}`; on `Bsym` it is invariant under negation.

The main counting statement is not an independent-sign assumption.  For each
compatible *absolute profile*, the signed fiber is the already verified fiber
with positive wiring on `Bpos`; hence its cardinality is literally `2^k`,
where `k` counts positive-support components avoiding `Bpos`.  The `Bsym`
conditions only select the compatible exterior profiles.  No CBC, FKG, outer
law, or `thm:main` statement is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance adaptedBoundaryPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false

/-- An interval with ordered extended-integer endpoints, intersected with `ℤ`.
Using `EInt` keeps unbounded intervals literal instead of truncating them. -/
def boundaryInterval (a b : EInt) : Set ℤ :=
  {z | a ≤ (z : EInt) ∧ (z : EInt) ≤ b}

@[simp] lemma mem_boundaryInterval {a b : EInt} {z : ℤ} :
    z ∈ boundaryInterval a b ↔ a ≤ (z : EInt) ∧ (z : EInt) ≤ b := Iff.rfl

lemma boundaryInterval_finite (a b : ℤ) :
    boundaryInterval (a : EInt) (b : EInt) = Set.Icc a b := by
  ext z
  simp [boundaryInterval]

@[simp] lemma boundaryInterval_univ :
    boundaryInterval (⊥ : EInt) (⊤ : EInt) = Set.univ := by
  ext z
  simp [boundaryInterval]

@[simp] lemma boundaryInterval_Ici (a : ℤ) :
    boundaryInterval (a : EInt) (⊤ : EInt) = Set.Ici a := by
  ext z
  simp [boundaryInterval]

/-- Ordered, symmetric finite intervals are symmetric as subsets of `ℤ`. -/
lemma boundaryInterval_neg_finite (a : ℤ) :
    boundaryInterval ((-a : ℤ) : EInt) (a : EInt) =
      -boundaryInterval ((-a : ℤ) : EInt) (a : EInt) := by
  ext z
  simp only [Set.mem_neg, mem_boundaryInterval, WithBotTop.coe_le_coe]
  omega

/-- `|h|`-adapted interval data on the finite torus.  `boundary` is
definitionally the disjoint union `Bpos ∪ Bsym`. -/
structure AdaptedBoundaryData (n : ℕ) where
  Bpos : Set (Vertex n)
  Bsym : Set (Vertex n)
  lower : Vertex n → EInt
  upper : Vertex n → EInt
  ordered : ∀ v, lower v ≤ upper v
  disjoint : Disjoint Bpos Bsym
  positive : ∀ v ∈ Bpos, boundaryInterval (lower v) (upper v) ⊆ Set.Ici 1
  symmetric : ∀ v ∈ Bsym,
    boundaryInterval (lower v) (upper v) = -boundaryInterval (lower v) (upper v)

namespace AdaptedBoundaryData

variable {n : ℕ} (D : AdaptedBoundaryData n)

/-- The full set on which heights are constrained. -/
def boundary : Set (Vertex n) := D.Bpos ∪ D.Bsym

/-- The literal interval `kappa_v`. -/
def κ (v : Vertex n) : Set ℤ := boundaryInterval (D.lower v) (D.upper v)

@[simp] lemma boundary_eq : D.boundary = D.Bpos ∪ D.Bsym := rfl

lemma κ_eq (v : Vertex n) : D.κ v = boundaryInterval (D.lower v) (D.upper v) := rfl

lemma pos_subset {v : Vertex n} (hv : v ∈ D.Bpos) : D.κ v ⊆ Set.Ici 1 :=
  D.positive v hv

lemma value_pos {v : Vertex n} (hv : v ∈ D.Bpos) {z : ℤ} (hz : z ∈ D.κ v) :
    0 < z := by
  have h := D.pos_subset hv hz
  exact lt_of_lt_of_le (by omega : (0 : ℤ) < 1) h

lemma neg_mem_κ {v : Vertex n} (hv : v ∈ D.Bsym) {z : ℤ}
    (hz : z ∈ D.κ v) : -z ∈ D.κ v := by
  rw [D.κ_eq, D.symmetric v hv]
  exact Set.neg_mem_neg.mpr hz

/-- On the symmetric piece, membership is exactly membership of the absolute
value.  No sign independence is used in this elementary set identity. -/
lemma abs_mem_κ_iff {v : Vertex n} (hv : v ∈ D.Bsym) (z : ℤ) :
    |z| ∈ D.κ v ↔ z ∈ D.κ v := by
  constructor
  · intro hz
    rcases le_total 0 z with hzn | hzn
    · rwa [abs_of_nonneg hzn] at hz
    · rw [abs_of_nonpos hzn] at hz
      have hneg := D.neg_mem_κ hv hz
      simpa using hneg
  · intro hz
    rcases le_total 0 z with hzn | hzn
    · rwa [abs_of_nonneg hzn]
    · rw [abs_of_nonpos hzn]
      exact D.neg_mem_κ hv hz

lemma ordered_endpoints (v : Vertex n) : D.lower v ≤ D.upper v := D.ordered v

end AdaptedBoundaryData

/-- Signed heights obey every interval constraint on `Bpos ∪ Bsym`. -/
def SignedAdaptedCondition {n : ℕ} (D : AdaptedBoundaryData n)
    (h : TorusHeight n) : Prop :=
  ∀ v ∈ D.boundary, torusHeightAt h v ∈ D.κ v

/-- Nonnegative absolute profiles obey the same exterior interval data. -/
def AbsoluteAdaptedCondition {n : ℕ} (D : AdaptedBoundaryData n)
    (ξ : NonnegativeTorusHeight n) : Prop :=
  ∀ v ∈ D.boundary, torusHeightAt ξ.1 v ∈ D.κ v

/-- Exact membership.  Positive signs on `Bpos` and the exterior absolute
profile are separate data; the symmetric intervals impose no extra sign. -/
theorem signedAdaptedCondition_iff {n : ℕ} (D : AdaptedBoundaryData n)
    (h : TorusHeight n) :
    SignedAdaptedCondition D h ↔
      AbsoluteAdaptedCondition D (nonnegativeAbs h) ∧
        PositiveBoundaryCondition D.Bpos h := by
  constructor
  · intro hh
    have hp : PositiveBoundaryCondition D.Bpos h := by
      intro v hv
      exact D.value_pos hv (hh v (Or.inl hv))
    refine ⟨?_, hp⟩
    intro v hv
    rcases hv with hvpos | hvsym
    · have hpv := hp v hvpos
      change |torusHeightAt h v| ∈ D.κ v
      rw [abs_of_pos hpv]
      exact hh v (Or.inl hvpos)
    · change |torusHeightAt h v| ∈ D.κ v
      exact (D.abs_mem_κ_iff hvsym _).mpr (hh v (Or.inr hvsym))
  · rintro ⟨habs, hp⟩ v hv
    rcases hv with hvpos | hvsym
    · have ha := habs v (Or.inl hvpos)
      change |torusHeightAt h v| ∈ D.κ v at ha
      rwa [abs_of_pos (hp v hvpos)] at ha
    · have ha := habs v (Or.inr hvsym)
      change |torusHeightAt h v| ∈ D.κ v at ha
      exact (D.abs_mem_κ_iff hvsym _).mp ha

/-- Compatible signed heights, DCHLRR's finite `Hom(D,B,kappa)` sector in the
normalized zero-winding torus model. -/
abbrev AdaptedHeight (n : ℕ) [NeZero n] (D : AdaptedBoundaryData n) :=
  {h : TorusHeight n // SignedAdaptedCondition D h}

/-- Compatible nonnegative exterior absolute profiles. -/
abbrev AdaptedProfile (n : ℕ) [NeZero n] (D : AdaptedBoundaryData n) :=
  {ξ : NonnegativeTorusHeight n // AbsoluteAdaptedCondition D ξ}

noncomputable instance adaptedHeightFintype (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n) : Fintype (AdaptedHeight n D) :=
  Subtype.fintype _

noncomputable instance adaptedProfileFintype (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n) : Fintype (AdaptedProfile n D) :=
  Subtype.fintype _

/-- DCHLRR admissibility in this finite model is precisely nonemptiness;
finiteness is the instance immediately above. -/
def AdaptedAdmissible {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n) : Prop :=
  Nonempty (AdaptedHeight n D)

/-- The absolute profile of a compatible signed height. -/
def adaptedProfileOfHeight {n : ℕ} [NeZero n] {D : AdaptedBoundaryData n}
    (h : AdaptedHeight n D) : AdaptedProfile n D :=
  ⟨nonnegativeAbs h.1, ((signedAdaptedCondition_iff D h.1).mp h.2).1⟩

lemma adaptedHeight_positive {n : ℕ} [NeZero n] {D : AdaptedBoundaryData n}
    (h : AdaptedHeight n D) : PositiveBoundaryCondition D.Bpos h.1 :=
  ((signedAdaptedCondition_iff D h.1).mp h.2).2

lemma adaptedProfile_positive {n : ℕ} [NeZero n] {D : AdaptedBoundaryData n}
    (ξ : AdaptedProfile n D) : PositiveBoundaryCondition D.Bpos ξ.1.1 := by
  intro v hv
  exact D.value_pos hv (ξ.2 v (Or.inl hv))

/-- A signed height viewed in the positively wired fiber of its own absolute
profile. -/
def adaptedFiberOfHeight {n : ℕ} [NeZero n] {D : AdaptedBoundaryData n}
    (h : AdaptedHeight n D) :
    BoundaryHeightFiber (adaptedProfileOfHeight h).1 D.Bpos :=
  ⟨⟨h.1, rfl⟩, adaptedHeight_positive h⟩

/-- Exact fiber over a prescribed compatible absolute profile. -/
def adaptedFiberEquiv (n : ℕ) [NeZero n] (D : AdaptedBoundaryData n)
    (ξ : AdaptedProfile n D) :
    {h : AdaptedHeight n D // adaptedProfileOfHeight h = ξ} ≃
      BoundaryHeightFiber ξ.1 D.Bpos where
  toFun q :=
    ⟨⟨q.1.1, congrArg (fun z : AdaptedProfile n D => z.1.1) q.2⟩,
      adaptedHeight_positive q.1⟩
  invFun h := by
    have habs : AbsoluteAdaptedCondition D (nonnegativeAbs h.1.1) := by
      intro v hv
      change |torusHeightAt h.1.1 v| ∈ D.κ v
      rw [fiber_abs_at h.1 v]
      exact ξ.2 v hv
    have hsigned : SignedAdaptedCondition D h.1.1 :=
      (signedAdaptedCondition_iff D h.1.1).mpr ⟨habs, h.2⟩
    have hp : adaptedProfileOfHeight
        (⟨h.1.1, hsigned⟩ : AdaptedHeight n D) = ξ := by
      apply Subtype.ext
      apply Subtype.ext
      exact h.1.2
    exact ⟨(⟨h.1.1, hsigned⟩ : AdaptedHeight n D), hp⟩
  left_inv q := Subtype.ext (Subtype.ext rfl)
  right_inv h := Subtype.ext (Subtype.ext rfl)

/-- Compatible signed heights are the disjoint union of their literal
absolute-profile fibers. -/
def adaptedHeightEquiv (n : ℕ) [NeZero n] (D : AdaptedBoundaryData n) :
    AdaptedHeight n D ≃
      (Σ ξ : AdaptedProfile n D, BoundaryHeightFiber ξ.1 D.Bpos) :=
  (Equiv.sigmaFiberEquiv (@adaptedProfileOfHeight n _ D)).symm.trans
    (Equiv.sigmaCongrRight (adaptedFiberEquiv n D))

/-- The exact real `2^k` multiplicity of a compatible exterior profile. -/
def adaptedProfileWeight {n : ℕ} [NeZero n] {D : AdaptedBoundaryData n}
    (ξ : AdaptedProfile n D) : ℝ :=
  2 ^ Fintype.card (FreeComponent ξ.1 D.Bpos)

lemma adaptedProfileWeight_pos {n : ℕ} [NeZero n] {D : AdaptedBoundaryData n}
    (ξ : AdaptedProfile n D) : 0 < adaptedProfileWeight ξ := by
  exact pow_pos (by norm_num) _

/-- Every compatible profile has exactly `2^k` admissible signed lifts. -/
theorem card_adaptedFiber (n : ℕ) [NeZero n] (D : AdaptedBoundaryData n)
    (ξ : AdaptedProfile n D) :
    Fintype.card {h : AdaptedHeight n D // adaptedProfileOfHeight h = ξ} =
      2 ^ Fintype.card (FreeComponent ξ.1 D.Bpos) := by
  rw [Fintype.card_congr (adaptedFiberEquiv n D ξ)]
  exact card_boundaryHeightFiber ξ.1 D.Bpos (adaptedProfile_positive ξ)

/-- The cardinality of the full compatible signed-height set is the sum of
its literal exterior-component weights. -/
theorem card_adaptedHeight (n : ℕ) [NeZero n] (D : AdaptedBoundaryData n) :
    Fintype.card (AdaptedHeight n D) =
      ∑ ξ : AdaptedProfile n D,
        2 ^ Fintype.card (FreeComponent ξ.1 D.Bpos) := by
  rw [Fintype.card_congr (adaptedHeightEquiv n D), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro ξ hξ
  exact card_boundaryHeightFiber ξ.1 D.Bpos (adaptedProfile_positive ξ)

lemma card_adaptedHeight_cast (n : ℕ) [NeZero n] (D : AdaptedBoundaryData n) :
    (Fintype.card (AdaptedHeight n D) : ℝ) =
      ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ := by
  rw [card_adaptedHeight]
  simp only [adaptedProfileWeight, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]

/-- Conditional on a compatible absolute profile, signs range exactly over
the components avoiding the positive wiring. -/
theorem sum_adaptedHeight (n : ℕ) [NeZero n] (D : AdaptedBoundaryData n)
    (F : TorusHeight n → ℝ) :
    (∑ h : AdaptedHeight n D, F h.1) =
      ∑ ξ : AdaptedProfile n D,
        ∑ τ : FreeComponent ξ.1 D.Bpos → Bool,
          F (signedTorusHeight ξ.1 (extendBoundarySign τ)) := by
  calc
    (∑ h : AdaptedHeight n D, F h.1) =
        ∑ q : (Σ ξ : AdaptedProfile n D, BoundaryHeightFiber ξ.1 D.Bpos),
          F q.2.1.1 := by
      apply Fintype.sum_equiv (adaptedHeightEquiv n D)
      intro h
      change F h.1 = F ((adaptedFiberEquiv n D
        (adaptedProfileOfHeight h))
          (⟨h, rfl⟩ : {k : AdaptedHeight n D //
            adaptedProfileOfHeight k = adaptedProfileOfHeight h})).1.1
      rfl
    _ = ∑ ξ : AdaptedProfile n D,
        ∑ h : BoundaryHeightFiber ξ.1 D.Bpos, F h.1.1 := by
      rw [Fintype.sum_sigma]
    _ = ∑ ξ : AdaptedProfile n D,
        ∑ τ : FreeComponent ξ.1 D.Bpos → Bool,
          F (signedTorusHeight ξ.1 (extendBoundarySign τ)) := by
      apply Finset.sum_congr rfl
      intro ξ hξ
      exact sum_boundaryHeightFiber ξ.1 D.Bpos (adaptedProfile_positive ξ) F

/-- Observable signed signs cancel in the finite sum, leaving exactly the
literal `2^k` weight on each compatible exterior profile. -/
theorem sum_adapted_abs (n : ℕ) [NeZero n] (D : AdaptedBoundaryData n)
    (F : NonnegativeTorusHeight n → ℝ) :
    (∑ h : AdaptedHeight n D, F (nonnegativeAbs h.1)) =
      ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ.1 := by
  calc
    (∑ h : AdaptedHeight n D, F (nonnegativeAbs h.1)) =
        ∑ q : (Σ ξ : AdaptedProfile n D, BoundaryHeightFiber ξ.1 D.Bpos),
          F q.1.1 := by
      apply Fintype.sum_equiv (adaptedHeightEquiv n D)
      intro h
      rfl
    _ = ∑ ξ : AdaptedProfile n D,
        ∑ _h : BoundaryHeightFiber ξ.1 D.Bpos, F ξ.1 := by
      rw [Fintype.sum_sigma]
    _ = ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ.1 := by
      apply Finset.sum_congr rfl
      intro ξ hξ
      simp [adaptedProfileWeight,
        card_boundaryHeightFiber ξ.1 D.Bpos (adaptedProfile_positive ξ),
        nsmul_eq_mul]

/-- Nonempty compatible signed-height and absolute-profile sets are
equivalent; in particular admissibility can be checked on exterior profiles. -/
theorem nonempty_adaptedHeight_iff (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n) :
    Nonempty (AdaptedHeight n D) ↔ Nonempty (AdaptedProfile n D) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨adaptedProfileOfHeight h⟩
  · rintro ⟨ξ⟩
    let τ : FreeComponent ξ.1 D.Bpos → Bool := fun _ => true
    let h := boundaryFiberOfSign ξ.1 D.Bpos (adaptedProfile_positive ξ) τ
    let q := (adaptedFiberEquiv n D ξ).symm h
    exact ⟨q.1⟩

lemma adaptedProfileWeight_sum_pos (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n) [Nonempty (AdaptedProfile n D)] :
    0 < ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ := by
  exact Finset.sum_pos (fun ξ _ => adaptedProfileWeight_pos ξ) Finset.univ_nonempty

/-- Exact normalized law of the absolute height under the uniform measure on
the compatible signed-height set. -/
theorem adapted_abs_average (n : ℕ) [NeZero n] (D : AdaptedBoundaryData n)
    (F : NonnegativeTorusHeight n → ℝ) :
    (∑ h : AdaptedHeight n D, F (nonnegativeAbs h.1)) /
        (Fintype.card (AdaptedHeight n D) : ℝ) =
      (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ.1) /
        ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ := by
  rw [sum_adapted_abs, card_adaptedHeight_cast]

/-- The compatible sector of actual zero-winding square-ice environments. -/
abbrev AdaptedZeroWindingEnvironment (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n) :=
  {ω : ZeroWindingEnvironment n //
    SignedAdaptedCondition D (zeroWindingHeight ω)}

noncomputable instance adaptedZeroWindingFintype (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n) : Fintype (AdaptedZeroWindingEnvironment n D) :=
  Subtype.fintype _

instance adaptedZeroWindingMeasurableSpace (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n) :
    MeasurableSpace (AdaptedZeroWindingEnvironment n D) := ⊤

instance adaptedZeroWindingMeasurableSingletonClass (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n) :
    MeasurableSingletonClass (AdaptedZeroWindingEnvironment n D) :=
  ⟨fun _ => trivial⟩

/-- Height reconstruction identifies actual environments and signed heights
without discarding either part of the adapted boundary condition. -/
def zeroWindingAdaptedEquiv (n : ℕ) [NeZero n] (D : AdaptedBoundaryData n) :
    AdaptedZeroWindingEnvironment n D ≃ AdaptedHeight n D :=
  (zeroWindingHeightEquiv n).subtypeEquiv (fun _ => Iff.rfl)

/-- The absolute-height observable on an actual compatible environment. -/
def adaptedEnvironmentAbsoluteHeight {n : ℕ} [NeZero n]
    {D : AdaptedBoundaryData n} (ω : AdaptedZeroWindingEnvironment n D) :
    NonnegativeTorusHeight n :=
  nonnegativeAbs (zeroWindingHeight ω.1)

lemma sum_adaptedZeroWinding_abs (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n) (F : NonnegativeTorusHeight n → ℝ) :
    (∑ ω : AdaptedZeroWindingEnvironment n D,
        F (adaptedEnvironmentAbsoluteHeight ω)) =
      ∑ h : AdaptedHeight n D, F (nonnegativeAbs h.1) := by
  apply Fintype.sum_equiv (zeroWindingAdaptedEquiv n D)
  intro ω
  rfl

/-- Exact normalized `2^k` law for the absolute height of an actual uniformly
random compatible zero-winding environment. -/
theorem adaptedZeroWinding_abs_average (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n) (F : NonnegativeTorusHeight n → ℝ) :
    (∑ ω : AdaptedZeroWindingEnvironment n D,
        F (adaptedEnvironmentAbsoluteHeight ω)) /
        (Fintype.card (AdaptedZeroWindingEnvironment n D) : ℝ) =
      (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ.1) /
        ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ := by
  rw [sum_adaptedZeroWinding_abs, sum_adapted_abs,
    Fintype.card_congr (zeroWindingAdaptedEquiv n D), card_adaptedHeight_cast]

/-- The uniform probability measure on the admissible actual environment
sector.  Nonemptiness is explicit, just as in DCHLRR admissibility. -/
noncomputable def adaptedZeroWindingMeasure (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedZeroWindingEnvironment n D)] :
    Measure (AdaptedZeroWindingEnvironment n D) :=
  (PMF.uniformOfFintype _).toMeasure

instance adaptedZeroWindingMeasure_isProbability (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedZeroWindingEnvironment n D)] :
    IsProbabilityMeasure (adaptedZeroWindingMeasure n D) := by
  unfold adaptedZeroWindingMeasure
  infer_instance

/-- Integral form of the exact exterior-profile normalization. -/
theorem integral_adaptedZeroWinding_abs (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedZeroWindingEnvironment n D)]
    (F : NonnegativeTorusHeight n → ℝ) :
    (∫ ω, F (adaptedEnvironmentAbsoluteHeight ω)
        ∂adaptedZeroWindingMeasure n D) =
      (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ.1) /
        ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ := by
  unfold adaptedZeroWindingMeasure
  rw [integral_uniformPmfMeasure]
  exact adaptedZeroWinding_abs_average n D F

/-- The weighted numerator for one fixed exterior profile collapses to its
single literal `2^k` term. -/
lemma sum_adaptedWeight_profileIndicator (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n) (ξ₀ : AdaptedProfile n D) :
    (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ *
        (if ξ.1 = ξ₀.1 then (1 : ℝ) else 0)) = adaptedProfileWeight ξ₀ := by
  rw [Finset.sum_eq_single ξ₀]
  · simp
  · intro ξ hξ hne
    have hval : ξ.1 ≠ ξ₀.1 := by
      intro heq
      apply hne
      exact Subtype.ext heq
    simp [hval]
  · simp

lemma adaptedPartition_pos_of_zeroWinding (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedZeroWindingEnvironment n D)] :
    0 < ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ := by
  let _ : Nonempty (AdaptedHeight n D) :=
    (zeroWindingAdaptedEquiv n D).nonempty_congr.mp inferInstance
  let _ : Nonempty (AdaptedProfile n D) :=
    (nonempty_adaptedHeight_iff n D).mp inferInstance
  exact adaptedProfileWeight_sum_pos n D

/-- **DCHLRR equation (2.1), point-profile form.**  The probability assigned
by the compatible signed-environment law to an individual exterior absolute
profile is exactly `2^k/Z`. -/
theorem adaptedZeroWinding_profile_average (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n) (ξ₀ : AdaptedProfile n D) :
    (∑ ω : AdaptedZeroWindingEnvironment n D,
        (if adaptedEnvironmentAbsoluteHeight ω = ξ₀.1 then (1 : ℝ) else 0)) /
        (Fintype.card (AdaptedZeroWindingEnvironment n D) : ℝ) =
      adaptedProfileWeight ξ₀ / ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ := by
  rw [adaptedZeroWinding_abs_average n D
    (fun ξ => if ξ = ξ₀.1 then (1 : ℝ) else 0)]
  rw [sum_adaptedWeight_profileIndicator]

/-- Integral form of the exact point-profile probability mass. -/
theorem integral_adaptedZeroWinding_profile (n : ℕ) [NeZero n]
    (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedZeroWindingEnvironment n D)]
    (ξ₀ : AdaptedProfile n D) :
    (∫ ω, (if adaptedEnvironmentAbsoluteHeight ω = ξ₀.1 then (1 : ℝ) else 0)
        ∂adaptedZeroWindingMeasure n D) =
      adaptedProfileWeight ξ₀ / ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ := by
  rw [integral_adaptedZeroWinding_abs n D
    (fun ξ => if ξ = ξ₀.1 then (1 : ℝ) else 0)]
  rw [sum_adaptedWeight_profileIndicator]

/-! ### The existing strict-positive-wiring law is literally a special case -/

/-- Strict positive wiring `B`, with no symmetric constraints, represented by
`Bpos = B`, `Bsym = ∅`, and `kappa_v = [1,+∞]` on `B`. -/
def positiveWiringData {n : ℕ} (B : Set (Vertex n)) : AdaptedBoundaryData n where
  Bpos := B
  Bsym := ∅
  lower v := if v ∈ B then ((1 : ℤ) : EInt) else ⊥
  upper _ := ⊤
  ordered := by
    intro v
    by_cases hv : v ∈ B <;> simp [hv]
  disjoint := by simp
  positive := by
    intro v hv z hz
    simpa [boundaryInterval, hv] using hz
  symmetric := by
    intro v hv
    simp at hv

@[simp] lemma positiveWiring_boundary {n : ℕ} (B : Set (Vertex n)) :
    (positiveWiringData B).boundary = B := by
  simp [AdaptedBoundaryData.boundary, positiveWiringData]

lemma positiveWiring_mem_κ {n : ℕ} (B : Set (Vertex n))
    (v : Vertex n) (hv : v ∈ B) (z : ℤ) :
    z ∈ (positiveWiringData B).κ v ↔ 0 < z := by
  simp [AdaptedBoundaryData.κ, positiveWiringData, boundaryInterval, hv,
    Int.lt_iff_add_one_le]

lemma signedAdaptedCondition_positiveWiring {n : ℕ} (B : Set (Vertex n))
    (h : TorusHeight n) :
    SignedAdaptedCondition (positiveWiringData B) h ↔
      PositiveBoundaryCondition B h := by
  constructor
  · intro hh v hv
    exact (positiveWiring_mem_κ B v hv _).mp
      (hh v (by rw [positiveWiring_boundary]; exact hv))
  · intro hh v hv
    have hvB : v ∈ B := by rwa [positiveWiring_boundary] at hv
    exact (positiveWiring_mem_κ B v hvB _).mpr (hh v hvB)

lemma absoluteAdaptedCondition_positiveWiring {n : ℕ} (B : Set (Vertex n))
    (ξ : NonnegativeTorusHeight n) :
    AbsoluteAdaptedCondition (positiveWiringData B) ξ ↔
      PositiveBoundaryCondition B ξ.1 := by
  constructor
  · intro hh v hv
    exact (positiveWiring_mem_κ B v hv _).mp
      (hh v (by rw [positiveWiring_boundary]; exact hv))
  · intro hh v hv
    have hvB : v ∈ B := by rwa [positiveWiring_boundary] at hv
    exact (positiveWiring_mem_κ B v hvB _).mpr (hh v hvB)

/-- The new signed-height subtype is equivalent to the already verified
strict-positive-wiring subtype. -/
def positiveWiringHeightEquiv (n : ℕ) [NeZero n] (B : Set (Vertex n)) :
    AdaptedHeight n (positiveWiringData B) ≃ PositiveBoundaryHeight n B :=
  (Equiv.refl (TorusHeight n)).subtypeEquiv
    (signedAdaptedCondition_positiveWiring B)

/-- The new exterior-profile subtype is equivalent to the already verified
strict-positive-wiring profile subtype. -/
def positiveWiringProfileEquiv (n : ℕ) [NeZero n] (B : Set (Vertex n)) :
    AdaptedProfile n (positiveWiringData B) ≃ PositiveBoundaryProfile n B :=
  (Equiv.refl (NonnegativeTorusHeight n)).subtypeEquiv
    (absoluteAdaptedCondition_positiveWiring B)

@[simp] lemma adaptedProfileWeight_positiveWiring (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) (ξ : AdaptedProfile n (positiveWiringData B)) :
    adaptedProfileWeight ξ =
      positiveBoundaryWeight (positiveWiringProfileEquiv n B ξ) := rfl

/-- Specialization recovers the original strict-positive weighted sum exactly,
not merely up to a numerical bound. -/
theorem sum_adapted_abs_positiveWiring (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) (F : NonnegativeTorusHeight n → ℝ) :
    (∑ h : AdaptedHeight n (positiveWiringData B), F (nonnegativeAbs h.1)) =
      ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ * F ξ.1 := by
  rw [sum_adapted_abs]
  exact Fintype.sum_equiv (positiveWiringProfileEquiv n B) _ _ (fun ξ => rfl)

/-! ### A genuinely mixed interval family, including bounded symmetric data -/

/-- A mixed family: positive vertices have `[1,+∞]`, symmetric vertices have
the bounded symmetric interval `[-a,a]`, and all other vertices are free.
This makes both clauses of `|h|`-adaptedness non-vacuous simultaneously. -/
def mixedIntervalData {n : ℕ} (Bp Bs : Set (Vertex n))
    (hd : Disjoint Bp Bs) (a : ℤ) (ha : 0 ≤ a) : AdaptedBoundaryData n where
  Bpos := Bp
  Bsym := Bs
  lower v := if v ∈ Bp then ((1 : ℤ) : EInt) else
    if v ∈ Bs then ((-a : ℤ) : EInt) else ⊥
  upper v := if v ∈ Bp then ⊤ else if v ∈ Bs then (a : EInt) else ⊤
  ordered := by
    intro v
    by_cases hp : v ∈ Bp
    · simp [hp]
    by_cases hs : v ∈ Bs
    · simp [hp, hs, ha]
    · simp [hp, hs]
  disjoint := hd
  positive := by
    intro v hv z hz
    simpa [boundaryInterval, hv] using hz
  symmetric := by
    intro v hv
    have hp : v ∉ Bp := (Set.disjoint_right.mp hd) hv
    simpa [hp, hv] using boundaryInterval_neg_finite a

lemma mixedInterval_κ_pos {n : ℕ} {Bp Bs : Set (Vertex n)}
    {hd : Disjoint Bp Bs} {a : ℤ} {ha : 0 ≤ a} {v : Vertex n}
    (hv : v ∈ Bp) :
    (mixedIntervalData Bp Bs hd a ha).κ v = Set.Ici 1 := by
  simp [AdaptedBoundaryData.κ, mixedIntervalData, hv]

lemma mixedInterval_κ_sym {n : ℕ} {Bp Bs : Set (Vertex n)}
    {hd : Disjoint Bp Bs} {a : ℤ} {ha : 0 ≤ a} {v : Vertex n}
    (hv : v ∈ Bs) :
    (mixedIntervalData Bp Bs hd a ha).κ v =
      boundaryInterval ((-a : ℤ) : EInt) (a : EInt) := by
  have hp : v ∉ Bp := (Set.disjoint_right.mp hd) hv
  simp [AdaptedBoundaryData.κ, mixedIntervalData, hp, hv]

end

end SquareIce.TorusLimit
