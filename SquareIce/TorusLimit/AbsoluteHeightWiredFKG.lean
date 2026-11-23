import SquareIce.TorusLimit.TorusHeightFKG

/-!
# Absolute-height FKG on the globally wired finite torus sector

This is the one-global-sign case of the sign-fiber argument in DCHLRR,
Proposition 2.2 and Remark 2.3. A height is *unisigned* if it is everywhere
nonnegative or everywhere nonpositive. On this sector an absolute height has
exactly two signed representatives. Consequently its conditional uniform law
is the uniform law on nonnegative periodic heights, to which the ordinary
four-functions/FKG theorem applies.

This is not the full absolute-height FKG theorem: configurations with several
independently signed positive clusters, their `2^k` fiber weights, and CBC are
outside this file.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Pointwise negation of a periodic normalized height. -/
def torusHeightNeg {n : ℕ} (h : TorusHeight n) : TorusHeight n where
  val :=
    { val := fun x => -h.1.1 x
      property := by
        constructor
        · simp [h.1.2.1]
        · intro x y hxy
          have hh := h.1.2.2 x y hxy
          simp only [neg_sub_neg]
          exact (abs_sub_comm _ _).trans hh }
  property x := by
    constructor
    · change -h.1.1 (x + ((n : ℤ), 0)) = -h.1.1 x
      rw [(h.2 x).1]
    · change -h.1.1 (x + (0, (n : ℤ))) = -h.1.1 x
      rw [(h.2 x).2]

@[simp] lemma torusHeightNeg_apply {n : ℕ} (h : TorusHeight n) (x : Lattice) :
    (torusHeightNeg h).1.1 x = -h.1.1 x := rfl

@[simp] lemma torusHeightNeg_neg {n : ℕ} (h : TorusHeight n) :
    torusHeightNeg (torusHeightNeg h) = h := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  simp

/-- Pointwise absolute value still has unit jumps on every nearest-neighbor
edge. The integer arithmetic treats the values next to zero explicitly. -/
lemma abs_height_sub_height {n : ℕ} (h : TorusHeight n)
    {x y : Lattice} (hxy : Adjacent x y) :
    abs (|h.1.1 x| - |h.1.1 y|) = 1 := by
  have hh := h.1.2.2 x y hxy
  have hab : h.1.1 y = h.1.1 x - 1 ∨ h.1.1 y = h.1.1 x + 1 := by
    rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hh with hd | hd
    · left
      omega
    · right
      omega
  rcases hab with hy | hy <;> rw [hy]
  · set a := h.1.1 x
    rcases le_or_gt a 0 with ha | ha
    · rw [abs_of_nonpos ha, abs_of_nonpos (by omega : a - 1 ≤ 0)]
      have he : -a - (-(a - 1)) = (-1 : ℤ) := by ring
      rw [he]
      norm_num
    · by_cases ha1 : a = 1
      · norm_num [ha1]
      · rw [abs_of_nonneg (by omega : 0 ≤ a),
          abs_of_nonneg (by omega : 0 ≤ a - 1)]
        norm_num
  · set a := h.1.1 x
    rcases le_or_gt a (-1) with ha | ha
    · rw [abs_of_nonpos (by omega : a ≤ 0),
        abs_of_nonpos (by omega : a + 1 ≤ 0)]
      norm_num
    · by_cases ha0 : a = 0
      · norm_num [ha0]
      · rw [abs_of_nonneg (by omega : 0 ≤ a),
          abs_of_nonneg (by omega : 0 ≤ a + 1)]
        norm_num

/-- The nonnegative periodic height obtained from pointwise absolute values. -/
def torusHeightAbs {n : ℕ} (h : TorusHeight n) : TorusHeight n where
  val :=
    { val := fun x => |h.1.1 x|
      property := by
        constructor
        · simp [h.1.2.1]
        · intro x y hxy
          exact abs_height_sub_height h hxy }
  property x := by
    constructor <;> simp only [(h.2 x).1, (h.2 x).2]

@[simp] lemma torusHeightAbs_apply {n : ℕ} (h : TorusHeight n) (x : Lattice) :
    (torusHeightAbs h).1.1 x = |h.1.1 x| := rfl

@[simp] lemma torusHeightAbs_neg {n : ℕ} (h : TorusHeight n) :
    torusHeightAbs (torusHeightNeg h) = torusHeightAbs h := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  simp

/-- The pointwise nonnegative periodic heights form a distributive
sublattice. -/
def nonnegativeTorusHeightSublattice (n : ℕ) : Sublattice (TorusHeight n) where
  carrier := {h | ∀ x, 0 ≤ h.1.1 x}
  supClosed' := by
    intro a ha b hb x
    simp only [torusHeight_sup_apply]
    exact le_max_of_le_left (ha x)
  infClosed' := by
    intro a ha b hb x
    simp only [torusHeight_inf_apply]
    exact le_min (ha x) (hb x)

/-- Nonnegative periodic heights, the representatives of absolute heights. -/
def NonnegativeTorusHeight (n : ℕ) :=
  {h : TorusHeight n // ∀ x, 0 ≤ h.1.1 x}

instance nonnegativeTorusHeightDistribLattice (n : ℕ) :
    DistribLattice (NonnegativeTorusHeight n) :=
  inferInstanceAs (DistribLattice ↥(nonnegativeTorusHeightSublattice n))

@[simp] lemma nonnegativeTorusHeight_sup_apply (n : ℕ)
    (a b : NonnegativeTorusHeight n) (x : Lattice) :
    (a ⊔ b).1.1.1 x = max (a.1.1.1 x) (b.1.1.1 x) := rfl

@[simp] lemma nonnegativeTorusHeight_inf_apply (n : ℕ)
    (a b : NonnegativeTorusHeight n) (x : Lattice) :
    (a ⊓ b).1.1.1 x = min (a.1.1.1 x) (b.1.1.1 x) := rfl

/-- The canonical nonnegative representative of the absolute value. -/
def nonnegativeAbs {n : ℕ} (h : TorusHeight n) : NonnegativeTorusHeight n :=
  ⟨torusHeightAbs h, fun _ => abs_nonneg _⟩

@[simp] lemma nonnegativeAbs_apply {n : ℕ} (h : TorusHeight n) (x : Lattice) :
    (nonnegativeAbs h).1.1.1 x = |h.1.1 x| := rfl

/-- Height on which all nonzero values have one global sign. -/
def UnisignedHeight {n : ℕ} (h : TorusHeight n) : Prop :=
  (∀ x, 0 ≤ h.1.1 x) ∨ (∀ x, h.1.1 x ≤ 0)

/-- The globally wired sector of the periodic-height lattice. -/
def UnisignedTorusHeight (n : ℕ) :=
  {h : TorusHeight n // UnisignedHeight h}

@[simp] lemma torusHeightAbs_of_nonneg {n : ℕ} (h : NonnegativeTorusHeight n) :
    torusHeightAbs h.1 = h.1 := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  simp [abs_of_nonneg (h.2 x)]

@[simp] lemma nonnegativeAbs_neg_of_nonneg {n : ℕ} (h : NonnegativeTorusHeight n) :
    nonnegativeAbs (torusHeightNeg h.1) = h := by
  apply Subtype.ext
  change torusHeightAbs (torusHeightNeg h.1) = h.1
  rw [torusHeightAbs_neg, torusHeightAbs_of_nonneg]

/-- The corresponding sector of actual zero-winding torus environments. -/
def UnisignedZeroWindingEnvironment (n : ℕ) [NeZero n] :=
  {ω : ZeroWindingEnvironment n // UnisignedHeight (zeroWindingHeight ω)}

/-- The distinguished neighbour of the origin has height `±1`. -/
lemma abs_height_one_zero {n : ℕ} (h : TorusHeight n) :
    |h.1.1 (1, 0)| = 1 := by
  have hh := h.1.2.2 0 (1, 0) (Or.inl rfl)
  simpa [h.1.2.1] using hh

lemma height_one_zero_nonneg {n : ℕ} (h : NonnegativeTorusHeight n) :
    h.1.1.1 (1, 0) = 1 := by
  have hh := abs_height_one_zero h.1
  rw [abs_of_nonneg (h.2 (1, 0))] at hh
  exact hh

/-- A nonnegative height cannot also be nonpositive: its value at `(1,0)`
is one. -/
lemma not_forall_nonpos_of_nonneg {n : ℕ} (h : NonnegativeTorusHeight n) :
    ¬ ∀ x, h.1.1.1 x ≤ 0 := by
  intro hh
  have h0 := hh (1, 0)
  have h1 := height_one_zero_nonneg h
  omega

/-- The positive or negative copy representing a unisigned height. -/
def unisignedHeightToSum {n : ℕ} (u : UnisignedTorusHeight n) :
    NonnegativeTorusHeight n ⊕ NonnegativeTorusHeight n :=
  if hu : ∀ x, 0 ≤ u.1.1.1 x then
    Sum.inl ⟨u.1, hu⟩
  else
    Sum.inr (nonnegativeAbs u.1)

/-- A nonnegative height with either of the two global signs. -/
def unisignedHeightOfSum {n : ℕ}
    (q : NonnegativeTorusHeight n ⊕ NonnegativeTorusHeight n) :
    UnisignedTorusHeight n :=
  match q with
  | Sum.inl h => ⟨h.1, Or.inl h.2⟩
  | Sum.inr h => ⟨torusHeightNeg h.1, Or.inr (fun x => neg_nonpos.mpr (h.2 x))⟩

/-- The two global signs make the unisigned sector two disjoint copies of the
nonnegative heights. -/
def unisignedHeightEquiv (n : ℕ) :
    UnisignedTorusHeight n ≃ (NonnegativeTorusHeight n ⊕ NonnegativeTorusHeight n) where
  toFun := unisignedHeightToSum
  invFun := unisignedHeightOfSum
  left_inv u := by
    by_cases hu : ∀ x, 0 ≤ u.1.1.1 x
    · unfold unisignedHeightOfSum unisignedHeightToSum
      rw [dif_pos hu]
      exact Subtype.ext rfl
    · have hn : ∀ x, u.1.1.1 x ≤ 0 := u.2.resolve_left hu
      unfold unisignedHeightOfSum unisignedHeightToSum
      rw [dif_neg hu]
      apply Subtype.ext
      change torusHeightNeg (nonnegativeAbs u.1).1 = u.1
      apply Subtype.ext
      apply Subtype.ext
      funext x
      simp [abs_of_nonpos (hn x)]
  right_inv q := by
    rcases q with h | h
    · unfold unisignedHeightOfSum unisignedHeightToSum
      rw [dif_pos h.2]
      exact congrArg Sum.inl (Subtype.ext rfl)
    · have hp : ¬ ∀ x, 0 ≤ (torusHeightNeg h.1).1.1 x := by
        intro hh
        have h0 := hh (1, 0)
        have h1 := height_one_zero_nonneg h
        simp only [torusHeightNeg_apply] at h0
        omega
      unfold unisignedHeightOfSum unisignedHeightToSum
      rw [dif_neg hp, nonnegativeAbs_neg_of_nonneg]


noncomputable instance nonnegativeTorusHeightFintype (n : ℕ) [NeZero n] :
    Fintype (NonnegativeTorusHeight n) := by
  exact Subtype.fintype _

noncomputable instance unisignedTorusHeightFintype (n : ℕ) [NeZero n] :
    Fintype (UnisignedTorusHeight n) := by
  exact Subtype.fintype _

noncomputable instance unisignedZeroWindingFintype (n : ℕ) [NeZero n] :
    Fintype (UnisignedZeroWindingEnvironment n) := by
  exact Subtype.fintype _

instance unisignedZeroWindingMeasurableSpace (n : ℕ) [NeZero n] :
    MeasurableSpace (UnisignedZeroWindingEnvironment n) := ⊤

instance unisignedZeroWindingMeasurableSingletonClass (n : ℕ) [NeZero n] :
    MeasurableSingletonClass (UnisignedZeroWindingEnvironment n) := ⟨fun _ => trivial⟩

/-- Restrict the established zero-winding/periodic-height equivalence to the
unisigned sector. -/
def zeroWindingUnisignedEquiv (n : ℕ) [NeZero n] :
    UnisignedZeroWindingEnvironment n ≃ UnisignedTorusHeight n :=
  (zeroWindingHeightEquiv n).subtypeEquiv (fun _ => Iff.rfl)

instance nonnegativeTorusHeightNonempty (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] : Nonempty (NonnegativeTorusHeight n) :=
  ⟨nonnegativeAbs (zeroWindingHeight (Classical.arbitrary (ZeroWindingEnvironment n)))⟩

instance unisignedTorusHeightNonempty (n : ℕ) [NeZero n]
    [Nonempty (NonnegativeTorusHeight n)] : Nonempty (UnisignedTorusHeight n) :=
  let h := Classical.arbitrary (NonnegativeTorusHeight n)
  ⟨⟨h.1, Or.inl h.2⟩⟩

instance unisignedZeroWindingNonempty (n : ℕ) [NeZero n]
    [Nonempty (UnisignedTorusHeight n)] : Nonempty (UnisignedZeroWindingEnvironment n) :=
  ⟨(zeroWindingUnisignedEquiv n).symm (Classical.arbitrary (UnisignedTorusHeight n))⟩

@[simp] lemma nonnegativeAbs_of_nonneg {n : ℕ} (h : NonnegativeTorusHeight n) :
    nonnegativeAbs h.1 = h := by
  apply Subtype.ext
  exact torusHeightAbs_of_nonneg h

/-- Extract the common nonnegative representative from either sign copy. -/
def nonnegativeOfSum {n : ℕ}
    (q : NonnegativeTorusHeight n ⊕ NonnegativeTorusHeight n) :
    NonnegativeTorusHeight n :=
  match q with
  | Sum.inl h => h
  | Sum.inr h => h

@[simp] lemma nonnegativeOfSum_toSum {n : ℕ} (u : UnisignedTorusHeight n) :
    nonnegativeOfSum (unisignedHeightToSum u) = nonnegativeAbs u.1 := by
  by_cases hu : ∀ x, 0 ≤ u.1.1.1 x
  · unfold unisignedHeightToSum nonnegativeOfSum
    rw [dif_pos hu]
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact (abs_of_nonneg (hu x)).symm
  · unfold unisignedHeightToSum nonnegativeOfSum
    rw [dif_neg hu]

/-- Every absolute height has exactly two globally wired representatives. -/
lemma sum_unisigned_abs {n : ℕ} [NeZero n] (F : NonnegativeTorusHeight n → ℝ) :
    (∑ u : UnisignedTorusHeight n, F (nonnegativeAbs u.1)) =
      2 * ∑ h : NonnegativeTorusHeight n, F h := by
  calc
    (∑ u : UnisignedTorusHeight n, F (nonnegativeAbs u.1)) =
        ∑ q : NonnegativeTorusHeight n ⊕ NonnegativeTorusHeight n,
          F (nonnegativeOfSum q) :=
      Fintype.sum_equiv (unisignedHeightEquiv n)
        (fun u : UnisignedTorusHeight n => F (nonnegativeAbs u.1))
        (fun q : NonnegativeTorusHeight n ⊕ NonnegativeTorusHeight n =>
          F (nonnegativeOfSum q))
        (fun u => by
          change F (nonnegativeAbs u.1) =
            F (nonnegativeOfSum (unisignedHeightToSum u))
          rw [nonnegativeOfSum_toSum])
    _ = 2 * ∑ h : NonnegativeTorusHeight n, F h := by
      rw [Fintype.sum_sum_type]
      simp only [nonnegativeOfSum]
      ring

@[simp] lemma card_unisignedHeight (n : ℕ) [NeZero n] :
    Fintype.card (UnisignedTorusHeight n) =
      2 * Fintype.card (NonnegativeTorusHeight n) := by
  calc
    Fintype.card (UnisignedTorusHeight n) =
        Fintype.card (NonnegativeTorusHeight n ⊕ NonnegativeTorusHeight n) :=
      Fintype.card_congr (unisignedHeightEquiv n)
    _ = 2 * Fintype.card (NonnegativeTorusHeight n) := by
      simp [two_mul]

/-- Uniform FKG on nonnegative periodic heights. -/
theorem nonnegativeTorusHeight_fkg_sum (n : ℕ) [NeZero n]
    (f g : NonnegativeTorusHeight n → ℝ) (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g)
    (hf : Monotone f) (hg : Monotone g) :
    (∑ h, f h) * (∑ h, g h) ≤
      (Fintype.card (NonnegativeTorusHeight n) : ℝ) * (∑ h, f h * g h) := by
  have h := fkg f g (fun _ : NonnegativeTorusHeight n => (1 : ℝ))
    (fun _ => zero_le_one) hf₀ hg₀ hf hg (fun _ _ => by simp)
  simpa only [Pi.mul_apply, mul_one, one_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using h

/-- Unnormalized absolute-height FKG on the globally wired height sector. -/
theorem unisignedHeight_abs_fkg_sum (n : ℕ) [NeZero n]
    (f g : NonnegativeTorusHeight n → ℝ) (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g)
    (hf : Monotone f) (hg : Monotone g) :
    (∑ u : UnisignedTorusHeight n, f (nonnegativeAbs u.1)) *
        (∑ u : UnisignedTorusHeight n, g (nonnegativeAbs u.1)) ≤
      (Fintype.card (UnisignedTorusHeight n) : ℝ) *
        (∑ u : UnisignedTorusHeight n,
          f (nonnegativeAbs u.1) * g (nonnegativeAbs u.1)) := by
  have h := nonnegativeTorusHeight_fkg_sum n f g hf₀ hg₀ hf hg
  rw [sum_unisigned_abs f, sum_unisigned_abs g,
    sum_unisigned_abs (fun h => f h * g h), card_unisignedHeight]
  have h4 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)
  push_cast
  nlinarith [h4]

/-- The absolute-height observable on an actual unisigned zero-winding
configuration. -/
def unisignedAbsoluteHeight {n : ℕ} [NeZero n]
    (ω : UnisignedZeroWindingEnvironment n) : NonnegativeTorusHeight n :=
  nonnegativeAbs (zeroWindingHeight ω.1)

@[simp] lemma unisignedAbsoluteHeight_apply {n : ℕ} [NeZero n]
    (ω : UnisignedZeroWindingEnvironment n) (x : Lattice) :
    (unisignedAbsoluteHeight ω).1.1.1 x =
      |normalizedHeight (periodicLift ω.1.1) x| := rfl

/-- Unnormalized absolute-height FKG on actual zero-winding configurations. -/
theorem unisignedZeroWinding_abs_fkg_sum (n : ℕ) [NeZero n]
    (f g : NonnegativeTorusHeight n → ℝ) (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g)
    (hf : Monotone f) (hg : Monotone g) :
    (∑ ω : UnisignedZeroWindingEnvironment n, f (unisignedAbsoluteHeight ω)) *
        (∑ ω : UnisignedZeroWindingEnvironment n, g (unisignedAbsoluteHeight ω)) ≤
      (Fintype.card (UnisignedZeroWindingEnvironment n) : ℝ) *
        (∑ ω : UnisignedZeroWindingEnvironment n,
          f (unisignedAbsoluteHeight ω) * g (unisignedAbsoluteHeight ω)) := by
  have h := unisignedHeight_abs_fkg_sum n f g hf₀ hg₀ hf hg
  have ef : (∑ ω : UnisignedZeroWindingEnvironment n,
      f (unisignedAbsoluteHeight ω)) =
      ∑ u : UnisignedTorusHeight n, f (nonnegativeAbs u.1) := by
    exact Fintype.sum_equiv (zeroWindingUnisignedEquiv n)
      (fun ω : UnisignedZeroWindingEnvironment n => f (unisignedAbsoluteHeight ω))
      (fun u : UnisignedTorusHeight n => f (nonnegativeAbs u.1)) (fun _ => rfl)
  have eg : (∑ ω : UnisignedZeroWindingEnvironment n,
      g (unisignedAbsoluteHeight ω)) =
      ∑ u : UnisignedTorusHeight n, g (nonnegativeAbs u.1) := by
    exact Fintype.sum_equiv (zeroWindingUnisignedEquiv n)
      (fun ω : UnisignedZeroWindingEnvironment n => g (unisignedAbsoluteHeight ω))
      (fun u : UnisignedTorusHeight n => g (nonnegativeAbs u.1)) (fun _ => rfl)
  have efg : (∑ ω : UnisignedZeroWindingEnvironment n,
      f (unisignedAbsoluteHeight ω) * g (unisignedAbsoluteHeight ω)) =
      ∑ u : UnisignedTorusHeight n, f (nonnegativeAbs u.1) * g (nonnegativeAbs u.1) := by
    exact Fintype.sum_equiv (zeroWindingUnisignedEquiv n)
      (fun ω : UnisignedZeroWindingEnvironment n =>
        f (unisignedAbsoluteHeight ω) * g (unisignedAbsoluteHeight ω))
      (fun u : UnisignedTorusHeight n => f (nonnegativeAbs u.1) * g (nonnegativeAbs u.1))
      (fun _ => rfl)
  rw [ef, eg, efg, Fintype.card_congr (zeroWindingUnisignedEquiv n)]
  exact h

/-- The uniform conditional law on the globally wired sector of the actual
zero-winding torus measure. -/
noncomputable def unisignedZeroWindingMeasure (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)] :
    Measure (UnisignedZeroWindingEnvironment n) :=
  (PMF.uniformOfFintype _).toMeasure

instance unisignedZeroWindingMeasure_isProbability (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)] :
    IsProbabilityMeasure (unisignedZeroWindingMeasure n) := by
  unfold unisignedZeroWindingMeasure
  infer_instance

/-- Genuine finite absolute-height FKG for the uniform globally wired sector
of the actual zero-winding torus law. -/
theorem unisignedZeroWindingMeasure_abs_fkg (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)]
    (f g : NonnegativeTorusHeight n → ℝ) (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g)
    (hf : Monotone f) (hg : Monotone g) :
    (∫ ω, f (unisignedAbsoluteHeight ω) ∂unisignedZeroWindingMeasure n) *
        (∫ ω, g (unisignedAbsoluteHeight ω) ∂unisignedZeroWindingMeasure n) ≤
      ∫ ω, f (unisignedAbsoluteHeight ω) * g (unisignedAbsoluteHeight ω)
        ∂unisignedZeroWindingMeasure n := by
  have h := unisignedZeroWinding_abs_fkg_sum n f g hf₀ hg₀ hf hg
  have hN : (0 : ℝ) < (Fintype.card (UnisignedZeroWindingEnvironment n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold unisignedZeroWindingMeasure
  rw [integral_uniformPmfMeasure, integral_uniformPmfMeasure,
    integral_uniformPmfMeasure]
  have h' := (div_le_div_iff_of_pos_right (mul_pos hN hN)).2 h
  calc
    ((∑ x, f (unisignedAbsoluteHeight x)) /
          Fintype.card (UnisignedZeroWindingEnvironment n)) *
        ((∑ x, g (unisignedAbsoluteHeight x)) /
          Fintype.card (UnisignedZeroWindingEnvironment n)) =
      ((∑ x, f (unisignedAbsoluteHeight x)) *
          ∑ x, g (unisignedAbsoluteHeight x)) /
        ((Fintype.card (UnisignedZeroWindingEnvironment n) : ℝ) *
          Fintype.card (UnisignedZeroWindingEnvironment n)) := by ring
    _ ≤ ((Fintype.card (UnisignedZeroWindingEnvironment n) : ℝ) *
          ∑ x, f (unisignedAbsoluteHeight x) * g (unisignedAbsoluteHeight x)) /
        ((Fintype.card (UnisignedZeroWindingEnvironment n) : ℝ) *
          Fintype.card (UnisignedZeroWindingEnvironment n)) := h'
    _ = (∑ x, f (unisignedAbsoluteHeight x) * g (unisignedAbsoluteHeight x)) /
        Fintype.card (UnisignedZeroWindingEnvironment n) := by
      field_simp [ne_of_gt hN]

end
end SquareIce.TorusLimit
