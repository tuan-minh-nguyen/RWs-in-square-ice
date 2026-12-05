import SquareIce.Probability.RaySpinkaPlanarFKG
import SquareIce.TorusLimit.AdaptedAbsoluteBoundary

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! Exact absolute-value observations for the finite planar height law.
The interval [-a,a] is not the observation {|h|=a}.  Retain the finite
ambient signed law and impose the absolute observations as a separate
constraint on its absolute profiles.  The component weight is unchanged.
Source: Ray--Spinka, arXiv:2004.00028v1, Proposition 3.4 and Section 4.2. -/

open scoped BigOperators
open SquareIce InfiniteVolume
namespace SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinkaPlanarFKG

noncomputable section
private local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {D : Set Lattice} [Fintype D]

/-- A common finite ambient carrier, with no prescribed positive signs. -/
def boundedSignedData (M : ℕ) : PlanarBoundaryData D where
  Bpos := ∅
  Bsym := Set.univ
  lower := fun _ => ((-(M : ℤ) : ℤ) : EInt)
  upper := fun _ => ((M : ℤ) : EInt)
  ordered := fun _ => WithBotTop.coe_le_coe.mpr (by omega)
  disjoint := by simp
  positive := by simp
  symmetric := by
    intro v _
    simpa only [IntegerInterval, TorusLimit.boundaryInterval] using
      (TorusLimit.boundaryInterval_neg_finite (M : ℤ))

omit [Fintype D] in
lemma boundedSignedCondition_iff (M : ℕ) (h : PlanarHeight D) :
    SignedCondition (boundedSignedData M) h ↔ ∀ v, |h.1 v| ≤ (M : ℤ) := by
  constructor
  · intro hh v
    have hv := hh v (Or.inr (Set.mem_univ v))
    change ((-(M : ℤ) : ℤ) : EInt) ≤ (h.1 v : EInt) ∧
      (h.1 v : EInt) ≤ ((M : ℤ) : EInt) at hv
    exact abs_le.mpr ⟨WithBotTop.coe_le_coe.mp hv.1,
      WithBotTop.coe_le_coe.mp hv.2⟩
  · intro hh v _
    have hv := abs_le.mp (hh v)
    exact ⟨WithBotTop.coe_le_coe.mpr hv.1, WithBotTop.coe_le_coe.mpr hv.2⟩

/-- The bounded carrier is finite without any restriction on the geometry of D. -/
theorem boundedSigned_finite (M : ℕ) : Finite (SignedHom (boundedSignedData (D := D) M)) := by
  let f : SignedHom (boundedSignedData (D := D) M) →
      (D → Fin (2*M+1)) := fun h v =>
    ⟨(h.1.1 v + (M : ℤ)).toNat, by
      have hv := abs_le.mp ((boundedSignedCondition_iff M h.1).mp h.2 v)
      omega⟩
  apply Finite.of_injective f
  intro h k hk
  apply Subtype.ext
  apply Subtype.ext
  funext v
  have hv := congrArg (fun g : D → Fin (2*M+1) => (g v).val) hk
  change (h.1.1 v + (M : ℤ)).toNat = (k.1.1 v + (M : ℤ)).toNat at hv
  have hh := abs_le.mp ((boundedSignedCondition_iff M h.1).mp h.2 v)
  have hk' := abs_le.mp ((boundedSignedCondition_iff M k.1).mp k.2 v)
  omega

/-- A charged exact fibre supplies nonemptiness of the ambient carrier. -/
theorem boundedSigned_admissible (M : ℕ) (h : PlanarHeight D)
    (hh : ∀ v, |h.1 v| ≤ (M : ℤ)) : Admissible (boundedSignedData (D := D) M) :=
  ⟨boundedSigned_finite M, ⟨⟨h, (boundedSignedCondition_iff M h).mpr hh⟩⟩⟩

variable (C : PlanarBoundaryData D) [Admissible C]

/-- Exact observations on the indicated set, not upper bounds on |h|. -/
def exactObserved (S : Set D) (a : D → ℤ) (x : PlanarProfile D) : Prop :=
  ∀ v ∈ S, x.1 v = a v

abbrev ExactSignedFibre (S : Set D) (a : D → ℤ) :=
  {h : SignedHom C // exactObserved S a (absoluteOfSignedHom C h).1}

/-- The actual profile weight after the exact observations have been made. -/
def exactWeight (S : Set D) (a : D → ℤ) (x : AbsoluteHom C) : ℝ :=
  if exactObserved S a x.1 then profileWeight C x else 0

omit [Admissible C] in
lemma exactWeight_nonneg (S : Set D) (a : D → ℤ) :
    0 ≤ exactWeight C S a := by
  intro x
  unfold exactWeight
  split
  · exact (profileWeight_pos C x).le
  · exact le_rfl

omit [Fintype D] in
/-- The exact two observation constraints are preserved by min and max in
that order.  This is the source of the conditional comparison. -/
lemma exactObserved_inf_sup {S : Set D} {a b : D → ℤ}
    {x y : PlanarProfile D} (ha : exactObserved S a x)
    (hb : exactObserved S b y) (hab : ∀ v ∈ S, a v ≤ b v) :
    exactObserved S a (x ⊓ y) ∧ exactObserved S b (x ⊔ y) := by
  constructor
  · intro v hv
    change min (x.1 v) (y.1 v) = a v
    rw [ha v hv, hb v hv, min_eq_left (hab v hv)]
  · intro v hv
    change max (x.1 v) (y.1 v) = b v
    rw [ha v hv, hb v hv, max_eq_right (hab v hv)]

omit [Admissible C] in
/-- Holley comparison for exact absolute observations in the common ambient
law.  This uses the already verified component weight inequality. -/
theorem exactWeight_cross_holley (S : Set D) (a b : D → ℤ)
    (hab : ∀ v ∈ S, a v ≤ b v) (x y : AbsoluteHom C) :
    exactWeight C S a x * exactWeight C S b y ≤
      exactWeight C S a (x ⊓ y) * exactWeight C S b (x ⊔ y) := by
  by_cases hx : exactObserved S a x.1
  · by_cases hy : exactObserved S b y.1
    · have hxy := exactObserved_inf_sup hx hy hab
      have hmin : exactObserved S a (x ⊓ y).1 := hxy.1
      have hmax : exactObserved S b (x ⊔ y).1 := hxy.2
      simp only [exactWeight, hx, hy, hmin, hmax, if_true]
      have h := absoluteRawWeight_cross_holley (BoundaryOrder.refl C) x.1 y.1
      change absoluteRawWeight C x.1 * absoluteRawWeight C y.1 ≤
        absoluteRawWeight C (x ⊓ y).1 * absoluteRawWeight C (x ⊔ y).1 at h
      simpa only [absoluteRawWeight_eq_profileWeight] using h
    · simp only [exactWeight, hy, if_false, mul_zero]
      exact mul_nonneg (exactWeight_nonneg C S a _) (exactWeight_nonneg C S b _)
  · simp only [exactWeight, hx, if_false, zero_mul]
    exact mul_nonneg (exactWeight_nonneg C S a _) (exactWeight_nonneg C S b _)

/-- Exact counting identity for the actual uniform signed observation fibre. -/
theorem sum_exactSignedFibre (S : Set D) (a : D → ℤ)
    (F : PlanarProfile D → ℝ) :
    (∑ h : ExactSignedFibre C S a, F (absoluteOfSignedHom C h.1).1) =
      ∑ x : AbsoluteHom C, exactWeight C S a x * F x.1 := by
  calc
    _ = ∑ h : SignedHom C,
        if exactObserved S a (absoluteOfSignedHom C h).1 then
          F (absoluteOfSignedHom C h).1 else 0 := by
      rw [← Finset.sum_filter]
      symm
      apply Finset.sum_subtype
      simp
    _ = ∑ x : AbsoluteHom C, profileWeight C x *
        (if exactObserved S a x.1 then F x.1 else 0) :=
      sum_signedHom_absolute C (fun x => if exactObserved S a x then F x else 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : exactObserved S a x.1 <;> simp [exactWeight, hx]

lemma card_exactSignedFibre_cast (S : Set D) (a : D → ℤ) :
    (Fintype.card (ExactSignedFibre C S a) : ℝ) =
      ∑ x : AbsoluteHom C, exactWeight C S a x := by
  simpa using sum_exactSignedFibre C S a (fun _ => (1 : ℝ))

/-- The comparison on the exact conditional signed laws.  A charged
observation fibre is the only nonemptiness requirement. -/
theorem exactSignedFibre_cbc (S : Set D) (a b : D → ℤ)
    [Nonempty (ExactSignedFibre C S a)] [Nonempty (ExactSignedFibre C S b)]
    (hab : ∀ v ∈ S, a v ≤ b v)
    (F : PlanarProfile D → ℝ) (hF : Monotone F) (hF0 : 0 ≤ F) :
    (∑ h : ExactSignedFibre C S a, F (absoluteOfSignedHom C h.1).1) /
      (Fintype.card (ExactSignedFibre C S a) : ℝ) ≤
    (∑ h : ExactSignedFibre C S b, F (absoluteOfSignedHom C h.1).1) /
      (Fintype.card (ExactSignedFibre C S b) : ℝ) := by
  let Z (c : D → ℤ) : ℝ := ∑ x : AbsoluteHom C, exactWeight C S c x
  have hZa : 0 < Z a := by
    dsimp only [Z]
    rw [← card_exactSignedFibre_cast C S a]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ExactSignedFibre C S a))
  have hZb : 0 < Z b := by
    dsimp only [Z]
    rw [← card_exactSignedFibre_cast C S b]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ExactSignedFibre C S b))
  let p (x : AbsoluteHom C) := exactWeight C S a x / Z a
  let q (x : AbsoluteHom C) := exactWeight C S b x / Z b
  have hp : ∑ x, p x = 1 := by
    dsimp [p]
    rw [← Finset.sum_div]
    exact div_self hZa.ne'
  have hq : ∑ x, q x = 1 := by
    dsimp [q]
    rw [← Finset.sum_div]
    exact div_self hZb.ne'
  have hp0 : 0 ≤ p := fun x => div_nonneg (exactWeight_nonneg C S a x) hZa.le
  have hq0 : 0 ≤ q := fun x => div_nonneg (exactWeight_nonneg C S b x) hZb.le
  have hpq : ∀ x y, p x * q y ≤ p (x ⊓ y) * q (x ⊔ y) := by
    intro x y
    dsimp [p,q]
    rw [div_mul_div_comm, div_mul_div_comm]
    exact div_le_div_of_nonneg_right (exactWeight_cross_holley C S a b hab x y)
      (mul_nonneg hZa.le hZb.le)
  have h := holley p q (fun x : AbsoluteHom C => F x.1)
    (fun x => hF0 x.1) hp0 hq0 (fun _ _ hxy => hF hxy)
    (hp.trans hq.symm) hpq
  rw [sum_exactSignedFibre C S a, sum_exactSignedFibre C S b,
    card_exactSignedFibre_cast C S a, card_exactSignedFibre_cast C S b]
  have eqSum (c : D → ℤ) :
      (∑ x : AbsoluteHom C, F x.1 * (exactWeight C S c x / Z c)) =
      (∑ x : AbsoluteHom C, exactWeight C S c x * F x.1) / Z c := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    ring
  change (∑ x : AbsoluteHom C, exactWeight C S a x * F x.1) / Z a ≤
    (∑ x : AbsoluteHom C, exactWeight C S b x * F x.1) / Z b
  rw [← eqSum a, ← eqSum b]
  exact h

end
end SquareIce.RaySpinka.ExactAbsoluteObservation
