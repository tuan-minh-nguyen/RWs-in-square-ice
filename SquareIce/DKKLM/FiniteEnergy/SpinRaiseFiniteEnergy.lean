import SquareIce.DKKLM.FiniteEnergy.SpinLowerFiniteEnergy

set_option warningAsError true

/-!
# Spin-raising finite energy on the signed E8 projection

All-plus counterpart of the spin-lowering estimate on exactly the same
reveal-conditioned signed E8 law.  The normalizer is the positive total mass
of the projected signed joint weight, whose fibres retain the actual odd-spin
completion counts.  This is a fixed finite-set result, not DKKLM (332) or the
path-dependent rectangle assembly in (333).
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower

/-- Set one even spin to its positive (`true`) value. -/
def raiseOne {L : ℕ} (u : Vertex L) (σ : Vertex L → Bool) : Vertex L → Bool :=
  Function.update σ u true

lemma raiseOne_ge {L : ℕ} (u : Vertex L) (σ : Vertex L → Bool) :
    σ ≤ raiseOne u σ := by
  intro x
  by_cases hx : x = u
  · subst x
    simp [raiseOne]
  · simp [raiseOne, Function.update_of_ne hx]

lemma raiseOne_apply_of_ne {L : ℕ} {σ : Vertex L → Bool} {u x : Vertex L}
    (hx : x ≠ u) : raiseOne u σ x = σ x := by
  simp [raiseOne, Function.update_of_ne hx]

lemma mem_spinEvenAgreements_raiseOne_iff_of_notMem_incident {L : ℕ} [NeZero L]
    {u q : Vertex L} (σ : Vertex L → Bool) (hq : q ∉ incidentSquareIndices u) :
    q ∈ spinEvenAgreements (raiseOne u σ) ↔ q ∈ spinEvenAgreements σ := by
  classical
  have he := spinEvenEndpoints_ne_of_notMem_incident hq
  simp only [spinEvenAgreements, Finset.mem_filter, Finset.mem_univ, true_and]
  change (raiseOne u σ (spinEvenEndpoints L q).1 =
      raiseOne u σ (spinEvenEndpoints L q).2) ↔
    σ (spinEvenEndpoints L q).1 = σ (spinEvenEndpoints L q).2
  rw [raiseOne_apply_of_ne he.1, raiseOne_apply_of_ne he.2]

lemma spinEvenAgreements_raiseOne_subset_union {L : ℕ} [NeZero L]
    (u : Vertex L) (σ : Vertex L → Bool) :
    spinEvenAgreements σ ⊆
      spinEvenAgreements (raiseOne u σ) ∪ incidentSquareIndices u := by
  classical
  intro q hq
  by_cases hqL : q ∈ spinEvenAgreements (raiseOne u σ)
  · exact Finset.mem_union_left _ hqL
  · apply Finset.mem_union_right
    by_contra hqI
    exact hqL ((mem_spinEvenAgreements_raiseOne_iff_of_notMem_incident σ hqI).mpr hq)

lemma card_spinEvenAgreements_raiseOne_le {L : ℕ} [NeZero L]
    (u : Vertex L) (σ : Vertex L → Bool) :
    (spinEvenAgreements σ).card ≤
      (spinEvenAgreements (raiseOne u σ)).card + (incidentSquareIndices u).card := by
  classical
  calc
    (spinEvenAgreements σ).card ≤
        (spinEvenAgreements (raiseOne u σ) ∪ incidentSquareIndices u).card :=
      Finset.card_le_card (spinEvenAgreements_raiseOne_subset_union u σ)
    _ ≤ _ := Finset.card_union_le _ _

lemma card_spinEvenAgreements_raiseOne_le_add_four {L : ℕ} [NeZero L]
    (u : Vertex L) (σ : Vertex L → Bool) :
    (spinEvenAgreements σ).card ≤
      (spinEvenAgreements (raiseOne u σ)).card + 4 := by
  exact (card_spinEvenAgreements_raiseOne_le u σ).trans
    (Nat.add_le_add_left (incidentSquareIndices_card_le u) _)

lemma torusSignedCoupling_raiseOne_apply_of_notMem_incident {L : ℕ} [NeZero L]
    {u q : Vertex L} (s : Bool) (Q Qs : Finset (Vertex L)) (r : ℝ)
    (σ : Vertex L → Bool) (hq : q ∉ incidentSquareIndices u) :
    torusSignedCoupling s Q Qs r (raiseOne u σ) q = torusSignedCoupling s Q Qs r σ q := by
  have he := spinEvenEndpoints_ne_of_notMem_incident hq
  unfold torusSignedCoupling
  have he1 : vertexMod L (evenDiagonal (vertexRep L q)).1 ≠ u := by
    simpa only [spinEvenEndpoints] using he.1
  have he2 : vertexMod L (evenDiagonal (vertexRep L q)).2 ≠ u := by
    simpa only [spinEvenEndpoints] using he.2
  rw [raiseOne_apply_of_ne he1, raiseOne_apply_of_ne he2]

/-- On a changed square, a negative coupling after raising either vanishes
or dominates its old value.  Revealed open and closed edges are unchanged. -/
lemma torusSignedCoupling_false_raiseOne_changes {L : ℕ} [NeZero L]
    (Q Qminus : Finset (Vertex L)) {r : ℝ} (hr : 0 ≤ r)
    (u : Vertex L) (σ : Vertex L → Bool) (q : Vertex L) :
    torusSignedCoupling false Q Qminus r (raiseOne u σ) q = 0 ∨
      torusSignedCoupling false Q Qminus r σ q ≤
        torusSignedCoupling false Q Qminus r (raiseOne u σ) q := by
  by_cases hqQs : q ∈ Qminus
  · right
    simp [torusSignedCoupling, hqQs]
  by_cases hqQ : q ∈ Q
  · left
    simp [torusSignedCoupling, hqQ, hqQs]
  rw [torusSignedCoupling_eq_empty_of_notMem false hqQ hqQs,
    torusSignedCoupling_eq_empty_of_notMem false hqQ hqQs]
  by_cases hb : (if raiseOne u σ (spinEvenEndpoints L q).1 = false ∧
      raiseOne u σ (spinEvenEndpoints L q).2 = false then r else 0) = 0
  · exact Or.inl hb
  · right
    cases h1 : σ (spinEvenEndpoints L q).1 <;>
      cases h2 : σ (spinEvenEndpoints L q).2 <;>
      cases g1 : raiseOne u σ (spinEvenEndpoints L q).1 <;>
      cases g2 : raiseOne u σ (spinEvenEndpoints L q).2 <;>
      simp_all

/-- The negative signed partition function has a four-edge local ratio after
raising one even spin. -/
lemma torusSignedIsingPartition_false_le_sixteen_mul_raiseOne {L : ℕ} [NeZero L]
    (hL : Even L) (Q Qminus : Finset (Vertex L)) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (u : Vertex L) (σ : Vertex L → Bool) :
    torusSignedIsingPartition hL false Q Qminus r σ ≤
      16 * torusSignedIsingPartition hL false Q Qminus r (raiseOne u σ) := by
  let uo := fun x => (torusOddDiagonal hL x).1
  let vo := fun x => (torusOddDiagonal hL x).2
  let a := torusSignedCoupling false Q Qminus r σ
  let d := torusSignedCoupling false Q Qminus r (raiseOne u σ)
  have ha0 : 0 ≤ a := (torusSignedCoupling_mem_Icc false Q Qminus r ⟨hr, hr1⟩ σ).1
  have ha1 : a ≤ 1 := (torusSignedCoupling_mem_Icc false Q Qminus r ⟨hr, hr1⟩ σ).2
  have hd0 : 0 ≤ d :=
    (torusSignedCoupling_mem_Icc false Q Qminus r ⟨hr, hr1⟩ (raiseOne u σ)).1
  have hd1 : d ≤ 1 :=
    (torusSignedCoupling_mem_Icc false Q Qminus r ⟨hr, hr1⟩ (raiseOne u σ)).2
  have hout : ∀ q ∉ incidentSquareIndices u, a q = d q := by
    intro q hq
    exact (torusSignedCoupling_raiseOne_apply_of_notMem_incident false Q Qminus r σ hq).symm
  have hchange : ∀ q ∈ incidentSquareIndices u, d q = 0 ∨ a q ≤ d q := by
    intro q _hq
    exact torusSignedCoupling_false_raiseOne_changes Q Qminus hr u σ q
  have hmain := isingPartition_le_two_pow_card_mul_of_changes uo vo
    ha0 ha1 hd0 hd1 (incidentSquareIndices u) hout hchange
  have hcard : (2 : ℝ) ^ (incidentSquareIndices u).card *
        isingPartition uo vo d ≤ 16 * isingPartition uo vo d := by
    have hp : (2 : ℝ) ^ (incidentSquareIndices u).card ≤ (2 : ℝ) ^ 4 := by
      exact pow_le_pow_right₀ (by norm_num) (incidentSquareIndices_card_le u)
    have hpos : 0 ≤ isingPartition uo vo d := (isingPartition_pos uo vo hd0).le
    norm_num at hp ⊢
    exact mul_le_mul_of_nonneg_right hp hpos
  exact hmain.trans hcard

/-- The positive signed partition function increases after raising spins. -/
lemma torusSignedIsingPartition_true_le_raiseOne {L : ℕ} [NeZero L]
    (hL : Even L) (Q Qplus : Finset (Vertex L)) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (u : Vertex L) (σ : Vertex L → Bool) :
    torusSignedIsingPartition hL true Q Qplus r σ ≤
      torusSignedIsingPartition hL true Q Qplus r (raiseOne u σ) := by
  let uo := fun x => (torusOddDiagonal hL x).1
  let vo := fun x => (torusOddDiagonal hL x).2
  have ha0 : 0 ≤ torusSignedCoupling true Q Qplus r σ :=
    (torusSignedCoupling_mem_Icc true Q Qplus r ⟨hr, hr1⟩ σ).1
  have hmono : torusSignedCoupling true Q Qplus r σ ≤
      torusSignedCoupling true Q Qplus r (raiseOne u σ) :=
    torusPlusCoupling_monotone Q Qplus hr (raiseOne_ge u σ)
  exact isingPartition_le_of_le uo vo ha0 hmono

/-- One-step all-plus finite energy on the actual factorized even-spin weight. -/
theorem torusFactorizedEvenSpinWeight_le_mul_raiseOne {L : ℕ} [NeZero L]
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c) (R Q Qplus Qminus : Finset (Vertex L))
    (ξ σ : Vertex L → Bool) {u : Vertex L} (hu : u ∉ R) :
    torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ σ ≤
      (16 * c ^ 4) * torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ
        (raiseOne u σ) := by
  classical
  by_cases hfix : ∀ x ∈ R, σ x = ξ x
  · have hfixR : ∀ x ∈ R, raiseOne u σ x = ξ x := by
      intro x hx
      have hxu : x ≠ u := by
        intro hxu
        subst x
        exact hu hx
      rw [raiseOne_apply_of_ne hxu]
      exact hfix x hx
    simp only [torusFactorizedEvenSpinWeight, if_pos hfix, if_pos hfixR]
    have hA : c ^ (spinEvenAgreements σ).card ≤
        c ^ 4 * c ^ (spinEvenAgreements (raiseOne u σ)).card := by
      calc
        c ^ (spinEvenAgreements σ).card ≤
            c ^ ((spinEvenAgreements (raiseOne u σ)).card + 4) :=
          pow_le_pow_right₀ hc (card_spinEvenAgreements_raiseOne_le_add_four u σ)
        _ = c ^ 4 * c ^ (spinEvenAgreements (raiseOne u σ)).card := by
          rw [pow_add]
          ring
    have hr : (0 : ℝ) ≤ c⁻¹ := inv_nonneg.mpr (zero_le_one.trans hc)
    have hr1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
    have hP := torusSignedIsingPartition_true_le_raiseOne hL Q Qplus hr hr1 u σ
    have hM := torusSignedIsingPartition_false_le_sixteen_mul_raiseOne
      hL Q Qminus hr hr1 u σ
    have hP0 : 0 ≤ torusSignedIsingPartition hL true Q Qplus c⁻¹ (raiseOne u σ) :=
      (isingPartition_pos _ _ (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹
        ⟨hr, hr1⟩ (raiseOne u σ)).1).le
    have hM0 : 0 ≤ torusSignedIsingPartition hL false Q Qminus c⁻¹ σ :=
      (isingPartition_pos _ _ (torusSignedCoupling_mem_Icc false Q Qminus c⁻¹
        ⟨hr, hr1⟩ σ).1).le
    have hprod : torusSignedIsingPartition hL true Q Qplus c⁻¹ σ *
          torusSignedIsingPartition hL false Q Qminus c⁻¹ σ ≤
        torusSignedIsingPartition hL true Q Qplus c⁻¹ (raiseOne u σ) *
          (16 * torusSignedIsingPartition hL false Q Qminus c⁻¹ (raiseOne u σ)) := by
      exact mul_le_mul hP hM hM0 (by positivity)
    have hAp0 : 0 ≤ c ^ 4 * c ^ (spinEvenAgreements (raiseOne u σ)).card := by
      positivity
    have hleft0 : 0 ≤ torusSignedIsingPartition hL true Q Qplus c⁻¹ σ *
        torusSignedIsingPartition hL false Q Qminus c⁻¹ σ :=
      mul_nonneg (isingPartition_pos _ _ (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹
        ⟨hr, hr1⟩ σ).1).le hM0
    calc
      c ^ (spinEvenAgreements σ).card * torusSignedIsingPartition hL true Q Qplus c⁻¹ σ *
          torusSignedIsingPartition hL false Q Qminus c⁻¹ σ ≤
        (c ^ 4 * c ^ (spinEvenAgreements (raiseOne u σ)).card) *
          (torusSignedIsingPartition hL true Q Qplus c⁻¹ σ *
            torusSignedIsingPartition hL false Q Qminus c⁻¹ σ) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hA hleft0
      _ ≤ (c ^ 4 * c ^ (spinEvenAgreements (raiseOne u σ)).card) *
          (torusSignedIsingPartition hL true Q Qplus c⁻¹ (raiseOne u σ) *
            (16 * torusSignedIsingPartition hL false Q Qminus c⁻¹ (raiseOne u σ))) :=
          mul_le_mul_of_nonneg_left hprod hAp0
      _ = (16 * c ^ 4) * (c ^ (spinEvenAgreements (raiseOne u σ)).card *
          torusSignedIsingPartition hL true Q Qplus c⁻¹ (raiseOne u σ) *
            torusSignedIsingPartition hL false Q Qminus c⁻¹ (raiseOne u σ)) := by ring
  · have hfixR : ¬∀ x ∈ R, raiseOne u σ x = ξ x := by
      intro h
      apply hfix
      intro x hx
      have hxu : x ≠ u := by
        intro hxu
        subst x
        exact hu hx
      have hval := h x hx
      rw [raiseOne_apply_of_ne hxu] at hval
      exact hval
    unfold torusFactorizedEvenSpinWeight
    rw [if_neg hfix, if_neg hfixR]
    simp

/-- The same comparison on the actual complete signed-edge fibre. -/
theorem fibreMass_torusSignedJointWeight_le_mul_raiseOne {L : ℕ} [NeZero L]
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c) (R Q Qplus Qminus : Finset (Vertex L))
    (ξ σ : Vertex L → Bool) {u : Vertex L} (hu : u ∉ R) :
    fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ ≤
      (16 * c ^ 4) * fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ)
        (raiseOne u σ) := by
  simpa only [fibreMass_torusSignedJointWeight] using
    torusFactorizedEvenSpinWeight_le_mul_raiseOne hL hc R Q Qplus Qminus ξ σ hu

/-- Set every spin in a finite set positive, retaining all other spins. -/
def raiseSet {L : ℕ} (S : Finset (Vertex L)) (σ : Vertex L → Bool) : Vertex L → Bool :=
  fun x => if x ∈ S then true else σ x

@[simp] lemma raiseSet_empty {L : ℕ} (σ : Vertex L → Bool) : raiseSet ∅ σ = σ := by
  funext x
  simp [raiseSet]

lemma raiseSet_insert {L : ℕ} (S : Finset (Vertex L)) (u : Vertex L)
    (σ : Vertex L → Bool) :
    raiseSet (insert u S) σ = raiseOne u (raiseSet S σ) := by
  classical
  funext x
  by_cases hx : x = u
  · subst x
    simp [raiseSet, raiseOne]
  · by_cases hxS : x ∈ S
    · simp [raiseSet, raiseOne, hx, hxS]
    · simp [raiseSet, raiseOne, hx, hxS]

lemma raiseSet_singleton {L : ℕ} (u : Vertex L) (σ : Vertex L → Bool) :
    raiseSet {u} σ = raiseOne u σ := by
  rw [show ({u} : Finset (Vertex L)) = insert u ∅ from rfl, raiseSet_insert, raiseSet_empty]

lemma raiseSet_mem_positiveSet {L : ℕ} (S : Finset (Vertex L)) (σ : Vertex L → Bool) :
    ∀ x ∈ S, raiseSet S σ x = true := by
  intro x hx
  simp [raiseSet, hx]

lemma raiseSet_idempotent {L : ℕ} (S : Finset (Vertex L)) (σ : Vertex L → Bool) :
    raiseSet S (raiseSet S σ) = raiseSet S σ := by
  classical
  funext x
  by_cases hx : x ∈ S <;> simp [raiseSet, hx]

lemma fibreMass_le_mul_raiseSet {L : ℕ} [NeZero L]
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c) (R Q Qplus Qminus : Finset (Vertex L))
    (ξ σ : Vertex L → Bool) (S : Finset (Vertex L)) (hSR : ∀ x ∈ S, x ∉ R) :
    fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ ≤
      (16 * c ^ 4) ^ S.card * fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ)
        (raiseSet S σ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u S huS ih =>
      have huR : u ∉ R := hSR u (Finset.mem_insert_self _ _)
      have hSR' : ∀ x ∈ S, x ∉ R := by
        intro x hx
        exact hSR x (Finset.mem_insert_of_mem hx)
      have hstep := fibreMass_torusSignedJointWeight_le_mul_raiseOne
        hL hc R Q Qplus Qminus ξ (raiseSet S σ) huR
      have hind := ih hSR'
      have hfactor : 0 ≤ (16 * c ^ 4 : ℝ) := by positivity
      calc
        fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ ≤
            (16 * c ^ 4) ^ S.card * fibreMass
              (torusSignedJointWeight hL c R Q Qplus Qminus ξ) (raiseSet S σ) := hind
        _ ≤ (16 * c ^ 4) ^ S.card * ((16 * c ^ 4) * fibreMass
              (torusSignedJointWeight hL c R Q Qplus Qminus ξ)
                (raiseOne u (raiseSet S σ))) := by
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (16 * c ^ 4) ^ (insert u S).card * fibreMass
              (torusSignedJointWeight hL c R Q Qplus Qminus ξ)
                (raiseSet (insert u S) σ) := by
          rw [raiseSet_insert, Finset.card_insert_of_notMem huS, pow_succ]
          ring

/-- The spins on a finite set are all positive. -/
def positiveSetEvent {α : Type*} (S : Finset α) : Set (α → Bool) :=
  {σ | ∀ x ∈ S, σ x = true}

/-- A weighted event bound from any comparison with the raised fields. -/
theorem total_le_mul_positiveSet_of_raiseSet {α : Type*} [Fintype α] [DecidableEq α]
    (raise : (Finset α → (α → Bool) → α → Bool))
    (hmem : ∀ S σ x, x ∈ S → raise S σ x = true)
    (hout : ∀ S σ x, x ∉ S → raise S σ x = σ x)
    {A : (α → Bool) → ℝ} (hA : 0 ≤ A) {C : ℝ} (hC : 0 ≤ C)
    (S : Finset α) (hcomp : ∀ σ, A σ ≤ C * A (raise S σ)) :
    (∑ σ, A σ) ≤ C * (2 : ℝ) ^ S.card *
      ∑ σ, (positiveSetEvent S).indicator A σ := by
  classical
  have hfirst : (∑ σ, A σ) ≤ C * ∑ σ, A (raise S σ) := by
    calc
      (∑ σ, A σ) ≤ ∑ σ, C * A (raise S σ) :=
        Finset.sum_le_sum fun σ _ => hcomp σ
      _ = C * ∑ σ, A (raise S σ) := by rw [Finset.mul_sum]
  have hcard (j : α → Bool) :
      Fintype.card {σ : α → Bool // raise S σ = j} ≤ 2 ^ S.card := by
    let F : {σ : α → Bool // raise S σ = j} → (S → Bool) :=
      fun σ x => σ.1 x.1
    have hF : Function.Injective F := by
      intro σ τ hστ
      apply Subtype.ext
      funext x
      by_cases hx : x ∈ S
      · exact congrFun hστ ⟨x, hx⟩
      · have hσ := congrFun σ.2 x
        have hτ := congrFun τ.2 x
        have hσx : σ.1 x = j x := by
          rw [hout S σ.1 x hx] at hσ
          exact hσ
        have hτx : τ.1 x = j x := by
          rw [hout S τ.1 x hx] at hτ
          exact hτ
        exact hσx.trans hτx.symm
    calc
      Fintype.card {σ : α → Bool // raise S σ = j} ≤ Fintype.card (S → Bool) :=
        Fintype.card_le_of_injective F hF
      _ = 2 ^ S.card := by simp
  have hsecond : (∑ σ, A (raise S σ)) ≤ (2 : ℝ) ^ S.card *
      ∑ σ, (positiveSetEvent S).indicator A σ := by
    rw [← Fintype.sum_fiberwise (raise S) (fun σ => A (raise S σ))]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _hj
    have hconst (σ : {σ : α → Bool // raise S σ = j}) : A (raise S σ.1) = A j := by
      rw [σ.2]
    simp_rw [hconst]
    rw [Finset.sum_const, nsmul_eq_mul]
    by_cases hj : j ∈ positiveSetEvent S
    · rw [Set.indicator_of_mem hj]
      have hc : ((Fintype.card {σ : α → Bool // raise S σ = j} : ℕ) : ℝ) ≤
          (2 : ℝ) ^ S.card := by
        exact_mod_cast hcard j
      exact mul_le_mul_of_nonneg_right hc (hA j)
    · rw [Set.indicator_of_notMem hj, mul_zero]
      have hempty : IsEmpty {σ : α → Bool // raise S σ = j} := by
        apply isEmpty_iff.mpr
        intro σ
        apply hj
        rw [← σ.2]
        intro x hx
        exact hmem S σ.1 x hx
      let _ := hempty
      simp
  calc
    (∑ σ, A σ) ≤ C * ∑ σ, A (raise S σ) := hfirst
    _ ≤ C * ((2 : ℝ) ^ S.card * ∑ σ, (positiveSetEvent S).indicator A σ) :=
      mul_le_mul_of_nonneg_left hsecond hC
    _ = C * (2 : ℝ) ^ S.card * ∑ σ, (positiveSetEvent S).indicator A σ := by ring

/-- Raising only even-face coordinates preserves the canonical projected
representative (whose odd-face dummy coordinates are fixed to `true`). -/
lemma evenSpinRepresentative_raiseSet {L : ℕ} [NeZero L]
    {S : Finset (Vertex L)} (hS : ∀ x ∈ S, EvenFace (vertexRep L x))
    {σ : Vertex L → Bool} (hσ : evenSpinRepresentative σ = σ) :
    evenSpinRepresentative (raiseSet S σ) = raiseSet S σ := by
  classical
  funext x
  by_cases hx : EvenFace (vertexRep L x)
  · simp [evenSpinRepresentative, hx]
  · have hxS : x ∉ S := by
      intro hm
      exact hx (hS x hm)
    have htrue : σ x = true := by
      have h := congrFun hσ x
      simpa [evenSpinRepresentative, hx] using h
    simp [evenSpinRepresentative, hx, raiseSet, hxS, htrue]

lemma fibreMass_projected_le_mul_raiseSet {L : ℕ} [NeZero L]
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (S : Finset (Vertex L)) (hSR : ∀ x ∈ S, x ∉ R.spinSupport)
    (hSE : ∀ x ∈ S, EvenFace (vertexRep L x)) (σ : Vertex L → Bool) :
    fibreMass (projectedTorusSignedJointWeight hL (c : ℝ) R) σ ≤
      (16 * (c : ℝ) ^ 4) ^ S.card *
        fibreMass (projectedTorusSignedJointWeight hL (c : ℝ) R) (raiseSet S σ) := by
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  rw [fibreMass_projectedTorusSignedJointWeight,
    fibreMass_projectedTorusSignedJointWeight]
  by_cases hσ : evenSpinRepresentative σ = σ
  · rw [if_pos hσ, if_pos (evenSpinRepresentative_raiseSet hSE hσ)]
    exact fibreMass_le_mul_raiseSet hL hc' R.spinSupport R.edgeSupport
      R.positiveEdges R.negativeEdges R.spinValue σ S hSR
  · rw [if_neg hσ]
    by_cases hhigh : evenSpinRepresentative (raiseSet S σ) = raiseSet S σ
    · rw [if_pos hhigh]
      exact mul_nonneg (by positivity)
        (fibreMass_nonneg (torusSignedJointWeight_nonneg hL hc' R.spinSupport
          R.edgeSupport R.positiveEdges R.negativeEdges R.spinValue) _)
    · simp [hhigh]

/-- Positive spins on a finite set, lifted to the signed-state carrier. -/
def signedPositiveSetEvent {L : ℕ} (S : Finset (Vertex L)) :
    Set (TorusSignedState L) := {z | z.1 ∈ positiveSetEvent S}

lemma totalMoment_fibre_positiveSetEvent {L : ℕ} [NeZero L]
    (w : TorusSignedState L → ℝ) (S : Finset (Vertex L)) :
    totalMoment w ((signedPositiveSetEvent S).indicator 1) =
      ∑ σ, (positiveSetEvent S).indicator (fun σ => fibreMass w σ) σ := by
  classical
  rw [totalMoment, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _hσ
  by_cases hσ : σ ∈ positiveSetEvent S
  · have hlift : ∀ z : (Vertex L → Bool) × OrderDual (Vertex L → Bool),
        (σ, z) ∈ signedPositiveSetEvent S := by
      intro z
      exact hσ
    rw [Set.indicator_of_mem hσ]
    calc
      (∑ z : (Vertex L → Bool) × OrderDual (Vertex L → Bool),
          w (σ, z) * (signedPositiveSetEvent S).indicator 1 (σ, z)) =
          ∑ z : (Vertex L → Bool) × OrderDual (Vertex L → Bool), w (σ, z) := by
        apply Finset.sum_congr rfl
        intro z _hz
        rw [Set.indicator_of_mem (hlift z)]
        simp only [Pi.one_apply, mul_one]
      _ = fibreMass w σ := by simp [fibreMass, fibreMoment]
  · have hlift : ∀ z : (Vertex L → Bool) × OrderDual (Vertex L → Bool),
        (σ, z) ∉ signedPositiveSetEvent S := by
      intro z
      exact hσ
    rw [Set.indicator_of_notMem hσ]
    calc
      (∑ z : (Vertex L → Bool) × OrderDual (Vertex L → Bool),
          w (σ, z) * (signedPositiveSetEvent S).indicator 1 (σ, z)) = 0 := by
        apply Finset.sum_eq_zero
        intro z _hz
        rw [Set.indicator_of_notMem (hlift z), mul_zero]

/-- The exact unnormalized all-plus moment, before division by the actual
positive projected total mass. -/
theorem totalMass_le_mul_positiveSetMoment {L : ℕ} [NeZero L]
    (hL : Even L) {c : ℝ≥0} (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (S : Finset (Vertex L)) (hSR : ∀ x ∈ S, x ∉ R.spinSupport)
    (hSE : ∀ x ∈ S, EvenFace (vertexRep L x)) :
    totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) ≤
      (32 * (c : ℝ) ^ 4) ^ S.card *
        totalMoment (projectedTorusSignedJointWeight hL (c : ℝ) R)
          ((signedPositiveSetEvent S).indicator 1) := by
  classical
  let W := projectedTorusSignedJointWeight hL (c : ℝ) R
  let A : (Vertex L → Bool) → ℝ := fun σ => fibreMass W σ
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hA : 0 ≤ A := fun σ =>
    fibreMass_nonneg (projectedTorusSignedJointWeight_nonneg hL hc' R) σ
  have hcomp (σ : Vertex L → Bool) : A σ ≤ (16 * (c : ℝ) ^ 4) ^ S.card *
      A (raiseSet S σ) := fibreMass_projected_le_mul_raiseSet hL hc R S hSR hSE σ
  have hmain := total_le_mul_positiveSet_of_raiseSet raiseSet
    (fun S σ x hx => raiseSet_mem_positiveSet S σ x hx)
    (fun S σ x hx => by simp [raiseSet, hx])
    hA (by positivity : (0 : ℝ) ≤ (16 * (c : ℝ) ^ 4) ^ S.card) S hcomp
  have htotal : totalMass W ≤ ((32 * (c : ℝ) ^ 4) ^ S.card) *
      ∑ σ, (positiveSetEvent S).indicator A σ := by
    rw [show (32 * (c : ℝ) ^ 4) ^ S.card =
      (16 * (c : ℝ) ^ 4) ^ S.card * (2 : ℝ) ^ S.card by
        rw [← mul_pow]
        ring]
    exact hmain
  rw [totalMoment_fibre_positiveSetEvent]
  exact htotal

/-- **Uniform normalized all-plus lower bound on the actual reveal-conditioned
projected E8 law.**  The left side is strictly positive for every `c ≥ 1`.
The denominator in the probability is the genuine positive projected mass. -/
theorem inv_mul_le_normalizedProjected_measureReal_positiveSetEvent {L : ℕ} [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (S : Finset (Vertex L)) (hSR : ∀ x ∈ S, x ∉ R.spinSupport)
    (hSE : ∀ x ∈ S, EvenFace (vertexRep L x)) :
    ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ ≤
      (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
        (signedPositiveSetEvent S) := by
  let W := projectedTorusSignedJointWeight hL (c : ℝ) R
  have htotal : 0 < totalMass W := totalMass_projectedTorusSignedJointWeight_pos L hL c hc R h
  have hK : 0 < (32 * (c : ℝ) ^ 4) ^ S.card := by positivity
  have hmain := totalMass_le_mul_positiveSetMoment hL hc R S hSR hSE
  rw [normalizedProjected_measureReal_eq_totalMoment hL c hc R h]
  rw [← one_div ((32 * (c : ℝ) ^ 4) ^ S.card)]
  rw [div_le_div_iff₀ hK htotal]
  simpa only [one_mul, mul_comm] using hmain

/-- The all-plus probability is strictly positive whenever the reveal itself
meets the actual spin-law support. -/
theorem normalizedProjected_positiveSetEvent_pos {L : ℕ} [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (S : Finset (Vertex L)) (hSR : ∀ x ∈ S, x ∉ R.spinSupport)
    (hSE : ∀ x ∈ S, EvenFace (vertexRep L x)) :
    0 < (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
      (signedPositiveSetEvent S) := by
  have hc0 : 0 < (c : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hc)
  have hpos : 0 < ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ := by positivity
  exact hpos.trans_le (inv_mul_le_normalizedProjected_measureReal_positiveSetEvent
    hL c hc R h S hSR hSE)

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise
