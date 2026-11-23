import SquareIce.Components.AgreementComponents

/-!
# Finite component potentials and exact spin flips

For a bounded actual complementary component this file constructs its finitely
supported primitive, proves `χ z = 1 (mod 2)` exactly on the component, and
uses that primitive to reverse precisely the component's opposite spins.
-/

open Classical
namespace SquareIce

/-- The finitely supported primitive of an actual component's boundary form,
normalized to vanish at the explicit exterior anchor. -/
noncomputable def componentPotential (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) (z : ℤ × ℤ) : ℤ :=
  oneFormPotential (componentForm 1 (evenSpin h) (complementComponent h seed)) z -
    oneFormPotential (componentForm 1 (evenSpin h) (complementComponent h seed))
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor

lemma componentPotential_gradient (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) :
    HasGradient (componentPotential h seed hC)
      (componentForm 1 (evenSpin h) (complementComponent h seed)) := by
  intro u v huv
  have hg := oneFormPotential_gradient (closed_complementComponentForm h seed)
    (componentForm_skew 1 (evenSpin h) (complementComponent h seed)) huv
  dsimp only [componentPotential]
  linarith

lemma componentPotential_anchor (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) :
    componentPotential h seed hC
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor = 0 := by
  simp [componentPotential]

lemma componentPotential_support (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) :
    Function.support (componentPotential h seed hC) ⊆
      ((exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).excluded :
        Set (ℤ × ℤ)) := by
  intro z hz
  by_contra hzn
  have hp := eq_of_zeroConnected (componentPotential_gradient h seed hC)
    ((exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).path z hzn)
  rw [componentPotential_anchor h seed hC] at hp
  exact hz hp

lemma componentPotential_finite (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) :
    (Function.support (componentPotential h seed hC)).Finite := by
  exact (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).excluded.finite_toSet.subset
    (componentPotential_support h seed hC)

private lemma cast_sign_zmod_two {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (s : ZMod 2) = 1 := by
  rcases hs with rfl | rfl
  · rfl
  · decide

/-- An edge parity identity for any primitive of a component boundary form. -/
private lemma componentPotential_edge_cast {h χ : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    (hseed : OddFace seed) (hχ : HasGradient χ
      (componentForm 1 (evenSpin h) (complementComponent h seed)))
    {u v : ℤ × ℤ} (huv : Adjacent u v) :
    (χ v : ZMod 2) + (if v ∈ complementComponent h seed then 1 else 0) =
      (χ u : ZMod 2) + (if u ∈ complementComponent h seed then 1 else 0) := by
  have he := congrArg (fun n : ℤ => (n : ZMod 2)) (hχ huv)
  push_cast at he
  rcases evenFace_or_oddFace u with hu | hu
  · have hv := oddFace_of_even_adjacent huv hu
    have huC : u ∉ complementComponent h seed := fun hc =>
      not_evenFace_of_oddFace (oddFace_of_mem_complementComponent hseed hc) hu
    have hσ := cast_sign_zmod_two (evenSpin_eq_or h u)
    by_cases hvC : v ∈ complementComponent h seed
    · simp [componentForm, hu, huC, hvC, hσ] at he ⊢
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have he' : (χ v : ZMod 2) = (χ u : ZMod 2) + 1 := by
        have hh := sub_eq_iff_eq_add.mp he
        simpa only [add_comm] using hh
      calc
        (χ v : ZMod 2) + 1 = ((χ u : ZMod 2) + 1) + 1 := by rw [he']
        _ = (χ u : ZMod 2) + (1 + 1) := by rw [add_assoc]
        _ = (χ u : ZMod 2) + 0 := by rw [h11]
        _ = (χ u : ZMod 2) := add_zero _
    · simp [componentForm, hu, huC, hvC, hσ] at he ⊢
      linear_combination he <;> decide
  · have hv := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    have hu' : ¬ EvenFace u := not_evenFace_of_oddFace hu
    have hvC : v ∉ complementComponent h seed := fun hc =>
      not_evenFace_of_oddFace (oddFace_of_mem_complementComponent hseed hc) hv
    have hσ := cast_sign_zmod_two (evenSpin_eq_or h v)
    by_cases huC : u ∈ complementComponent h seed
    · simp [componentForm, hu', hv, huC, hvC, hσ] at he ⊢
      linear_combination he <;> decide
    · simp [componentForm, hu', hv, huC, hvC, hσ] at he ⊢
      linear_combination he <;> decide

private lemma componentPotential_path_cast {h χ : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    (hseed : OddFace seed) (hχ : HasGradient χ
      (componentForm 1 (evenSpin h) (complementComponent h seed)))
    {u v : ℤ × ℤ} (huv : Relation.ReflTransGen Adjacent u v) :
    (χ v : ZMod 2) + (if v ∈ complementComponent h seed then 1 else 0) =
      (χ u : ZMod 2) + (if u ∈ complementComponent h seed then 1 else 0) := by
  induction huv with
  | refl => rfl
  | @tail w z hzw hstep ih =>
      exact (componentPotential_edge_cast hseed hχ hstep).trans ih

private lemma facePath_int_map (f : ℤ → ℤ × ℤ)
    (hf : ∀ n, Adjacent (f n) (f (n + 1))) (m n : ℤ) :
    Relation.ReflTransGen Adjacent (f m) (f (m + n)) := by
  induction n using Int.induction_on with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ n ih =>
      have hs := hf (m + (n : ℤ))
      rw [show m + (n : ℤ) + 1 = m + ((n : ℤ) + 1) by omega] at hs
      exact ih.tail hs
  | pred n ih =>
      have hs := adjacent_symm (hf (m + (-(n : ℤ) - 1)))
      rw [show m + (-(n : ℤ) - 1) + 1 = m + (-(n : ℤ)) by omega] at hs
      exact ih.tail hs

private lemma facePath_to_exteriorAnchor (R : ℕ) (z : ℤ × ℤ) :
    Relation.ReflTransGen Adjacent z (exteriorAnchor R) := by
  have hv := facePath_int_map (fun k : ℤ => (z.1, k))
    (fun k => Or.inr (Or.inr (Or.inl (by ext <;> simp)))) z.2
    ((exteriorAnchor R).2 - z.2)
  rw [show z.2 + ((exteriorAnchor R).2 - z.2) = (exteriorAnchor R).2 by omega] at hv
  have hh := facePath_int_map (fun k : ℤ => (k, (exteriorAnchor R).2))
    (fun k => Or.inl (by ext <;> simp)) z.1 ((exteriorAnchor R).1 - z.1)
  rw [show z.1 + ((exteriorAnchor R).1 - z.1) = (exteriorAnchor R).1 by omega] at hh
  exact (show Relation.ReflTransGen Adjacent z (z.1, (exteriorAnchor R).2) from hv).trans hh

/-- The parity of the bounded component potential is exactly the component
indicator.  No values or support of `χ` are assumed in place of this theorem. -/
theorem componentPotential_cast (h : ℤ × ℤ → ℤ) {seed : ℤ × ℤ}
    (hseed : OddFace seed) (hC : (complementComponent h seed).Finite) (z : ℤ × ℤ) :
    (componentPotential h seed hC z : ZMod 2) =
      if z ∈ complementComponent h seed then 1 else 0 := by
  let R := finiteCoordinateBound hC
  have hp := componentPotential_path_cast hseed (componentPotential_gradient h seed hC)
    (facePath_to_exteriorAnchor R z)
  have hzero := componentPotential_anchor h seed hC
  have hzero' : componentPotential h seed hC (exteriorAnchor R) = 0 := hzero
  have hout : OutsideBox R (exteriorAnchor R) := Or.inl (exteriorAnchor_first R)
  have haC : exteriorAnchor R ∉ complementComponent h seed :=
    not_mem_of_outside_of_contained (containedInBox_finiteCoordinateBound hC) hout
  change (componentPotential h seed hC (exteriorAnchor R) : ZMod 2) +
      (if exteriorAnchor R ∈ complementComponent h seed then 1 else 0) =
    (componentPotential h seed hC z : ZMod 2) +
      (if z ∈ complementComponent h seed then 1 else 0) at hp
  rw [hzero'] at hp
  simp only [if_neg haC, Int.cast_zero, add_zero, zero_add] at hp
  by_cases hz : z ∈ complementComponent h seed
  · simp only [if_pos hz] at hp ⊢
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hh := congrArg (fun t : ZMod 2 => t + 1) hp.symm
    simpa only [add_assoc, h11, add_zero, zero_add] using hh
  · simpa only [if_neg hz, add_zero] using hp.symm

lemma even_componentPotential_of_not_mem (h : ℤ × ℤ → ℤ) {seed z : ℤ × ℤ}
    (hseed : OddFace seed) (hC : (complementComponent h seed).Finite)
    (hz : z ∉ complementComponent h seed) : Even (componentPotential h seed hC z) := by
  have hc := componentPotential_cast h hseed hC z
  rw [if_neg hz] at hc
  have hd : (2 : ℤ) ∣ componentPotential h seed hC z := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (componentPotential h seed hC z) 2).mp hc
    norm_num at hh ⊢
    exact hh
  obtain ⟨k, hk⟩ := hd
  exact ⟨k, by omega⟩

lemma odd_componentPotential_of_mem (h : ℤ × ℤ → ℤ) {seed z : ℤ × ℤ}
    (hseed : OddFace seed) (hC : (complementComponent h seed).Finite)
    (hz : z ∈ complementComponent h seed) : Odd (componentPotential h seed hC z) := by
  rw [← Int.not_even_iff_odd]
  intro he
  obtain ⟨k, hk⟩ := he
  have hc := componentPotential_cast h hseed hC z
  rw [if_pos hz] at hc
  have hz0 : (componentPotential h seed hC z : ZMod 2) = 0 := by
    rw [show componentPotential h seed hC z = 2 * k by omega]
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide]
    simp
  rw [hz0] at hc
  exact (show (0 : ZMod 2) ≠ 1 by decide) hc

/-- The normalized height obtained by reversing the designated component. -/
noncomputable def componentFlip (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) (z : ℤ × ℤ) : ℤ :=
  h z - 2 * oddSpin h seed *
    (componentPotential h seed hC z - componentPotential h seed hC 0)

lemma componentFlip_zero (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) (h0 : h 0 = 0) :
    componentFlip h seed hC 0 = 0 := by
  simp [componentFlip, h0]

lemma componentFlip_step_even {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed u v : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) (huv : Adjacent u v)
    (hu : EvenFace u) :
    componentFlip h seed hC v - componentFlip h seed hC u =
      if v ∈ complementComponent h seed then -(h v - h u) else h v - h u := by
  have hg := componentPotential_gradient h seed hC huv
  by_cases hv : v ∈ complementComponent h seed
  · rw [if_pos hv]
    rw [componentForm_even_mem 1 _ hu hv] at hg
    have ht := oddSpin_eq_on_complementComponent h0 hh hv
    have hs := spin_height h0 hh huv hu
    rw [ht] at hs
    simp only [one_mul] at hg
    dsimp only [componentFlip]
    linear_combination (-2 * oddSpin h seed) * hg + 2 * hs
  · rw [if_neg hv]
    rw [componentForm_even_not_mem 1 _ hu hv] at hg
    dsimp only [componentFlip]
    linear_combination (-2 * oddSpin h seed) * hg

lemma componentFlip_oneLipschitz {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) :
    OneLipschitz (componentFlip h seed hC) := by
  intro u v huv
  rcases evenFace_or_oddFace u with hu | hu
  · have hs := componentFlip_step_even h0 hh hseed hC huv hu
    have hold := hh u v huv
    by_cases hv : v ∈ complementComponent h seed
    · rw [abs_sub_comm, hs, if_pos hv, abs_neg, ← abs_sub_comm]
      exact hold
    · rw [abs_sub_comm, hs, if_neg hv, ← abs_sub_comm]
      exact hold
  · have hv := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    have hs := componentFlip_step_even h0 hh hseed hC (adjacent_symm huv) hv
    have hold := hh u v huv
    by_cases huC : u ∈ complementComponent h seed
    · rw [hs, if_pos huC, abs_neg]
      simpa only [abs_sub_comm] using hold
    · rw [hs, if_neg huC]
      simpa only [abs_sub_comm] using hold

lemma signPow_eq_of_even_sub {a b : ℤ} (hab : Even (a - b)) :
    signPow a = signPow b := by
  rcases Int.even_or_odd a with ha | ha
  · have hb : Even b := by
      obtain ⟨k, hk⟩ := ha
      obtain ⟨l, hl⟩ := hab
      exact ⟨k - l, by omega⟩
    rw [signPow_of_even ha, signPow_of_even hb]
  · have hb : Odd b := by
      obtain ⟨k, hk⟩ := ha
      obtain ⟨l, hl⟩ := hab
      exact ⟨k - l, by omega⟩
    rw [signPow_of_odd ha, signPow_of_odd hb]

lemma signPow_neg_of_odd_sub {a b : ℤ} (hab : Odd (a - b)) :
    signPow a = -signPow b := by
  rcases Int.even_or_odd a with ha | ha
  · have hb : Odd b := by
      obtain ⟨k, hk⟩ := ha
      obtain ⟨l, hl⟩ := hab
      exact ⟨k - l - 1, by omega⟩
    rw [signPow_of_even ha, signPow_of_odd hb]
    norm_num
  · have hb : Even b := by
      obtain ⟨k, hk⟩ := ha
      obtain ⟨l, hl⟩ := hab
      exact ⟨k - l, by omega⟩
    rw [signPow_of_odd ha, signPow_of_even hb]

private lemma evenSpin_eq_of_add_four_mul {h h' : ℤ × ℤ → ℤ} {u : ℤ × ℤ}
    (k : ℤ) (hd : h' u = h u + 4 * k) :
    evenSpin h' u = evenSpin h u := by
  apply signPow_eq_of_even_sub
  exact ⟨k, by omega⟩

private lemma oddSpin_eq_of_add_four_mul {h h' : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (k : ℤ) (hd : h' v = h v + 4 * k) :
    oddSpin h' v = oddSpin h v := by
  apply signPow_eq_of_even_sub
  exact ⟨k, by omega⟩

private lemma oddSpin_neg_of_add_two_mul_odd {h h' : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {l : ℤ} (hl : Odd l) (hd : h' v = h v + 2 * l) :
    oddSpin h' v = -oddSpin h v := by
  apply signPow_neg_of_odd_sub
  have hq : (h' v - 1) / 2 - (h v - 1) / 2 = l := by omega
  rw [hq]
  exact hl

private lemma zero_not_mem_complementComponent {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    (hseed : OddFace seed) : (0 : ℤ × ℤ) ∉ complementComponent h seed := by
  intro hc
  have ho := oddFace_of_mem_complementComponent hseed hc
  exact not_evenFace_of_oddFace ho (by simp [EvenFace])

lemma evenSpin_componentFlip {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed u : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) (hu : EvenFace u) :
    evenSpin (componentFlip h seed hC) u = evenSpin h u := by
  have huC : u ∉ complementComponent h seed := fun hc =>
    not_evenFace_of_oddFace (oddFace_of_mem_complementComponent hseed hc) hu
  have hd : Even (componentPotential h seed hC u - componentPotential h seed hC 0) := by
    obtain ⟨k, hk⟩ := even_componentPotential_of_not_mem h hseed hC huC
    obtain ⟨l, hl⟩ := even_componentPotential_of_not_mem h hseed hC
      (zero_not_mem_complementComponent hseed)
    exact ⟨k - l, by omega⟩
  obtain ⟨k, hk⟩ := hd
  apply evenSpin_eq_of_add_four_mul (-oddSpin h seed * k)
  dsimp only [componentFlip]
  rw [hk]
  ring

lemma oddSpin_componentFlip_of_not_mem {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed v : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite)
    (hv : v ∉ complementComponent h seed) :
    oddSpin (componentFlip h seed hC) v = oddSpin h v := by
  have hd : Even (componentPotential h seed hC v - componentPotential h seed hC 0) := by
    obtain ⟨k, hk⟩ := even_componentPotential_of_not_mem h hseed hC hv
    obtain ⟨l, hl⟩ := even_componentPotential_of_not_mem h hseed hC
      (zero_not_mem_complementComponent hseed)
    exact ⟨k - l, by omega⟩
  obtain ⟨k, hk⟩ := hd
  apply oddSpin_eq_of_add_four_mul (-oddSpin h seed * k)
  dsimp only [componentFlip]
  rw [hk]
  ring

lemma oddSpin_componentFlip_of_mem {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed v : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite)
    (hv : v ∈ complementComponent h seed) :
    oddSpin (componentFlip h seed hC) v = -oddSpin h v := by
  have hd : Odd (componentPotential h seed hC v - componentPotential h seed hC 0) := by
    obtain ⟨k, hk⟩ := odd_componentPotential_of_mem h hseed hC hv
    obtain ⟨l, hl⟩ := even_componentPotential_of_not_mem h hseed hC
      (zero_not_mem_complementComponent hseed)
    exact ⟨k - l, by omega⟩
  have ht : Odd (oddSpin h seed) := by
    rcases oddSpin_eq_or h seed with hs | hs
    · rw [hs]
      exact ⟨0, by norm_num⟩
    · rw [hs]
      exact ⟨-1, by norm_num⟩
  have hl : Odd (-oddSpin h seed *
      (componentPotential h seed hC v - componentPotential h seed hC 0)) :=
    ht.neg.mul hd
  apply oddSpin_neg_of_add_two_mul_odd hl
  dsimp only [componentFlip]
  ring

lemma oddSpin_componentFlip_seed {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) :
    oddSpin (componentFlip h seed hC) seed = -oddSpin h seed := by
  exact oddSpin_componentFlip_of_mem h0 hh hseed hC (seed_mem_complementComponent h seed)

lemma oddOpenStep_componentFlip_iff {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) (v w : ℤ × ℤ) :
    OddOpenStep (componentFlip h seed hC) v w ↔ OddOpenStep h v w := by
  constructor <;> rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
  · exact ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, by
      simpa only [evenSpin_componentFlip h0 hh hseed hC hu,
        evenSpin_componentFlip h0 hh hseed hC hz] using hs⟩
  · exact ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, by
      simpa only [evenSpin_componentFlip h0 hh hseed hC hu,
        evenSpin_componentFlip h0 hh hseed hC hz] using hs⟩

/-- The actual flip supplies the existing `FlipRealization` interface, with
boundary sign equal to the original opposite spin on the component. -/
noncomputable def flipRealization_complementComponent {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) :
    FlipRealization (componentForm (oddSpin h seed) (evenSpin h)
      (complementComponent h seed)) := by
  apply flipRealization_of_spin_flip h0 (componentFlip_zero h seed hC h0) hh
    (componentFlip_oneLipschitz h0 hh hseed hC) (oddSpin h seed)
  · intro u hu
    exact (evenSpin_componentFlip h0 hh hseed hC hu).symm
  · intro v hv
    constructor
    · exact oddSpin_eq_on_complementComponent h0 hh hv
    · rw [oddSpin_componentFlip_of_mem h0 hh hseed hC hv,
        oddSpin_eq_on_complementComponent h0 hh hv]
  · intro v hv
    exact (oddSpin_componentFlip_of_not_mem h0 hh hseed hC hv).symm

private lemma eqvGen_mono {α : Type*} {r s : α → α → Prop}
    (hrs : ∀ x y, r x y → s x y) {x y : α}
    (hxy : Relation.EqvGen r x y) : Relation.EqvGen s x y := by
  induction hxy with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (hrs x y hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz

lemma complementComponent_componentFlip_iff {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) (v : ℤ × ℤ) :
    v ∈ complementComponent (componentFlip h seed hC) seed ↔
      v ∈ complementComponent h seed := by
  change Relation.EqvGen (OddOpenStep (componentFlip h seed hC)) seed v ↔
    Relation.EqvGen (OddOpenStep h) seed v
  constructor
  · exact eqvGen_mono (fun x y hxy => (oddOpenStep_componentFlip_iff h0 hh hseed hC x y).mp hxy)
  · exact eqvGen_mono (fun x y hxy => (oddOpenStep_componentFlip_iff h0 hh hseed hC x y).mpr hxy)

lemma complementComponent_componentFlip {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) :
    complementComponent (componentFlip h seed hC) seed = complementComponent h seed := by
  ext v
  exact complementComponent_componentFlip_iff h0 hh hseed hC v

lemma finite_complementComponentFlip {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) :
    (complementComponent (componentFlip h seed hC) seed).Finite := by
  rw [complementComponent_componentFlip h0 hh hseed hC]
  exact hC

private lemma componentForm_ext_of_even (s : ℤ) {sigma tau : ℤ × ℤ → ℤ}
    (C : Set (ℤ × ℤ)) (hs : ∀ u, EvenFace u → sigma u = tau u) :
    componentForm s sigma C = componentForm s tau C := by
  funext u v
  by_cases hu : EvenFace u
  · simp [componentForm, hu, hs u hu]
  · by_cases hv : EvenFace v
    · simp [componentForm, hu, hv, hs v hv]
    · simp [componentForm, hu, hv]

private lemma exterior_anchor_congr {sigma tau : ℤ × ℤ → ℤ}
    {C D : Set (ℤ × ℤ)} (hC : C.Finite) (hD : D.Finite) (hCD : C = D) :
    (exteriorGeometryOfFinite (s := 1) (sigma := sigma) hC).anchor =
      (exteriorGeometryOfFinite (s := 1) (sigma := tau) hD).anchor := by
  subst D
  rfl

lemma componentPotential_componentFlip {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite)
    (hC' : (complementComponent (componentFlip h seed hC) seed).Finite)
    (z : ℤ × ℤ) :
    componentPotential (componentFlip h seed hC) seed hC' z =
      componentPotential h seed hC z := by
  let h' := componentFlip h seed hC
  have hcomp : complementComponent h' seed = complementComponent h seed :=
    complementComponent_componentFlip h0 hh hseed hC
  have hform : componentForm 1 (evenSpin h') (complementComponent h' seed) =
      componentForm 1 (evenSpin h) (complementComponent h seed) := by
    rw [hcomp]
    apply componentForm_ext_of_even
    intro u hu
    exact evenSpin_componentFlip h0 hh hseed hC hu
  have ha := exterior_anchor_congr (sigma := evenSpin h') (tau := evenSpin h) hC' hC hcomp
  dsimp only [componentPotential]
  rw [ha, hform]

/-- Component reversal is an involution on normalized heights, with the
component and primitive recomputed from the flipped height. -/
theorem componentFlip_componentFlip {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite)
    (hC' : (complementComponent (componentFlip h seed hC) seed).Finite)
    (z : ℤ × ℤ) :
    componentFlip (componentFlip h seed hC) seed hC' z = h z := by
  have hp (w : ℤ × ℤ) := componentPotential_componentFlip h0 hh hseed hC hC' w
  have ht := oddSpin_componentFlip_seed h0 hh hseed hC
  let h' := componentFlip h seed hC
  change componentFlip h' seed hC' z = h z
  unfold componentFlip
  rw [hp z, hp 0, ht]
  dsimp only [h', componentFlip]
  ring

lemma agreementDiagonal_componentFlip_iff {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) (u v : ℤ × ℤ) :
    AgreementDiagonal (componentFlip h seed hC) u v ↔ AgreementDiagonal h u v := by
  constructor <;> rintro ⟨hd, hu, hs⟩
  · exact ⟨hd, hu, by simpa only [evenSpin_componentFlip h0 hh hseed hC hu,
      evenSpin_componentFlip h0 hh hseed hC (evenFace_of_diagonal hd hu)] using hs⟩
  · exact ⟨hd, hu, by simpa only [evenSpin_componentFlip h0 hh hseed hC hu,
      evenSpin_componentFlip h0 hh hseed hC (evenFace_of_diagonal hd hu)] using hs⟩

lemma Xi_componentFlip {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {seed : ℤ × ℤ} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) :
    Xi (componentFlip h seed hC) = Xi h := by
  ext e
  exact agreementDiagonal_componentFlip_iff h0 hh hseed hC e.1 e.2

end SquareIce
