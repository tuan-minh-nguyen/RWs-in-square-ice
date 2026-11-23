import SquareIce.Components.CircuitGeometry
import SquareIce.Components.ZeroEvenModel

/-!
# Concrete circuits and fills in the zero-even square-ice model

This module checks the preceding geometric definitions on an explicit,
nonempty family of normalized heights; it is not used as a substitute for the
full-plane square-ice measure.
-/

open Classical
namespace SquareIce

/-- The four-edge selected loop surrounding an odd face, with its first vertex
repeated at the end. -/
def unitSelectedLoop (seed : ℤ × ℤ) : List (ℤ × ℤ) :=
  [seed + (0, -1), seed + (1, 0), seed + (0, 1),
    seed + (-1, 0), seed + (0, -1)]

lemma evenFace_unitSelectedLoop {seed : ℤ × ℤ} (hseed : OddFace seed) :
    ∀ z ∈ unitSelectedLoop seed, EvenFace z := by
  rcases hseed with ⟨k, hk⟩
  intro z hz
  simp only [unitSelectedLoop, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨k, by dsimp; omega⟩
  · exact ⟨k + 1, by dsimp; omega⟩
  · exact ⟨k + 1, by dsimp; omega⟩
  · exact ⟨k, by dsimp; omega⟩
  · exact ⟨k, by dsimp; omega⟩

/-- An explicit actual agreement circuit in the zero-even model. -/
theorem signedAgreementCircuit_unitSelectedLoop {seed : ℤ × ℤ}
    (hseed : OddFace seed) (b : Bool) :
    SignedAgreementCircuit (zeroEvenHeight seed b) 1 (unitSelectedLoop seed) := by
  have he : ∀ z ∈ unitSelectedLoop seed, EvenFace z :=
    evenFace_unitSelectedLoop hseed
  have hspin (z : ℤ × ℤ) (hz : EvenFace z) :
      evenSpin (zeroEvenHeight seed b) z = 1 :=
    evenSpin_zeroEvenHeight_of_even b hz
  have hagree {u v : ℤ × ℤ} (hu : EvenFace u) (hv : EvenFace v)
      (hd : DiagonalAdjacent u v) :
      AgreementDiagonal (zeroEvenHeight seed b) u v :=
    ⟨hd, hu, (hspin u hu).trans (hspin v hv).symm⟩
  have he0 : EvenFace (seed + (0, -1)) := he _ (by simp [unitSelectedLoop])
  have he1 : EvenFace (seed + (1, 0)) := he _ (by simp [unitSelectedLoop])
  have he2 : EvenFace (seed + (0, 1)) := he _ (by simp [unitSelectedLoop])
  have he3 : EvenFace (seed + (-1, 0)) := he _ (by simp [unitSelectedLoop])
  have hd0 : DiagonalAdjacent (seed + (0, -1)) (seed + (1, 0)) :=
    Or.inl (by ext <;> simp)
  have hd1 : DiagonalAdjacent (seed + (1, 0)) (seed + (0, 1)) :=
    Or.inr (Or.inr (Or.inr (by ext <;> simp [sub_eq_add_neg])))
  have hd2 : DiagonalAdjacent (seed + (0, 1)) (seed + (-1, 0)) :=
    Or.inr (Or.inl (by ext <;> simp [sub_eq_add_neg]))
  have hd3 : DiagonalAdjacent (seed + (-1, 0)) (seed + (0, -1)) :=
    Or.inr (Or.inr (Or.inl (by ext <;> simp)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [List.forall_iff_forall_mem]
      intro z hz
      have hz' := he z hz
      exact ⟨hz', hspin z hz'⟩
    · simp only [unitSelectedLoop, List.isChain_cons_cons, List.IsChain.singleton, and_true]
      exact ⟨hagree he0 he1 hd0, hagree he1 he2 hd1,
        hagree he2 he3 hd2, hagree he3 he0 hd3⟩
  · rfl
  · simp [unitSelectedLoop]
  · norm_num [unitSelectedLoop]

lemma complementComponent_zeroEven_finite {seed : ℤ × ℤ}
    (hseed : OddFace seed) (b : Bool) :
    (complementComponent (zeroEvenHeight seed b) seed).Finite := by
  rw [complementComponent_zeroEvenHeight hseed b]
  exact Set.finite_singleton seed

lemma seed_mem_dualFill_zeroEven {seed : ℤ × ℤ}
    (hseed : OddFace seed) (b : Bool)
    (hC : (complementComponent (zeroEvenHeight seed b) seed).Finite) :
    seed ∈ dualFill (zeroEvenHeight seed b) seed hC := by
  apply complementComponent_subset_dualFill hseed hC
  exact seed_mem_complementComponent _ _

/-- The singleton component potential really is nonzero at its seed, so this
model has an active component at a fixed face. -/
lemma componentPotential_zeroEven_seed_ne_zero {seed : ℤ × ℤ}
    (hseed : OddFace seed) (b : Bool)
    (hC : (complementComponent (zeroEvenHeight seed b) seed).Finite) :
    componentPotential (zeroEvenHeight seed b) seed hC seed ≠ 0 := by
  rw [componentPotential_zeroEvenHeight hseed b hC]
  simp [zeroEvenPotential]


/-- A nearest-neighbour step neither of whose endpoints is the singleton odd
component is a zero step for its actual component form. -/
lemma zeroStep_zeroEven_of_ne {seed u v : ℤ × ℤ} (hseed : OddFace seed)
    (b : Bool) (huv : Adjacent u v) (hu : u ≠ seed) (hv : v ≠ seed) :
    ZeroStep (componentForm 1 (evenSpin (zeroEvenHeight seed b))
      (complementComponent (zeroEvenHeight seed b) seed)) u v := by
  refine ⟨huv, ?_⟩
  rw [complementComponent_zeroEvenHeight hseed b]
  rcases evenFace_or_oddFace u with heu | hou
  · simp [componentForm, heu, hv]
  · have hev := evenFace_of_odd_adjacent (adjacent_symm huv) hou
    have heu := not_evenFace_of_oddFace hou
    simp [componentForm, heu, hev, hu]

/-- If the first coordinate avoids the seed, the entire vertical line avoids
it and hence consists of zero steps. -/
lemma zeroConnected_zeroEven_vertical {seed : ℤ × ℤ} (hseed : OddFace seed)
    (b : Bool) (z : ℤ × ℤ) (hx : z.1 ≠ seed.1) (Y : ℤ) :
    ZeroConnected (componentForm 1 (evenSpin (zeroEvenHeight seed b))
      (complementComponent (zeroEvenHeight seed b) seed)) z (z.1, Y) := by
  have hstep (k : ℤ) :
      ZeroStep (componentForm 1 (evenSpin (zeroEvenHeight seed b))
        (complementComponent (zeroEvenHeight seed b) seed))
        (z.1, k) (z.1, k + 1) := by
    apply zeroStep_zeroEven_of_ne (u := (z.1, k)) (v := (z.1, k + 1)) hseed b
    · exact Or.inr (Or.inr (Or.inl (by ext <;> simp)))
    · intro heq
      apply hx
      change (z.1, k).1 = seed.1
      rw [heq]
    · intro heq
      apply hx
      change (z.1, k + 1).1 = seed.1
      rw [heq]
  have hp := zeroConnected_int_map
    (componentForm_skew 1 (evenSpin (zeroEvenHeight seed b))
      (complementComponent (zeroEvenHeight seed b) seed))
    (fun k : ℤ => (z.1, k)) hstep z.2 (Y - z.2)
  rw [show z.2 + (Y - z.2) = Y by omega] at hp
  simpa using hp

/-- Every face other than the singleton component has an explicit zero-form
path to the canonical exterior anchor. -/
theorem zeroConnected_zeroEven_to_exteriorAnchor {seed : ℤ × ℤ}
    (hseed : OddFace seed) (b : Bool)
    (hC : (complementComponent (zeroEvenHeight seed b) seed).Finite)
    {z : ℤ × ℤ} (hz : z ≠ seed) :
    ZeroConnected (componentForm 1 (evenSpin (zeroEvenHeight seed b))
      (complementComponent (zeroEvenHeight seed b) seed)) z
      (exteriorGeometryOfFinite (s := 1)
        (sigma := evenSpin (zeroEvenHeight seed b)) hC).anchor := by
  let R := finiteCoordinateBound hC
  let Y : ℤ := (R : ℤ) + 1
  by_cases hx : z.1 = seed.1
  · let z' : ℤ × ℤ := z + (1, 0)
    have hz' : z' ≠ seed := by
      intro heq
      have heq1 := congrArg Prod.fst heq
      have hne : z ≠ seed := hz
      apply hne
      apply Prod.ext
      · dsimp [z'] at heq1
        omega
      · have heq2 := congrArg (fun w : ℤ × ℤ => w.2) heq
        dsimp [z'] at heq2
        simpa using heq2
    have hx' : z'.1 ≠ seed.1 := by
      dsimp [z']
      rw [← hx]
      simp
    have hfirst : ZeroConnected (componentForm 1 (evenSpin (zeroEvenHeight seed b))
        (complementComponent (zeroEvenHeight seed b) seed)) z z' := by
      apply Relation.ReflTransGen.tail Relation.ReflTransGen.refl
      exact zeroStep_zeroEven_of_ne hseed b (Or.inl rfl) hz hz'
    have hvert := zeroConnected_zeroEven_vertical hseed b z' hx' Y
    have hout : OutsideBox R (z'.1, Y) := by
      apply Or.inr
      dsimp [Y]
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (R : ℤ) + 1)]
      omega
    exact (hfirst.trans hvert).trans
      (zeroConnected_to_exteriorAnchor (containedInBox_finiteCoordinateBound hC) hout)
  · have hvert := zeroConnected_zeroEven_vertical hseed b z hx Y
    have hout : OutsideBox R (z.1, Y) := by
      apply Or.inr
      dsimp [Y]
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (R : ℤ) + 1)]
      omega
    exact hvert.trans
      (zeroConnected_to_exteriorAnchor (containedInBox_finiteCoordinateBound hC) hout)

/-- In the explicit zero-even model, the dual fill is exactly the singleton
component, including the absence of holes. -/
theorem dualFill_zeroEvenHeight {seed : ℤ × ℤ} (hseed : OddFace seed)
    (b : Bool) (hC : (complementComponent (zeroEvenHeight seed b) seed).Finite) :
    dualFill (zeroEvenHeight seed b) seed hC = {seed} := by
  ext z
  constructor
  · intro hz
    have hzs : z = seed := by
      by_contra hn
      exact hz (zeroConnected_zeroEven_to_exteriorAnchor hseed b hC hn)
    simp [hzs]
  · intro hz
    have hzs : z = seed := by simpa using hz
    subst z
    exact seed_mem_dualFill_zeroEven hseed b hC

/-- The exact radius in the nonempty model is one. -/
theorem dualRadius_zeroEvenHeight {seed : ℤ × ℤ} (hseed : OddFace seed)
    (b : Bool) (hC : (complementComponent (zeroEvenHeight seed b) seed).Finite) :
    dualRadius (zeroEvenHeight seed b) seed hC = 1 := by
  simp [dualRadius, planeFill, dualFill_zeroEvenHeight hseed b hC]

/-- Consequently no component of this model belongs to a strict same-scale
band at `t ≥ 1`. -/
lemma not_mem_sameScaleComponents_zeroEven {ι : Type*} [Fintype ι]
    [DecidableEq ι] {seed : ℤ × ℤ} (hseed : OddFace seed) (b : Bool)
    {rep : ι → ℤ × ℤ}
    (hrep : ∀ i, rep i = seed)
    (hC : ∀ i, (complementComponent (zeroEvenHeight seed b) (rep i)).Finite)
    (x : ℤ × ℤ) {t : ℝ} (ht : 1 ≤ t) (i : ι) :
    i ∉ sameScaleComponents (zeroEvenHeight seed b) rep hC x t := by
  intro hi
  have hlow := (mem_sameScaleComponents.mp hi).2.1
  have hr : dualRadius (zeroEvenHeight seed b) (rep i) (hC i) = 1 := by
    have hri : rep i = seed := hrep i
    cases hri
    exact dualRadius_zeroEvenHeight hseed b (hC i)
  rw [hr] at hlow
  linarith


/-- All odd complementary components of a zero-even height are singletons;
the distinguished Boolean sign of the height does not affect this assertion. -/
lemma complementComponent_zeroEvenHeight_at (base : ℤ × ℤ) (b : Bool)
    {rep : ℤ × ℤ} (_hrep : OddFace rep) :
    complementComponent (zeroEvenHeight base b) rep = {rep} := by
  ext v
  constructor
  · intro hv
    change Relation.EqvGen (OddOpenStep (zeroEvenHeight base b)) rep v at hv
    have aux : ∀ {x y : ℤ × ℤ},
        Relation.EqvGen (OddOpenStep (zeroEvenHeight base b)) x y → x = y := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
          exact False.elim (not_oddOpenStep_zeroEvenHeight (seed := base) b x y hxy)
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz
    have hs : v = rep := (aux hv).symm
    simp [hs]
  · intro hv
    have hvr : v = rep := by simpa using hv
    subst v
    exact seed_mem_complementComponent _ _

lemma componentForm_zeroEvenHeight_at (base rep : ℤ × ℤ) (b : Bool) :
    componentForm 1 (evenSpin (zeroEvenHeight base b)) {rep} =
      componentForm 1 (evenSpin (zeroEvenHeight rep b)) {rep} := by
  funext u v
  by_cases hu : EvenFace u
  · rw [componentForm_even _ _ _ hu, componentForm_even _ _ _ hu,
      evenSpin_zeroEvenHeight_of_even b hu,
      evenSpin_zeroEvenHeight_of_even (seed := rep) b hu]
  · by_cases hv : EvenFace v
    · simp only [componentForm, hu, hv, if_true, if_false,
        evenSpin_zeroEvenHeight_of_even b hv]
    · simp [componentForm, hu, hv]

/-- Explicit primitives for every component in the zero-even model. -/
theorem componentPotential_zeroEvenHeight_at (base : ℤ × ℤ) {rep : ℤ × ℤ}
    (hrep : OddFace rep) (b : Bool)
    (hC : (complementComponent (zeroEvenHeight base b) rep).Finite) :
    componentPotential (zeroEvenHeight base b) rep hC = zeroEvenPotential rep := by
  apply finiteSupported_primitive_unique (componentPotential_gradient _ _ _)
  · rw [complementComponent_zeroEvenHeight_at base b hrep]
    rw [componentForm_zeroEvenHeight_at base rep b]
    exact zeroEvenPotential_gradient hrep b
  · exact componentPotential_finite _ _ _
  · apply Set.Finite.subset (Set.finite_singleton rep)
    intro z hz
    by_contra hzr
    have hne : z ≠ rep := by simpa using hzr
    exact hz (by simp [zeroEvenPotential, hne])

lemma eq_of_componentPotential_zeroEven_ne_zero (base : ℤ × ℤ)
    {rep x : ℤ × ℤ} (hrep : OddFace rep) (b : Bool)
    (hC : (complementComponent (zeroEvenHeight base b) rep).Finite)
    (hx : componentPotential (zeroEvenHeight base b) rep hC x ≠ 0) : x = rep := by
  rw [componentPotential_zeroEvenHeight_at base hrep b hC] at hx
  by_contra hne
  exact hx (by simp [zeroEvenPotential, hne])

/-- The actual component family active at a face has at most one member in
this model; hence its nesting order and consecutive-sign alternation are
valid, albeit degenerate, instances rather than empty definitions. -/
theorem rep_eq_of_active_of_active_zeroEven (base : ℤ × ℤ) (b : Bool)
    {rep₁ rep₂ x : ℤ × ℤ} (hrep₁ : OddFace rep₁) (hrep₂ : OddFace rep₂)
    (hC₁ : (complementComponent (zeroEvenHeight base b) rep₁).Finite)
    (hC₂ : (complementComponent (zeroEvenHeight base b) rep₂).Finite)
    (h₁ : componentPotential (zeroEvenHeight base b) rep₁ hC₁ x ≠ 0)
    (h₂ : componentPotential (zeroEvenHeight base b) rep₂ hC₂ x ≠ 0) :
    rep₁ = rep₂ := by
  have hx1 := eq_of_componentPotential_zeroEven_ne_zero base hrep₁ b hC₁ h₁
  have hx2 := eq_of_componentPotential_zeroEven_ne_zero base hrep₂ b hC₂ h₂
  exact hx1.symm.trans hx2

end SquareIce
