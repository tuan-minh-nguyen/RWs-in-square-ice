/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaWholeInteriorLimit
import SquareIce.Probability.RaySpinkaCovariance

/-!
# The manuscript's second large-domain conditional resample

Given a finite joint law `p` on `(X,Y)`, I retain `(X,Y)`, sample `Z` from the
conditional law of `X` given `Y`, and retain `Z` as well. The hidden `Y` is
kept in the fundamental triple law. Forgetting either original or resampled
`X` recovers `p`; in particular both coordinates of the visible pair `(X,Z)`
have the original first marginal. On a charged fibre the construction is the
usual normalized conditional kernel, and on a zero-mass fibre it uses an
irrelevant uniform extension.

The original pair is an input, exactly as at `paper/main.tex:1579--1587`.
This module does not construct that pair or its finite whole-interior power.
No independence of `X` and `Z` themselves is asserted: they are independent
only conditionally on `Y`.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace SquareIce.RaySpinka.SecondLargeDomain

open SquareIce.RaySpinka

noncomputable section
set_option warningAsError true

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]

/-- Unnormalized mass of the `Y`-fibre of a finite joint law. -/
def secondFibreMass (p : PMF (X × Y)) (y : Y) : ℝ≥0∞ :=
  ∑' x, p (x, y)

omit [Fintype Y] in
lemma secondFibreMass_ne_top (p : PMF (X × Y)) (y : Y) :
    secondFibreMass p y ≠ ∞ := by
  classical
  simp [secondFibreMass, tsum_fintype, p.apply_ne_top]

omit [Nonempty X] in
/-- The fibre mass is exactly the second-marginal point mass. -/
lemma secondFibreMass_eq_map_snd (p : PMF (X × Y)) (y : Y) :
    secondFibreMass p y = p.map Prod.snd y := by
  classical
  simp [secondFibreMass, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]

/-- The conditional law of the first coordinate on a `Y`-fibre. -/
noncomputable def conditionalFirst (p : PMF (X × Y)) (y : Y) : PMF X :=
  if h : secondFibreMass p y = 0 then
    PMF.uniformOfFintype X
  else
    PMF.normalize (fun x => p (x, y))
      (by simpa [secondFibreMass] using h)
      (by simpa [secondFibreMass] using secondFibreMass_ne_top p y)

omit [Fintype Y] in
/-- The normalized formula on a charged fibre. -/
lemma conditionalFirst_apply_of_ne_zero (p : PMF (X × Y)) {y : Y}
    (hy : secondFibreMass p y ≠ 0) (x : X) :
    conditionalFirst p y x = p (x, y) * (secondFibreMass p y)⁻¹ := by
  classical
  rw [conditionalFirst, dif_neg hy]
  exact PMF.normalize_apply _ _ _

omit [Fintype Y] in
/-- On every fibre, including a zero-mass one, Bayes' point identity holds. -/
lemma secondFibreMass_mul_conditionalFirst (p : PMF (X × Y)) (y : Y) (x : X) :
    secondFibreMass p y * conditionalFirst p y x = p (x, y) := by
  classical
  by_cases hy : secondFibreMass p y = 0
  · have hmass : (∑' x, p (x, y)) = 0 := by
      simpa only [secondFibreMass] using hy
    have hpx : p (x, y) = 0 := (ENNReal.tsum_eq_zero.mp hmass) x
    rw [hy, hpx, zero_mul]
  · rw [conditionalFirst_apply_of_ne_zero p hy]
    calc
      secondFibreMass p y * (p (x, y) * (secondFibreMass p y)⁻¹) =
          p (x, y) * (secondFibreMass p y * (secondFibreMass p y)⁻¹) := by
            ac_rfl
      _ = p (x, y) := by
        rw [ENNReal.mul_inv_cancel hy (secondFibreMass_ne_top p y), mul_one]

omit [Fintype Y] in
/-- Real-valued Bayes identity, convenient for arbitrary finite observables. -/
lemma secondFibreMass_toReal_mul_conditionalFirst_toReal
    (p : PMF (X × Y)) (y : Y) (x : X) :
    (secondFibreMass p y).toReal * (conditionalFirst p y x).toReal =
      (p (x, y)).toReal := by
  rw [← ENNReal.toReal_mul, secondFibreMass_mul_conditionalFirst]

/-- Averaging the conditional first-coordinate kernel over the actual second
marginal disintegrates the original first marginal exactly. -/
lemma bind_secondMarginal_conditionalFirst (p : PMF (X × Y)) :
    (p.map Prod.snd).bind (conditionalFirst p) = p.map Prod.fst := by
  classical
  apply PMF.ext
  intro z
  rw [PMF.bind_apply]
  simp_rw [← secondFibreMass_eq_map_snd, secondFibreMass_mul_conditionalFirst]
  rw [PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp

/-- Fundamental retained triple `(X,Z,Y)`. Conditionally on `Y=y`, `X` and
`Z` are independent with the same kernel `conditionalFirst p y`. -/
noncomputable def secondResamplingTriple (p : PMF (X × Y)) : PMF (X × X × Y) :=
  p.bind fun xy => (conditionalFirst p xy.2).map fun z => (xy.1, z, xy.2)

omit [Fintype Y] in
/-- Exact point mass of the retained triple. -/
lemma secondResamplingTriple_apply (p : PMF (X × Y)) (x z : X) (y : Y) :
    secondResamplingTriple p (x, z, y) =
      p (x, y) * conditionalFirst p y z := by
  classical
  rw [secondResamplingTriple, PMF.bind_apply]
  rw [tsum_eq_single (x, y)]
  · rw [PMF.map_apply, tsum_eq_single z]
    · simp only [if_true]
    · intro z' hz'
      have hne : (x, z, y) ≠ (x, z', y) := by
        intro h
        exact hz' (congrArg (fun q => q.2.1) h).symm
      simp [hne]
  · rintro ⟨x', y'⟩ hxy
    have hmap : ((conditionalFirst p y').map
        (fun z' => (x', z', y'))) (x, z, y) = 0 := by
      rw [PMF.map_apply, ENNReal.tsum_eq_zero]
      intro z'
      have hne : (x, z, y) ≠ (x', z', y') := by
        intro h
        apply hxy
        have hx : x = x' := congrArg Prod.fst h
        have hy : y = y' := congrArg (fun q => q.2.2) h
        exact Prod.ext hx.symm hy.symm
      simp [hne]
    rw [hmap, mul_zero]

omit [Fintype Y] in
/-- Forgetting the resample recovers the original joint law exactly. -/
@[simp] lemma secondResamplingTriple_map_original (p : PMF (X × Y)) :
    (secondResamplingTriple p).map (fun t => (t.1, t.2.2)) = p := by
  classical
  simp only [secondResamplingTriple, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst (xy : X × Y) :
      (conditionalFirst p xy.2).map (fun _ : X => xy) = PMF.pure xy := by
    convert PMF.map_const (conditionalFirst p xy.2) xy
    rfl
  simp_rw [hconst]
  exact PMF.bind_pure p

/-- Forgetting the retained original and keeping `(Z,Y)` also recovers `p`.
This is the exact conditional-marginal identity behind the second large-domain
law; it is not an independent-product replacement. -/
@[simp] lemma secondResamplingTriple_map_resampled (p : PMF (X × Y)) :
    (secondResamplingTriple p).map (fun t => (t.2.1, t.2.2)) = p := by
  classical
  simp only [secondResamplingTriple, PMF.map_bind, PMF.map_comp, Function.comp_def]
  apply PMF.ext
  rintro ⟨z, y⟩
  rw [PMF.bind_apply]
  have hmap (y' : Y) :
      (conditionalFirst p y').map (fun w => (w, y')) (z, y) =
        if y' = y then conditionalFirst p y z else 0 := by
    by_cases hy : y' = y
    · subst y'
      simp [PMF.map_apply]
    · rw [if_neg hy, PMF.map_apply, ENNReal.tsum_eq_zero]
      intro w
      have hne : (z, y) ≠ (w, y') := by
        intro h
        exact hy (congrArg Prod.snd h).symm
      simp [hne]
  calc
    _ = ∑' xy, p xy * if xy.2 = y then conditionalFirst p y z else 0 := by
      apply tsum_congr
      intro xy
      rw [hmap]
    _ = ∑' x, p (x, y) * conditionalFirst p y z := by
      rw [tsum_fintype, Fintype.sum_prod_type]
      simp
    _ = secondFibreMass p y * conditionalFirst p y z := by
      simp only [secondFibreMass, tsum_fintype, Finset.sum_mul]
    _ = p (z, y) := secondFibreMass_mul_conditionalFirst p y z

/-- Visible output `(X,Z)` of the manuscript's second large-domain stage. -/
noncomputable def secondResampling (p : PMF (X × Y)) : PMF (X × X) :=
  (secondResamplingTriple p).map fun t => (t.1, t.2.1)

omit [Fintype Y] in
/-- Both output marginals are exactly the original larger-domain marginal. -/
@[simp] lemma secondResampling_map_fst (p : PMF (X × Y)) :
    (secondResampling p).map Prod.fst = p.map Prod.fst := by
  calc
    _ = ((secondResamplingTriple p).map (fun t => (t.1, t.2.2))).map Prod.fst := by
      rw [secondResampling, PMF.map_comp, PMF.map_comp]
      rfl
    _ = _ := by rw [secondResamplingTriple_map_original]

@[simp] lemma secondResampling_map_snd (p : PMF (X × Y)) :
    (secondResampling p).map Prod.snd = p.map Prod.fst := by
  calc
    _ = ((secondResamplingTriple p).map (fun t => (t.2.1, t.2.2))).map Prod.fst := by
      rw [secondResampling, PMF.map_comp, PMF.map_comp]
      rfl
    _ = _ := by rw [secondResamplingTriple_map_resampled]

section Expectations

/-- Real expectation under a finite monadic kernel. -/
lemma expect_bind_fintype {A B : Type*} [Fintype A] [Fintype B]
    (q : PMF A) (κ : A → PMF B) (F : B → ℝ) :
    Coupling.expect (q.bind κ) F =
      ∑ a, (q a).toReal * Coupling.expect (κ a) F := by
  classical
  calc
    Coupling.expect (q.bind κ) F =
        ∑ b, ∑ a, ((q a).toReal * (κ a b).toReal) * F b := by
      unfold Coupling.expect
      apply Finset.sum_congr rfl
      intro b _hb
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum, Finset.sum_mul]
      · apply Finset.sum_congr rfl
        intro a _ha
        rw [ENNReal.toReal_mul]
      · intro a _ha
        exact ENNReal.mul_ne_top (q.apply_ne_top a) ((κ a).apply_ne_top b)
    _ = ∑ a, ∑ b, ((q a).toReal * (κ a b).toReal) * F b := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _ha
      unfold Coupling.expect
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _hb
      ring

/-- Real expectation under a finite PMF pushforward. -/
lemma expect_map_fintype {A B : Type*} [Fintype A] [Fintype B]
    (q : PMF A) (u : A → B) (F : B → ℝ) :
    Coupling.expect (q.map u) F = Coupling.expect q (fun a => F (u a)) := by
  exact (Coupling.expect_comp_of_map q (q.map u) u rfl F).symm

/-- On a finite measurable type, `Coupling.expect` is the ordinary integral. -/
lemma expect_eq_integral {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A]
    (q : PMF A) (F : A → ℝ) :
    Coupling.expect q F = ∫ a, F a ∂q.toMeasure := by
  rw [PMF.integral_eq_sum]
  simp only [Coupling.expect, smul_eq_mul]

/-- Finite probability is the real measure of every measurable event. -/
lemma probability_eq_toMeasure_real {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (q : PMF A) {S : Set A}
    (hS : MeasurableSet S) :
    Coupling.probability q S = q.toMeasure.real S := by
  rw [Coupling.probability_eq_toOuterMeasure_toReal, Measure.real,
    q.toMeasure_apply_eq_toOuterMeasure_apply hS]

/-- Probability of a pushed-forward event is probability of its preimage. -/
lemma probability_map_preimage {A B : Type*} [Fintype A] [Fintype B]
    (q : PMF A) (u : A → B) (S : Set B) :
    Coupling.probability (q.map u) S = Coupling.probability q (u ⁻¹' S) := by
  classical
  rw [Coupling.probability_eq_toOuterMeasure_toReal,
    Coupling.probability_eq_toOuterMeasure_toReal, PMF.toOuterMeasure_map_apply]

/-- The usual finite union bound, with no cardinality factor from either event. -/
lemma probability_union_le {A : Type*} [Fintype A]
    (q : PMF A) (S T : Set A) :
    Coupling.probability q (S ∪ T) ≤
      Coupling.probability q S + Coupling.probability q T := by
  classical
  unfold Coupling.probability
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _hω
  by_cases hS : ω ∈ S <;> by_cases hT : ω ∈ T <;>
    simp [hS, hT, ENNReal.toReal_nonneg]

variable {E : Type*}

/-- Exact factorization of the retained first exterior against the whole
original second configuration.  This is the finite content of
`eq:mixing.finite.exterior`; it does not assume that the two fields themselves
are independent. -/
def ExteriorFactorization (p : PMF (X × Y)) (e : X → E) : Prop :=
  ∀ (f : E → ℝ) (g : Y → ℝ),
    Coupling.expect p (fun xy => f (e xy.1) * g xy.2) =
      Coupling.expect (p.map Prod.fst) (fun x => f (e x)) *
        Coupling.expect (p.map Prod.snd) g

omit [Fintype Y] in
/-- The visible pair is also a single bind over the original pair. -/
lemma secondResampling_eq_bind (p : PMF (X × Y)) :
    secondResampling p = p.bind fun xy =>
      (conditionalFirst p xy.2).map fun z => (xy.1, z) := by
  simp only [secondResampling, secondResamplingTriple, PMF.map_bind,
    PMF.map_comp, Function.comp_def]

/-- Integrating the conditional kernel over the original second marginal is
exactly expectation under the original larger-domain law. -/
lemma conditional_average_expect (p : PMF (X × Y)) (g : X → ℝ) :
    (∑ y, (p.map Prod.snd y).toReal * Coupling.expect (conditionalFirst p y) g) =
      Coupling.expect (p.map Prod.fst) g := by
  calc
    _ = Coupling.expect ((p.map Prod.snd).bind (conditionalFirst p)) g :=
      (expect_bind_fintype (p.map Prod.snd) (conditionalFirst p) g).symm
    _ = _ := by rw [bind_secondMarginal_conditionalFirst]

omit [Nonempty X] in
/-- Restricting an exterior/second factorization to one second point gives its
conditional-slice identity.  This is the only use of the original exterior
independence in the resampling factorization. -/
lemma exterior_slice_of_factorization (p : PMF (X × Y)) (e : X → E)
    (hfactor : ExteriorFactorization p e) (f : E → ℝ) (y : Y) :
    (∑ x, (p (x, y)).toReal * f (e x)) =
      (secondFibreMass p y).toReal *
        Coupling.expect (p.map Prod.fst) (fun x => f (e x)) := by
  classical
  have h := hfactor f (fun y' => if y' = y then 1 else 0)
  have hleft : Coupling.expect p
      (fun xy => f (e xy.1) * if xy.2 = y then 1 else 0) =
      ∑ x, (p (x, y)).toReal * f (e x) := by
    unfold Coupling.expect
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _hx
    simp [mul_ite]
  have hright : Coupling.expect (p.map Prod.snd)
      (fun y' => if y' = y then 1 else 0) = (p.map Prod.snd y).toReal := by
    simp [Coupling.expect]
  rw [hleft, hright] at h
  rw [secondFibreMass_eq_map_snd]
  exact h.trans (mul_comm _ _)

/-- **The manuscript's `eq:mixing.product.law` after resampling.**  Conditional
independence given `Y` and the original exterior/whole-second factorization
give factorization of the retained first exterior against the whole new second
configuration. -/
lemma secondResampling_expect_exterior_mul (p : PMF (X × Y)) (e : X → E)
    (hfactor : ExteriorFactorization p e) (f : E → ℝ) (g : X → ℝ) :
    Coupling.expect (secondResampling p) (fun xz => f (e xz.1) * g xz.2) =
      Coupling.expect (p.map Prod.fst) (fun x => f (e x)) *
        Coupling.expect (p.map Prod.fst) g := by
  classical
  have hinner (xy : X × Y) :
      Coupling.expect ((conditionalFirst p xy.2).map fun z => (xy.1, z))
          (fun xz => f (e xz.1) * g xz.2) =
        f (e xy.1) * Coupling.expect (conditionalFirst p xy.2) g := by
    rw [expect_map_fintype]
    unfold Coupling.expect
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _hz
    ring
  rw [secondResampling_eq_bind, expect_bind_fintype]
  simp_rw [hinner]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ y, (∑ x, (p (x, y)).toReal * f (e x)) *
        Coupling.expect (conditionalFirst p y) g := by
      apply Finset.sum_congr rfl
      intro y _hy
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _hx
      ring
    _ = ∑ y, ((secondFibreMass p y).toReal *
          Coupling.expect (p.map Prod.fst) (fun x => f (e x))) *
          Coupling.expect (conditionalFirst p y) g := by
      apply Finset.sum_congr rfl
      intro y _hy
      rw [exterior_slice_of_factorization p e hfactor f y]
    _ = Coupling.expect (p.map Prod.fst) (fun x => f (e x)) *
          ∑ y, (p.map Prod.snd y).toReal *
            Coupling.expect (conditionalFirst p y) g := by
      simp_rw [secondFibreMass_eq_map_snd]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _hy
      ring
    _ = _ := by rw [conditional_average_expect]

/-- The same factorization written using the two exact output marginals. -/
lemma secondResampling_expect_exterior_mul_output (p : PMF (X × Y)) (e : X → E)
    (hfactor : ExteriorFactorization p e) (f : E → ℝ) (g : X → ℝ) :
    Coupling.expect (secondResampling p) (fun xz => f (e xz.1) * g xz.2) =
      Coupling.expect (secondResampling p) (fun xz => f (e xz.1)) *
        Coupling.expect (secondResampling p) (fun xz => g xz.2) := by
  rw [secondResampling_expect_exterior_mul p e hfactor]
  have hfirst := Coupling.expect_comp_of_map (secondResampling p) (p.map Prod.fst)
    Prod.fst (secondResampling_map_fst p) (fun x => f (e x))
  have hsecond := Coupling.expect_comp_of_map (secondResampling p) (p.map Prod.fst)
    Prod.snd (secondResampling_map_snd p) g
  exact congrArg₂ (· * ·) hfirst.symm hsecond.symm

end Expectations

section AbstractFailure

/-- The same one-union estimate for any event satisfying the disagreement
triangle implication.  This form applies directly to a raw event pulled back
to an arbitrary finite configuration subtype. -/
lemma secondResampling_probability_le_two_mul (p : PMF (X × Y)) (pad : Y → X)
    (R : Set (X × X)) {ε : ℝ}
    (hfailure : Coupling.probability (p.map fun xy => (xy.1, pad xy.2)) R ≤ ε)
    (htriangle : ∀ x z y, (x, z) ∈ R → (x, pad y) ∈ R ∨ (z, pad y) ∈ R) :
    Coupling.probability (secondResampling p) R ≤ 2 * ε := by
  classical
  let original : Set (X × X × Y) := (fun t => (t.1, pad t.2.2)) ⁻¹' R
  let resampled : Set (X × X × Y) := (fun t => (t.2.1, pad t.2.2)) ⁻¹' R
  have hsub : (fun t : X × X × Y => (t.1, t.2.1)) ⁻¹' R ⊆ original ∪ resampled := by
    intro t ht
    change (t.1, t.2.1) ∈ R at ht
    rcases htriangle t.1 t.2.1 t.2.2 ht with h | h
    · exact Set.mem_union_left resampled h
    · exact Set.mem_union_right original h
  have horiginalLaw := congrArg
    (fun q : PMF (X × Y) => q.map fun xy => (xy.1, pad xy.2))
    (secondResamplingTriple_map_original p)
  have hresampledLaw := congrArg
    (fun q : PMF (X × Y) => q.map fun xy => (xy.1, pad xy.2))
    (secondResamplingTriple_map_resampled p)
  rw [PMF.map_comp] at horiginalLaw hresampledLaw
  have horiginal : Coupling.probability (secondResamplingTriple p) original =
      Coupling.probability (p.map fun xy => (xy.1, pad xy.2)) R := by
    dsimp only [original]
    rw [← probability_map_preimage]
    simpa [Function.comp_def] using congrArg (fun q => Coupling.probability q R)
      horiginalLaw
  have hresampled : Coupling.probability (secondResamplingTriple p) resampled =
      Coupling.probability (p.map fun xy => (xy.1, pad xy.2)) R := by
    dsimp only [resampled]
    rw [← probability_map_preimage]
    simpa [Function.comp_def] using congrArg (fun q => Coupling.probability q R)
      hresampledLaw
  change Coupling.probability ((secondResamplingTriple p).map
    (fun t => (t.1, t.2.1))) R ≤ 2 * ε
  rw [probability_map_preimage]
  calc
    _ ≤ Coupling.probability (secondResamplingTriple p) (original ∪ resampled) :=
      Coupling.probability_mono hsub
    _ ≤ Coupling.probability (secondResamplingTriple p) original +
        Coupling.probability (secondResamplingTriple p) resampled :=
      probability_union_le _ _ _
    _ ≤ 2 * ε := by rw [horiginal, hresampled]; linarith

end AbstractFailure

section WholeInterior

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty (ι → A)]

/-- **One whole-event union bound.**  The smaller-domain configuration is
compared through an explicit map `pad : Y → (ι → A)`.  The new disagreement is
contained in the union of the original and resampled disagreements against the
same hidden `pad Y`.  Each has exactly the original compared law, hence failure
is at most `2ε`; no sum over the observation region occurs. -/
lemma secondResampling_probability_interiorDisagreement_le
    {Y : Type*} [Fintype Y] (I : Finset ι) (p : PMF ((ι → A) × Y))
    (pad : Y → (ι → A)) {ε : ℝ}
    (hfailure : Coupling.probability (p.map fun xy => (xy.1, pad xy.2))
      (WholeInteriorLimit.interiorDisagreement I) ≤ ε) :
    Coupling.probability (secondResampling p)
      (WholeInteriorLimit.interiorDisagreement I) ≤ 2 * ε := by
  classical
  let original : Set ((ι → A) × (ι → A) × Y) :=
    (fun t => (t.1, pad t.2.2)) ⁻¹' WholeInteriorLimit.interiorDisagreement I
  let resampled : Set ((ι → A) × (ι → A) × Y) :=
    (fun t => (t.2.1, pad t.2.2)) ⁻¹' WholeInteriorLimit.interiorDisagreement I
  have hsub : (fun t : (ι → A) × (ι → A) × Y => (t.1, t.2.1)) ⁻¹'
      WholeInteriorLimit.interiorDisagreement I ⊆ original ∪ resampled := by
    intro t ht
    rw [Set.mem_preimage, WholeInteriorLimit.mem_interiorDisagreement_iff] at ht
    obtain ⟨v, hv, hne⟩ := ht
    by_cases hxy : t.1 v = pad t.2.2 v
    · apply Set.mem_union_right original
      apply WholeInteriorLimit.mem_interiorDisagreement_iff.mpr
      refine ⟨v, hv, ?_⟩
      intro hzy
      exact hne (hxy.trans hzy.symm)
    · apply Set.mem_union_left resampled
      exact WholeInteriorLimit.mem_interiorDisagreement_iff.mpr ⟨v, hv, hxy⟩
  have horiginalLaw := congrArg
    (fun q : PMF ((ι → A) × Y) => q.map fun xy => (xy.1, pad xy.2))
    (secondResamplingTriple_map_original p)
  have hresampledLaw := congrArg
    (fun q : PMF ((ι → A) × Y) => q.map fun xy => (xy.1, pad xy.2))
    (secondResamplingTriple_map_resampled p)
  rw [PMF.map_comp] at horiginalLaw hresampledLaw
  have horiginal : Coupling.probability (secondResamplingTriple p) original =
      Coupling.probability (p.map fun xy => (xy.1, pad xy.2))
        (WholeInteriorLimit.interiorDisagreement I) := by
    dsimp only [original]
    rw [← probability_map_preimage]
    simpa [Function.comp_def] using congrArg
      (fun q => Coupling.probability q (WholeInteriorLimit.interiorDisagreement I))
      horiginalLaw
  have hresampled : Coupling.probability (secondResamplingTriple p) resampled =
      Coupling.probability (p.map fun xy => (xy.1, pad xy.2))
        (WholeInteriorLimit.interiorDisagreement I) := by
    dsimp only [resampled]
    rw [← probability_map_preimage]
    simpa [Function.comp_def] using congrArg
      (fun q => Coupling.probability q (WholeInteriorLimit.interiorDisagreement I))
      hresampledLaw
  change Coupling.probability ((secondResamplingTriple p).map
    (fun t => (t.1, t.2.1))) (WholeInteriorLimit.interiorDisagreement I) ≤ 2 * ε
  rw [probability_map_preimage]
  calc
    _ ≤ Coupling.probability (secondResamplingTriple p) (original ∪ resampled) :=
      Coupling.probability_mono hsub
    _ ≤ Coupling.probability (secondResamplingTriple p) original +
        Coupling.probability (secondResamplingTriple p) resampled :=
      probability_union_le _ _ _
    _ ≤ 2 * ε := by rw [horiginal, hresampled]; linarith

end WholeInterior

end

end SquareIce.RaySpinka.SecondLargeDomain
