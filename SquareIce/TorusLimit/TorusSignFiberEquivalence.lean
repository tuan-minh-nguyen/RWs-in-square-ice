import SquareIce.TorusLimit.TorusSignFibers

/-!
# The exact component-sign equivalence

Original Lean formalization by Open Math OS swarm member `m4`, Apache-2.0.
This module proves the two inverse laws and the `2^k` cardinality formula for
absolute-height fibers on the actual periodic-height model.  The construction
is based on DCHLRR, arXiv:1911.00092v2, equation `simple_obs`; no probability
or moment bound is assumed.
-/

open scoped BigOperators
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

lemma torusHeightAt_eq_of_vertexMod {n : ℕ} [NeZero n]
    (h : TorusHeight n) {u : Vertex n} {x : Lattice}
    (hx : vertexMod n x = u) : torusHeightAt h u = h.1.1 x := by
  rw [← hx, torusHeightAt_vertexMod]

/-- Reconstructing with component signs recovers the given absolute height. -/
lemma torusHeightAbs_signedTorusHeight {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (σ : PositiveComponent ξ → Bool) :
    torusHeightAbs (signedTorusHeight ξ σ) = ξ.1 := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change |signedHeightValue ξ σ x| = ξ.1.1.1 x
  unfold signedHeightValue
  by_cases hx : 0 < torusHeightAt ξ.1 (vertexMod n x)
  · rw [dif_pos hx, abs_componentSign_mul, abs_of_pos hx, torusHeightAt_vertexMod]
  · rw [dif_neg hx]
    have hz : torusHeightAt ξ.1 (vertexMod n x) = 0 :=
      le_antisymm (le_of_not_gt hx) (ξ.2 _)
    have hzx : ξ.1.1.1 x = 0 := by
      rw [← torusHeightAt_vertexMod ξ.1 x]
      exact hz
    simp [hzx]

/-- All signed periodic heights having a prescribed nonnegative absolute
height. -/
abbrev AbsoluteHeightFiber {n : ℕ} (ξ : NonnegativeTorusHeight n) :=
  {h : TorusHeight n // torusHeightAbs h = ξ.1}

/-- The signed height attached to a component-sign assignment, viewed in its
absolute-height fiber. -/
noncomputable abbrev fiberOfSign {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (σ : PositiveComponent ξ → Bool) :
    AbsoluteHeightFiber ξ :=
  ⟨signedTorusHeight ξ σ, torusHeightAbs_signedTorusHeight ξ σ⟩

lemma fiber_abs_at {n : ℕ} {ξ : NonnegativeTorusHeight n}
    (h : AbsoluteHeightFiber ξ) (u : Vertex n) :
    |torusHeightAt h.1 u| = torusHeightAt ξ.1 u := by
  have hh := congrArg (fun k : TorusHeight n => torusHeightAt k u) h.2
  exact hh

/-- On an edge of the positive-support graph, a signed representative has the
same strict sign at both endpoints. -/
lemma fiber_positive_iff_of_adj {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} (h : AbsoluteHeightFiber ξ)
    {u v : positiveSupport ξ} (huv : (positiveSupportGraph ξ).Adj u v) :
    (0 < torusHeightAt h.1 u.1) ↔ (0 < torusHeightAt h.1 v.1) := by
  obtain ⟨_, x, y, hxy, hx, hy⟩ := huv
  have hux : torusHeightAt h.1 u.1 = h.1.1.1 x :=
    torusHeightAt_eq_of_vertexMod h.1 hx
  have hvy : torusHeightAt h.1 v.1 = h.1.1.1 y :=
    torusHeightAt_eq_of_vertexMod h.1 hy
  have hax := fiber_abs_at h u.1
  have hby := fiber_abs_at h v.1
  rw [hux] at hax
  rw [hvy] at hby
  have hstep := h.1.1.2.2 x y hxy
  have hu : 0 < torusHeightAt ξ.1 u.1 := u.2
  have hv : 0 < torusHeightAt ξ.1 v.1 := v.2
  rw [hux, hvy]
  constructor
  · intro hpos
    by_contra hneg
    have hy0 : h.1.1.1 y ≤ 0 := le_of_not_gt hneg
    rw [abs_of_pos hpos] at hax
    rw [abs_of_nonpos hy0] at hby
    have hyv : h.1.1.1 y = -torusHeightAt ξ.1 v.1 := by omega
    rw [hax, hyv] at hstep
    rw [abs_of_pos (by omega : 0 < torusHeightAt ξ.1 u.1 -
      -torusHeightAt ξ.1 v.1)] at hstep
    omega
  · intro hpos
    by_contra hneg
    have hx0 : h.1.1.1 x ≤ 0 := le_of_not_gt hneg
    rw [abs_of_pos hpos] at hby
    rw [abs_of_nonpos hx0] at hax
    have hxu : h.1.1.1 x = -torusHeightAt ξ.1 u.1 := by omega
    rw [hxu, hby] at hstep
    rw [abs_of_neg (by omega : -torusHeightAt ξ.1 u.1 -
      torusHeightAt ξ.1 v.1 < 0), neg_sub] at hstep
    omega

/-- Signs are constant along any positive-support path. -/
lemma fiber_positive_iff_of_reachable {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} (h : AbsoluteHeightFiber ξ)
    {u v : positiveSupport ξ} (huv : (positiveSupportGraph ξ).Reachable u v) :
    (0 < torusHeightAt h.1 u.1) ↔ (0 < torusHeightAt h.1 v.1) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at huv
  induction huv with
  | refl => rfl
  | tail huv hstep ih => exact ih.trans (fiber_positive_iff_of_adj h hstep)

/-- Extract the independent Boolean signs of a signed representative. -/
noncomputable def fiberSign {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} (h : AbsoluteHeightFiber ξ) :
    PositiveComponent ξ → Bool :=
  Quot.lift (fun u : positiveSupport ξ => decide (0 < torusHeightAt h.1 u.1)) (by
    intro u v huv
    rw [decide_eq_decide]
    exact fiber_positive_iff_of_reachable h huv)

@[simp] lemma fiberSign_mk {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} (h : AbsoluteHeightFiber ξ)
    (u : positiveSupport ξ) :
    fiberSign h ((positiveSupportGraph ξ).connectedComponentMk u) =
      decide (0 < torusHeightAt h.1 u.1) := rfl

lemma signedTorusHeight_at_positive {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (σ : PositiveComponent ξ → Bool)
    (u : positiveSupport ξ) :
    torusHeightAt (signedTorusHeight ξ σ) u.1 =
      componentSign σ ((positiveSupportGraph ξ).connectedComponentMk u) *
        torusHeightAt ξ.1 u.1 := by
  change signedHeightValue ξ σ (planeRepresentative u.1) = _
  unfold signedHeightValue
  have hu : 0 < torusHeightAt ξ.1 (vertexMod n (planeRepresentative u.1)) := by
    rw [vertexMod_planeRepresentative]
    exact u.2
  rw [dif_pos hu]
  have heq : (⟨vertexMod n (planeRepresentative u.1), hu⟩ : positiveSupport ξ) = u := by
    apply Subtype.ext
    exact vertexMod_planeRepresentative u.1
  have huval : torusHeightAt ξ.1 (vertexMod n (planeRepresentative u.1)) =
      torusHeightAt ξ.1 u.1 :=
    congrArg (torusHeightAt ξ.1) (vertexMod_planeRepresentative u.1)
  rw [heq, huval]

/-- Taking the signs of a reconstructed height returns the original sign
assignment on every connected component. -/
lemma fiberSign_fiberOfSign {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (σ : PositiveComponent ξ → Bool) :
    fiberSign (fiberOfSign ξ σ) = σ := by
  funext c
  refine SimpleGraph.ConnectedComponent.ind (fun u => ?_) c
  rw [fiberSign_mk]
  change decide (0 < torusHeightAt (signedTorusHeight ξ σ) u.1) =
    σ ((positiveSupportGraph ξ).connectedComponentMk u)
  rw [signedTorusHeight_at_positive]
  cases hs : σ ((positiveSupportGraph ξ).connectedComponentMk u)
  · have hu : 0 < torusHeightAt ξ.1 u.1 := u.2
    have hn : ¬ 0 < (-1 : ℤ) * torusHeightAt ξ.1 u.1 := by
      nlinarith
    have hsign : componentSign σ ((positiveSupportGraph ξ).connectedComponentMk u) = -1 := by
      simp [componentSign, hs]
    rw [hsign, decide_eq_false hn]
  · have hu : 0 < torusHeightAt ξ.1 u.1 := u.2
    have hp : 0 < (1 : ℤ) * torusHeightAt ξ.1 u.1 := by simpa using hu
    have hsign : componentSign σ ((positiveSupportGraph ξ).connectedComponentMk u) = 1 := by
      simp [componentSign, hs]
    rw [hsign, decide_eq_true hp]

/-- Reconstruction from the signs of any representative returns that
representative. -/
lemma signedTorusHeight_fiberSign {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} (h : AbsoluteHeightFiber ξ) :
    signedTorusHeight ξ (fiberSign h) = h.1 := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change signedHeightValue ξ (fiberSign h) x = h.1.1.1 x
  unfold signedHeightValue
  by_cases hx : 0 < torusHeightAt ξ.1 (vertexMod n x)
  · rw [dif_pos hx]
    let u : positiveSupport ξ := ⟨vertexMod n x, hx⟩
    change componentSign (fiberSign h) ((positiveSupportGraph ξ).connectedComponentMk u) *
      torusHeightAt ξ.1 u.1 = h.1.1.1 x
    have hc : componentSign (fiberSign h) ((positiveSupportGraph ξ).connectedComponentMk u) =
        (if decide (0 < torusHeightAt h.1 u.1) then (1 : ℤ) else -1) :=
      congrArg (fun b : Bool => if b then (1 : ℤ) else -1) (fiberSign_mk h u)
    rw [hc]
    have habs := fiber_abs_at h (vertexMod n x)
    have hux : u.1 = vertexMod n x := rfl
    by_cases hp : 0 < torusHeightAt h.1 (vertexMod n x)
    · have heq : torusHeightAt ξ.1 (vertexMod n x) =
          torusHeightAt h.1 (vertexMod n x) := by
        rw [← habs, abs_of_pos hp]
      have hpu : decide (0 < torusHeightAt h.1 u.1) = true := by
        apply decide_eq_true
        rwa [hux]
      simp only [hpu, if_true, one_mul]
      rw [hux, heq, torusHeightAt_vertexMod]
    · have heq : -torusHeightAt ξ.1 (vertexMod n x) =
          torusHeightAt h.1 (vertexMod n x) := by
        rw [← habs, abs_of_nonpos (le_of_not_gt hp)]
        simp
      have hpu : decide (0 < torusHeightAt h.1 u.1) = false := by
        apply decide_eq_false
        rwa [hux]
      simp only [hpu, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
      rw [hux, heq, torusHeightAt_vertexMod]
  · rw [dif_neg hx]
    have hz : torusHeightAt ξ.1 (vertexMod n x) = 0 :=
      le_antisymm (le_of_not_gt hx) (ξ.2 _)
    have habs := fiber_abs_at h (vertexMod n x)
    have hzero : torusHeightAt h.1 (vertexMod n x) = 0 := by
      apply abs_eq_zero.mp
      exact habs.trans hz
    rw [← torusHeightAt_vertexMod h.1 x, hzero]

/-- The exact DCHLRR sign-fiber equivalence on the finite torus. -/
noncomputable def absoluteHeightFiberEquiv {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) :
    AbsoluteHeightFiber ξ ≃ (PositiveComponent ξ → Bool) where
  toFun := fiberSign
  invFun := fiberOfSign ξ
  left_inv h := Subtype.ext (signedTorusHeight_fiberSign h)
  right_inv σ := fiberSign_fiberOfSign ξ σ

noncomputable instance absoluteHeightFiberFintype {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) : Fintype (AbsoluteHeightFiber ξ) :=
  Subtype.fintype _

/-- There are exactly `2^k` signed lifts, where `k` is the number of positive
ordinary-connectivity components on the torus quotient. -/
theorem card_absoluteHeightFiber {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) :
    Fintype.card (AbsoluteHeightFiber ξ) =
      2 ^ Fintype.card (PositiveComponent ξ) := by
  rw [Fintype.card_congr (absoluteHeightFiberEquiv ξ), Fintype.card_fun,
    Fintype.card_bool]

/-- Sum form of the fiber identity, suitable for a finite uniform expectation
calculation. -/
theorem sum_absoluteHeightFiber {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (F : TorusHeight n → ℝ) :
    (∑ h : AbsoluteHeightFiber ξ, F h.1) =
      ∑ σ : PositiveComponent ξ → Bool, F (signedTorusHeight ξ σ) := by
  apply Fintype.sum_equiv (absoluteHeightFiberEquiv ξ)
  intro h
  change F h.1 = F (signedTorusHeight ξ (fiberSign h))
  exact congrArg F (signedTorusHeight_fiberSign h).symm

end
end SquareIce.TorusLimit
