import SquareIce.TorusLimit.TorusSignFiberEquivalence

/-!
# Absolute-height fibers with positive boundary wiring

Original Lean formalization by Open Math OS swarm member `m4`, Apache-2.0.
For a prescribed nonnegative absolute-height profile `ξ` and a set `B` of
vertices on which `ξ` is strictly positive, this module identifies the signed
lifts that are positive on `B` with independent signs on precisely those
positive-support components avoiding `B`.  Components meeting `B` are wired to
the positive sign.  This is the finite-torus form of DCHLRR's `B_pos` clause in
arXiv:1911.00092v2, Proposition 2.2.  The profile `ξ` is the explicit symmetric
(`B_sym`) conditioning data on the remaining vertices.

No CBC, FKG, crossing estimate, or logarithmic moment estimate is asserted.
-/

open scoped BigOperators
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A positive component is boundary-wired when it contains a vertex of `B`. -/
def ComponentTouches {n : ℕ} (ξ : NonnegativeTorusHeight n)
    (B : Set (Vertex n)) (c : PositiveComponent ξ) : Prop :=
  ∃ u : positiveSupport ξ, u.1 ∈ B ∧
    (positiveSupportGraph ξ).connectedComponentMk u = c

/-- The components whose signs remain free after positive boundary wiring. -/
abbrev FreeComponent {n : ℕ} (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n)) :=
  {c : PositiveComponent ξ // ¬ ComponentTouches ξ B c}

/-- Extend a free-component sign assignment by forcing every boundary-wired
component to the positive (`true`) sign. -/
noncomputable def extendBoundarySign {n : ℕ}
    {ξ : NonnegativeTorusHeight n} {B : Set (Vertex n)}
    (τ : FreeComponent ξ B → Bool) : PositiveComponent ξ → Bool :=
  fun c => if hc : ComponentTouches ξ B c then true else τ ⟨c, hc⟩

@[simp] lemma extendBoundarySign_of_touches {n : ℕ}
    {ξ : NonnegativeTorusHeight n} {B : Set (Vertex n)}
    (τ : FreeComponent ξ B → Bool) {c : PositiveComponent ξ}
    (hc : ComponentTouches ξ B c) : extendBoundarySign τ c = true := by
  simp [extendBoundarySign, hc]

@[simp] lemma extendBoundarySign_of_free {n : ℕ}
    {ξ : NonnegativeTorusHeight n} {B : Set (Vertex n)}
    (τ : FreeComponent ξ B → Bool) (c : FreeComponent ξ B) :
    extendBoundarySign τ c.1 = τ c := by
  simp [extendBoundarySign, c.2]

/-- Signed representatives of an absolute height that are strictly positive on
an explicit positive-boundary set. -/
abbrev BoundaryHeightFiber {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n)) :=
  {h : AbsoluteHeightFiber ξ // ∀ u ∈ B, 0 < torusHeightAt h.1 u}

/-- Signs only on the components avoiding the positive boundary. -/
noncomputable abbrev boundarySign {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {B : Set (Vertex n)}
    (h : BoundaryHeightFiber ξ B) : FreeComponent ξ B → Bool :=
  fun c => fiberSign h.1 c.1

lemma fiberSign_eq_true_of_touches {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {B : Set (Vertex n)}
    (h : BoundaryHeightFiber ξ B) {c : PositiveComponent ξ}
    (hc : ComponentTouches ξ B c) : fiberSign h.1 c = true := by
  obtain ⟨u, hu, rfl⟩ := hc
  rw [fiberSign_mk]
  exact decide_eq_true (h.2 u.1 hu)

/-- Reconstruct a positively wired lift from its free signs.  The hypothesis is
exact compatibility of the absolute profile with strict positivity on `B`. -/
noncomputable abbrev boundaryFiberOfSign {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (τ : FreeComponent ξ B → Bool) : BoundaryHeightFiber ξ B := by
  let σ : PositiveComponent ξ → Bool := extendBoundarySign τ
  refine ⟨fiberOfSign ξ σ, ?_⟩
  intro b hb
  have hξ : 0 < torusHeightAt ξ.1 b := hB b hb
  let u : positiveSupport ξ := ⟨b, hξ⟩
  change 0 < torusHeightAt (signedTorusHeight ξ σ) u.1
  rw [signedTorusHeight_at_positive]
  have ht : ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u) :=
    ⟨u, hb, rfl⟩
  have hs : σ ((positiveSupportGraph ξ).connectedComponentMk u) = true :=
    extendBoundarySign_of_touches τ ht
  simp [componentSign, hs]
  exact hξ

/-- The `B_pos`-restricted DCHLRR sign-fiber equivalence. -/
noncomputable def boundaryHeightFiberEquiv {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) :
    BoundaryHeightFiber ξ B ≃ (FreeComponent ξ B → Bool) where
  toFun := boundarySign
  invFun := boundaryFiberOfSign ξ B hB
  left_inv h := by
    apply Subtype.ext
    change fiberOfSign ξ (extendBoundarySign (boundarySign h)) = h.1
    apply (absoluteHeightFiberEquiv ξ).injective
    change fiberSign (fiberOfSign ξ (extendBoundarySign (boundarySign h))) =
      fiberSign h.1
    rw [fiberSign_fiberOfSign]
    funext c
    by_cases hc : ComponentTouches ξ B c
    · rw [extendBoundarySign_of_touches _ hc]
      exact (fiberSign_eq_true_of_touches h hc).symm
    · have hf : extendBoundarySign (boundarySign h) c = boundarySign h ⟨c, hc⟩ :=
        extendBoundarySign_of_free (boundarySign h) ⟨c, hc⟩
      exact hf
  right_inv τ := by
    funext c
    change fiberSign (fiberOfSign ξ (extendBoundarySign τ)) c.1 = τ c
    rw [fiberSign_fiberOfSign]
    exact extendBoundarySign_of_free τ c

noncomputable instance boundaryHeightFiberFintype {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n)) :
    Fintype (BoundaryHeightFiber ξ B) :=
  Subtype.fintype _

/-- With `B_pos` fixed by `B`, exactly `2^k` lifts remain, where `k` counts
only positive components avoiding `B`. -/
theorem card_boundaryHeightFiber {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) :
    Fintype.card (BoundaryHeightFiber ξ B) =
      2 ^ Fintype.card (FreeComponent ξ B) := by
  rw [Fintype.card_congr (boundaryHeightFiberEquiv ξ B hB), Fintype.card_fun,
    Fintype.card_bool]

/-- Sum form of the positively wired fiber identity. -/
theorem sum_boundaryHeightFiber {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (F : TorusHeight n → ℝ) :
    (∑ h : BoundaryHeightFiber ξ B, F h.1.1) =
      ∑ τ : FreeComponent ξ B → Bool,
        F (signedTorusHeight ξ (extendBoundarySign τ)) := by
  apply Fintype.sum_equiv (boundaryHeightFiberEquiv ξ B hB)
  intro h
  exact congrArg (fun k : BoundaryHeightFiber ξ B => F k.1.1)
    ((boundaryHeightFiberEquiv ξ B hB).left_inv h).symm

end
end SquareIce.TorusLimit
