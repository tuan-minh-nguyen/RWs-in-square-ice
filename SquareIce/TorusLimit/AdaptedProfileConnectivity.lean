import SquareIce.TorusLimit.AdaptedProfileHeatBathConvergence

/-!
# Geometric connectivity of adapted absolute-profile fibres

For literal `AdaptedProfile n D`, every two profiles are joined by the actual
one-coordinate update graph.  The proof passes through their pointwise minimum.
If `ζ ≤ ξ` and the two profiles differ, choose a vertex with maximal `ξ`-value
among those with `ζ < ξ`.  Every torus neighbour has `ξ`-value `ξ v - 1`:
a higher neighbour would contradict either maximality or the Lipschitz
inequality for `ζ`.  Subtracting two at that vertex is therefore an actual
height update.  Parity gives `ζ v ≤ ξ v - 2`, and the literal extended-integer
interval constraints remain valid because the new value lies between the old
and target values.  A finite gap decreases strictly.

No local coupling, heat-bath convergence, CBC, or global comparison theorem is
asserted.  Irreducibility for a cofinal schedule is only the direct application
of the already checked generic graph-to-schedule theorem.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance adaptedProfileConnectivityPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- Equality of nonnegative periodic profiles from equality on torus vertices. -/
lemma nonnegativeProfile_ext_of_forall {n : ℕ} [NeZero n]
    {ξ ζ : NonnegativeTorusHeight n}
    (h : ∀ v : Vertex n, torusHeightAt ξ.1 v = torusHeightAt ζ.1 v) : ξ = ζ := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext x
  rw [← torusHeightAt_vertexMod ξ.1 x, ← torusHeightAt_vertexMod ζ.1 x]
  exact h (vertexMod n x)

/-- Equality of adapted profiles from equality on all torus vertices. -/
lemma adaptedProfile_ext_of_forall {n : ℕ} [NeZero n]
    {D : AdaptedBoundaryData n} {ξ ζ : AdaptedProfile n D}
    (h : ∀ v : Vertex n, torusHeightAt ξ.1.1 v = torusHeightAt ζ.1.1 v) : ξ = ζ := by
  apply Subtype.ext
  exact nonnegativeProfile_ext_of_forall h

/-- Literal interval constraints are stable between two compatible profiles. -/
lemma absoluteAdaptedCondition_of_between {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) {ρ ξ ζ : NonnegativeTorusHeight n}
    (hρ : AbsoluteAdaptedCondition D ρ) (hξ : AbsoluteAdaptedCondition D ξ)
    (hρζ : ∀ v, torusHeightAt ρ.1 v ≤ torusHeightAt ζ.1 v)
    (hζξ : ∀ v, torusHeightAt ζ.1 v ≤ torusHeightAt ξ.1 v) :
    AbsoluteAdaptedCondition D ζ := by
  intro v hv
  have hρv := hρ v hv
  have hξv := hξ v hv
  change D.lower v ≤ ((torusHeightAt ρ.1 v : ℤ) : EInt) ∧
    ((torusHeightAt ρ.1 v : ℤ) : EInt) ≤ D.upper v at hρv
  change D.lower v ≤ ((torusHeightAt ξ.1 v : ℤ) : EInt) ∧
    ((torusHeightAt ξ.1 v : ℤ) : EInt) ≤ D.upper v at hξv
  change D.lower v ≤ ((torusHeightAt ζ.1 v : ℤ) : EInt) ∧
    ((torusHeightAt ζ.1 v : ℤ) : EInt) ≤ D.upper v
  exact ⟨hρv.1.trans (WithBotTop.coe_le_coe.mpr (hρζ v)),
    (WithBotTop.coe_le_coe.mpr (hζξ v)).trans hξv.2⟩

/-- The pointwise minimum of two actual adapted profiles, including its exact
interval proof. -/
def adaptedProfileInf {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    (ξ ζ : AdaptedProfile n D) : AdaptedProfile n D where
  val := ξ.1 ⊓ ζ.1
  property := by
    intro v hv
    change min (torusHeightAt ξ.1.1 v) (torusHeightAt ζ.1.1 v) ∈ D.κ v
    rcases min_choice (torusHeightAt ξ.1.1 v) (torusHeightAt ζ.1.1 v) with h | h
    · rw [h]
      exact ξ.2 v hv
    · rw [h]
      exact ζ.2 v hv

@[simp] lemma adaptedProfileInf_at {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (ξ ζ : AdaptedProfile n D) (v : Vertex n) :
    torusHeightAt (adaptedProfileInf D ξ ζ).1.1 v =
      min (torusHeightAt ξ.1.1 v) (torusHeightAt ζ.1.1 v) := rfl

/-- A profile of value at least two cannot change the normalized origin. -/
lemma vertex_ne_origin_of_two_le {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) {v : Vertex n}
    (hv : 2 ≤ torusHeightAt ξ.1 v) : v ≠ vertexMod n 0 := by
  intro hv0
  have hz : torusHeightAt ξ.1 v = 0 := by
    rw [hv0, torusHeightAt_vertexMod]
    exact ξ.1.1.2.1
  omega

/-- Subtract two on exactly one torus vertex class. -/
def loweredHeightValue {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n) (x : Lattice) : ℤ :=
  ξ.1.1.1 x - if vertexMod n x = v then 2 else 0

lemma loweredHeightValue_period {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n) (x z : Lattice)
    (hz : vertexMod n z = 0) :
    loweredHeightValue ξ v (x + z) = loweredHeightValue ξ v x := by
  have hm : vertexMod n (x + z) = vertexMod n x := by
    rw [vertexMod_add, hz, add_zero]
  unfold loweredHeightValue
  rw [torusHeight_apply_of_vertexMod_eq n hm, hm]

/-- The explicit one-site lowering is a periodic normalized height when every
neighbour is exactly one below the value at the selected vertex. -/
def loweredTorusHeight {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (hv : 2 ≤ torusHeightAt ξ.1 v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt ξ.1 w = torusHeightAt ξ.1 v - 1) : TorusHeight n where
  val :=
    { val := loweredHeightValue ξ v
      property := by
        have h0 := vertex_ne_origin_of_two_le ξ hv
        constructor
        · simp [loweredHeightValue, Ne.symm h0, ξ.1.1.2.1]
        · intro x y hxy
          have hstep := ξ.1.1.2.2 x y hxy
          by_cases hx : vertexMod n x = v
          · by_cases hy : vertexMod n y = v
            · simpa only [loweredHeightValue, if_pos hx, if_pos hy,
                sub_sub_sub_cancel_right] using hstep
            · have hxval : ξ.1.1.1 x = torusHeightAt ξ.1 v := by
                rw [← torusHeightAt_vertexMod ξ.1 x, hx]
              have hyval : ξ.1.1.1 y = torusHeightAt ξ.1 v - 1 := by
                rw [← torusHeightAt_vertexMod ξ.1 y]
                apply hnbr (vertexMod n y)
                exact ⟨hy, y, x, adjacent_swap hxy, rfl, hx⟩
              simp [loweredHeightValue, hx, hy, hxval, hyval]
          · by_cases hy : vertexMod n y = v
            · have hyval : ξ.1.1.1 y = torusHeightAt ξ.1 v := by
                rw [← torusHeightAt_vertexMod ξ.1 y, hy]
              have hxval : ξ.1.1.1 x = torusHeightAt ξ.1 v - 1 := by
                rw [← torusHeightAt_vertexMod ξ.1 x]
                apply hnbr (vertexMod n x)
                exact ⟨hx, x, y, hxy, rfl, hy⟩
              simp [loweredHeightValue, hx, hy, hxval, hyval]
            · simpa [loweredHeightValue, hx, hy] using hstep }
  property x := by
    constructor
    · apply loweredHeightValue_period
      simp [vertexMod]
    · apply loweredHeightValue_period
      simp [vertexMod]

@[simp] lemma loweredTorusHeight_apply {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (hv : 2 ≤ torusHeightAt ξ.1 v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt ξ.1 w = torusHeightAt ξ.1 v - 1) (x : Lattice) :
    (loweredTorusHeight ξ v hv hnbr).1.1 x = loweredHeightValue ξ v x := rfl

/-- The explicit one-site lowering as a nonnegative profile. -/
def loweredNonnegativeTorusHeight {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (hv : 2 ≤ torusHeightAt ξ.1 v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt ξ.1 w = torusHeightAt ξ.1 v - 1) :
    NonnegativeTorusHeight n :=
  ⟨loweredTorusHeight ξ v hv hnbr, fun x => by
    change 0 ≤ loweredHeightValue ξ v x
    by_cases hx : vertexMod n x = v
    · have hxval : ξ.1.1.1 x = torusHeightAt ξ.1 v := by
        rw [← torusHeightAt_vertexMod ξ.1 x, hx]
      simp [loweredHeightValue, hx, hxval, hv]
    · simp [loweredHeightValue, hx, ξ.2 x]⟩

@[simp] lemma loweredNonnegativeTorusHeight_at {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v u : Vertex n)
    (hv : 2 ≤ torusHeightAt ξ.1 v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt ξ.1 w = torusHeightAt ξ.1 v - 1) :
    torusHeightAt (loweredNonnegativeTorusHeight ξ v hv hnbr).1 u =
      torusHeightAt ξ.1 u - if u = v then 2 else 0 := by
  change loweredHeightValue ξ v (planeRepresentative u) = _
  simp [loweredHeightValue, torusHeightAt]

@[simp] lemma loweredNonnegativeTorusHeight_at_self {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (hv : 2 ≤ torusHeightAt ξ.1 v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt ξ.1 w = torusHeightAt ξ.1 v - 1) :
    torusHeightAt (loweredNonnegativeTorusHeight ξ v hv hnbr).1 v =
      torusHeightAt ξ.1 v - 2 := by simp

lemma loweredNonnegativeTorusHeight_at_of_ne {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v u : Vertex n) (hu : u ≠ v)
    (hv : 2 ≤ torusHeightAt ξ.1 v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt ξ.1 w = torusHeightAt ξ.1 v - 1) :
    torusHeightAt (loweredNonnegativeTorusHeight ξ v hv hnbr).1 u =
      torusHeightAt ξ.1 u := by simp [hu]

/-- Total integer excess of one profile over another on the finite torus. -/
def nonnegativeProfileGap {n : ℕ} [NeZero n]
    (ξ ζ : NonnegativeTorusHeight n) : ℕ :=
  ∑ v : Vertex n, (torusHeightAt ξ.1 v - torusHeightAt ζ.1 v).toNat

/-- Reverse a static adapted-update path using symmetry of every literal
one-coordinate fibre. -/
lemma adaptedProfile_updatePath_reverse {n : ℕ} [NeZero n]
    {D : AdaptedBoundaryData n} {ξ ζ : AdaptedProfile n D}
    (h : Relation.ReflTransGen (UpdateEdge (AdaptedProfileSameOutside D)) ξ ζ) :
    Relation.ReflTransGen (UpdateEdge (AdaptedProfileSameOutside D)) ζ ξ := by
  induction h with
  | refl => exact .refl
  | @tail η θ hξη hηθ ih =>
      rcases hηθ with ⟨v, hv⟩
      exact Relation.ReflTransGen.head
        ⟨v, AdaptedProfileSameOutside.symm hv⟩ ih

/-- Every ordered pair of actual adapted profiles is joined by explicit valid
unit-edge updates, lowering the first profile to the second. -/
theorem adaptedProfile_updatePath_to_lower {n : ℕ} [NeZero n]
    {D : AdaptedBoundaryData n} (ξ ζ : AdaptedProfile n D)
    (hle : ∀ v, torusHeightAt ζ.1.1 v ≤ torusHeightAt ξ.1.1 v) :
    Relation.ReflTransGen (UpdateEdge (AdaptedProfileSameOutside D)) ξ ζ := by
  by_cases heq : ξ = ζ
  · subst ζ
    exact .refl
  · have hex : ∃ v : Vertex n, torusHeightAt ζ.1.1 v < torusHeightAt ξ.1.1 v := by
      by_contra hn
      push Not at hn
      exact heq (adaptedProfile_ext_of_forall
        (fun v => le_antisymm (hn v) (hle v)))
    let S : Finset (Vertex n) := Finset.univ.filter
      (fun v => torusHeightAt ζ.1.1 v < torusHeightAt ξ.1.1 v)
    have hS : S.Nonempty := by
      rcases hex with ⟨v, hv⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S
      (fun w => torusHeightAt ξ.1.1 w) hS
    have hvlt : torusHeightAt ζ.1.1 v < torusHeightAt ξ.1.1 v :=
      (Finset.mem_filter.mp hvS).2
    have hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
        torusHeightAt ξ.1.1 w = torusHeightAt ξ.1.1 v - 1 := by
      intro w hwv
      have habsξ : |torusHeightAt ξ.1.1 v - torusHeightAt ξ.1.1 w| = 1 :=
        (abs_sub_comm _ _).trans (abs_torusHeightAt_adj ξ.1.1 hwv)
      rcases eq_sub_one_or_add_one_of_abs_sub_eq_one habsξ with hw | hw
      · exact hw
      · exfalso
        by_cases hwlt : torusHeightAt ζ.1.1 w < torusHeightAt ξ.1.1 w
        · have hwle := hvmax w (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hwlt⟩)
          omega
        · have hweq : torusHeightAt ξ.1.1 w = torusHeightAt ζ.1.1 w :=
            le_antisymm (le_of_not_gt hwlt) (hle w)
          have habsζ : |torusHeightAt ζ.1.1 v - torusHeightAt ζ.1.1 w| = 1 :=
            (abs_sub_comm _ _).trans (abs_torusHeightAt_adj ζ.1.1 hwv)
          rcases eq_sub_one_or_add_one_of_abs_sub_eq_one habsζ with hζ | hζ <;>
            omega
    have hparity : torusHeightAt ξ.1.1 v ≡ torusHeightAt ζ.1.1 v [ZMOD 2] :=
      (height_modEq_two ξ.1.1.1.2.1 ξ.1.1.1.2.2 (planeRepresentative v)).trans
        (height_modEq_two ζ.1.1.1.2.1 ζ.1.1.1.2.2 (planeRepresentative v)).symm
    have hvge2 : torusHeightAt ζ.1.1 v ≤ torusHeightAt ξ.1.1 v - 2 := by
      change torusHeightAt ξ.1.1 v % 2 = torusHeightAt ζ.1.1 v % 2 at hparity
      omega
    have hv2 : 2 ≤ torusHeightAt ξ.1.1 v := by
      have hnonneg : 0 ≤ torusHeightAt ζ.1.1 v := ζ.1.2 (planeRepresentative v)
      omega
    let η₀ : NonnegativeTorusHeight n := loweredNonnegativeTorusHeight ξ.1 v hv2 hnbr
    have hη₀self : torusHeightAt η₀.1 v = torusHeightAt ξ.1.1 v - 2 := by
      exact loweredNonnegativeTorusHeight_at_self ξ.1 v hv2 hnbr
    have hη₀off : ∀ u, u ≠ v → torusHeightAt η₀.1 u = torusHeightAt ξ.1.1 u := by
      intro u hu
      exact loweredNonnegativeTorusHeight_at_of_ne ξ.1 v u hu hv2 hnbr
    have hζη : ∀ u, torusHeightAt ζ.1.1 u ≤ torusHeightAt η₀.1 u := by
      intro u
      by_cases hu : u = v
      · subst u
        rw [hη₀self]
        exact hvge2
      · rw [hη₀off u hu]
        exact hle u
    have hηξ : ∀ u, torusHeightAt η₀.1 u ≤ torusHeightAt ξ.1.1 u := by
      intro u
      by_cases hu : u = v
      · subst u
        rw [hη₀self]
        omega
      · rw [hη₀off u hu]
    let η : AdaptedProfile n D := ⟨η₀,
      absoluteAdaptedCondition_of_between D ζ.2 ξ.2 hζη hηξ⟩
    have hout : AdaptedProfileSameOutside D v ξ η := by
      intro u hu
      exact (hη₀off u hu).symm
    have hpath : Relation.ReflTransGen (UpdateEdge (AdaptedProfileSameOutside D)) η ζ :=
      adaptedProfile_updatePath_to_lower η ζ hζη
    exact Relation.ReflTransGen.head ⟨v, hout⟩ hpath
termination_by nonnegativeProfileGap ξ.1 ζ.1
decreasing_by
  apply Finset.sum_lt_sum
  · intro u _hu
    apply Int.toNat_le_toNat
    exact sub_le_sub_right (hηξ u) _
  · refine ⟨v, Finset.mem_univ _, ?_⟩
    apply (Int.toNat_lt_toNat (show 0 < torusHeightAt ξ.1.1 v - torusHeightAt ζ.1.1 v by
      omega)).2
    change torusHeightAt η₀.1 v - torusHeightAt ζ.1.1 v <
      torusHeightAt ξ.1.1 v - torusHeightAt ζ.1.1 v
    rw [hη₀self]
    omega

/-- **Geometric connectivity of the literal adapted-profile update graph.** -/
theorem adaptedProfile_updateConnected {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) : UpdateConnected (AdaptedProfileSameOutside D) := by
  intro ξ ζ
  let μ : AdaptedProfile n D := adaptedProfileInf D ξ ζ
  have hμξ : ∀ v, torusHeightAt μ.1.1 v ≤ torusHeightAt ξ.1.1 v := by
    intro v
    change min (torusHeightAt ξ.1.1 v) (torusHeightAt ζ.1.1 v) ≤ torusHeightAt ξ.1.1 v
    exact min_le_left _ _
  have hμζ : ∀ v, torusHeightAt μ.1.1 v ≤ torusHeightAt ζ.1.1 v := by
    intro v
    change min (torusHeightAt ξ.1.1 v) (torusHeightAt ζ.1.1 v) ≤ torusHeightAt ζ.1.1 v
    exact min_le_right _ _
  exact (adaptedProfile_updatePath_to_lower ξ μ hμξ).trans
    (adaptedProfile_updatePath_reverse (adaptedProfile_updatePath_to_lower ζ μ hμζ))

/-- Any cofinal coordinate schedule is irreducible on the actual adapted
profile fibres.  This is only the generic static-graph consequence. -/
theorem adaptedProfile_updateIrreducible_of_cofinalSchedule {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) {schedule : ℕ → Vertex n}
    (hfair : CofinalSchedule schedule) :
    UpdateIrreducible schedule (AdaptedProfileSameOutside D) := by
  exact updateIrreducible_of_cofinalSchedule_of_updateConnected
    (AdaptedProfileSameOutside.refl D) hfair (adaptedProfile_updateConnected D)

end
end SquareIce.TorusLimit
