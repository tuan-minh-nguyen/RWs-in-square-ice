import SquareIce.Probability.RaySpinkaFinite
import SquareIce.TorusLimit.ActualComponentPotentialValues

/-!
# Ray--Spinka Section 3.1: alternating finite boundary conditions

This module proves the finite alternating-boundary height/colouring dictionary.
The finite colouring law is the existing `squareLatticeUniformLaw`; no new
infinite-volume or Bernoulli-law assertion is made.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.FiniteAlternating

open SquareIce SquareIce.RaySpinka

/-- Connectivity by nearest-neighbour paths which remain in a prescribed set. -/
def VertexConnected (S : Set (ℤ × ℤ)) : Prop :=
  S.Nonempty ∧ ∀ v ∈ S, ∀ w ∈ S,
    Relation.ReflTransGen
      (fun a b => ColoringAdjacent a b ∧ a ∈ S ∧ b ∈ S) v w

/-- The source's finite simply connectedness: both `D` and its complement are
nearest-neighbour connected (and nonempty). Finiteness is carried by `D`. -/
structure FiniteSimplyConnected (D : Finset (ℤ × ℤ)) : Prop where
  domain : VertexConnected (D : Set (ℤ × ℤ))
  complement : VertexConnected ((D : Set (ℤ × ℤ))ᶜ)

private lemma coloringAdjacent_symm {v w : ℤ × ℤ}
    (h : ColoringAdjacent v w) : ColoringAdjacent w v := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

/-- The standard integer height having values `0` and `1` on the even and odd
sublattices respectively. -/
noncomputable def parityHeight (v : ℤ × ℤ) : ℤ := by
  classical
  exact if EvenVertex v then 0 else 1

@[simp] private lemma parityHeight_cast (v : ℤ × ℤ) :
    (parityHeight v : ZMod 3) = alternatingColor 0 1 v := by
  classical
  by_cases hv : EvenVertex v <;> simp [parityHeight, alternatingColor, hv]

private lemma parityHeight_abs_sub_of_adjacent {v w : ℤ × ℤ}
    (hvw : ColoringAdjacent v w) : |parityHeight v - parityHeight w| = 1 := by
  classical
  have hp := evenVertex_iff_not_of_adjacent hvw
  by_cases hv : EvenVertex v
  · have hw : ¬ EvenVertex w := hp.mp hv
    simp [parityHeight, hv, hw]
  · have hw : EvenVertex w := by
      by_contra hnw
      exact hv (hp.mpr hnw)
    simp [parityHeight, hv, hw]

private lemma parityHeight_isHeight : IsHeight parityHeight := by
  rw [isHeight_iff_adjacent]
  intro v w hvw
  exact parityHeight_abs_sub_of_adjacent hvw

private lemma mem_internalBoundary_of_adjacent_not_mem {D : Finset (ℤ × ℤ)}
    {v w : ℤ × ℤ} (hv : v ∈ D) (hw : w ∉ D)
    (hvw : ColoringAdjacent v w) :
    (⟨v, hv⟩ : D) ∈ internalBoundary D := by
  rw [mem_internalBoundary]
  rcases hvw with h | h | h | h
  · exact Or.inl (by simpa [← h] using hw)
  · refine Or.inr (Or.inr (Or.inl ?_))
    have he : west v = w := by
      rw [← h]
      simp [west, east]
    simpa [he] using hw
  · exact Or.inr (Or.inl (by simpa [← h] using hw))
  · refine Or.inr (Or.inr (Or.inr ?_))
    have he : south v = w := by
      rw [← h]
      simp [south, north]
    simpa [he] using hw

private lemma frozen_eq_alternating {D : Finset (ℤ × ℤ)}
    (c : Coloring (squareLatticeModel D 0 1)) (v : D)
    (hv : v ∈ internalBoundary D) :
    c.1 v = alternatingColor 0 1 v.1 := c.2.2 v hv

/-- Extend a finite alternating-boundary colouring by the alternating colouring
outside the domain. -/
private noncomputable def extendColor {D : Finset (ℤ × ℤ)}
    (c : Coloring (squareLatticeModel D 0 1)) (v : ℤ × ℤ) : ZMod 3 := by
  classical
  exact if hv : v ∈ D then c.1 ⟨v, hv⟩ else alternatingColor 0 1 v

@[simp] private lemma extendColor_of_mem {D : Finset (ℤ × ℤ)}
    (c : Coloring (squareLatticeModel D 0 1)) {v : ℤ × ℤ} (hv : v ∈ D) :
    extendColor c v = c.1 ⟨v, hv⟩ := by simp [extendColor, hv]

@[simp] private lemma extendColor_of_not_mem {D : Finset (ℤ × ℤ)}
    (c : Coloring (squareLatticeModel D 0 1)) {v : ℤ × ℤ} (hv : v ∉ D) :
    extendColor c v = alternatingColor 0 1 v := by simp [extendColor, hv]

private lemma extendColor_proper {D : Finset (ℤ × ℤ)}
    (c : Coloring (squareLatticeModel D 0 1)) : IsProperColoring (extendColor c) := by
  classical
  rw [isProperColoring_iff_adjacent]
  intro v w hvw
  by_cases hv : v ∈ D <;> by_cases hw : w ∈ D
  · rw [extendColor_of_mem c hv, extendColor_of_mem c hw]
    exact c.2.1 ⟨v, hv⟩ ⟨w, hw⟩ hvw
  · rw [extendColor_of_mem c hv, extendColor_of_not_mem c hw]
    rw [frozen_eq_alternating c ⟨v, hv⟩
      (mem_internalBoundary_of_adjacent_not_mem hv hw hvw)]
    exact alternatingColor_ne_of_adjacent (by decide) hvw
  · rw [extendColor_of_not_mem c hv, extendColor_of_mem c hw]
    rw [frozen_eq_alternating c ⟨w, hw⟩
      (mem_internalBoundary_of_adjacent_not_mem hw hv
        (coloringAdjacent_symm hvw))]
    exact alternatingColor_ne_of_adjacent (by decide) hvw
  · rw [extendColor_of_not_mem c hv, extendColor_of_not_mem c hw]
    exact alternatingColor_ne_of_adjacent (by decide) hvw

/-- A fixed vertex outside a finite subset of the infinite lattice. -/
private noncomputable def exteriorAnchor (D : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  Classical.choose (Infinite.exists_notMem_finset D)

private lemma exteriorAnchor_not_mem (D : Finset (ℤ × ℤ)) :
    exteriorAnchor D ∉ D := Classical.choose_spec (Infinite.exists_notMem_finset D)

private lemma isHeight_translate {h : ℤ × ℤ → ℤ} (hh : IsHeight h)
    (a : ℤ × ℤ) : IsHeight (fun v => h (v + a)) := by
  intro v
  have H := hh (v + a)
  have he : east v + a = east (v + a) := by
    apply Prod.ext <;> simp [east, add_assoc, add_comm]
  have hn : north v + a = north (v + a) := by
    apply Prod.ext <;> simp [north, add_assoc, add_comm]
  constructor
  · change |h (east v + a) - h (v + a)| = 1
    rw [he]
    exact H.1
  · change |h (north v + a) - h (v + a)| = 1
    rw [hn]
    exact H.2

private lemma isProperColoring_translate {c : ℤ × ℤ → ZMod 3}
    (hc : IsProperColoring c) (a : ℤ × ℤ) :
    IsProperColoring (fun v => c (v + a)) := by
  intro v
  have H := hc (v + a)
  have he : east v + a = east (v + a) := by
    apply Prod.ext <;> simp [east, add_assoc, add_comm]
  have hn : north v + a = north (v + a) := by
    apply Prod.ext <;> simp [north, add_assoc, add_comm]
  constructor
  · change c (east v + a) ≠ c (v + a)
    rw [he]
    exact H.1
  · change c (north v + a) ≠ c (v + a)
    rw [hn]
    exact H.2

/-- The existing two-axis lift, with its anchor moved from the origin to an
arbitrary lattice vertex. -/
private noncomputable def liftAt (c : ℤ × ℤ → ZMod 3) (a : ℤ × ℤ) (h₀ : ℤ)
    (v : ℤ × ℤ) : ℤ := lift (fun u => c (u + a)) h₀ (v - a)

private lemma liftAt_isHeight (c : ℤ × ℤ → ZMod 3)
    (hc : IsProperColoring c) (a : ℤ × ℤ) (h₀ : ℤ) :
    IsHeight (liftAt c a h₀) := by
  have hc' := isProperColoring_translate hc a
  have H := lift_isHeight (fun u => c (u + a)) hc' h₀
  unfold liftAt
  simpa only [sub_eq_add_neg] using isHeight_translate H (-a)

@[simp] private lemma liftAt_anchor (c : ℤ × ℤ → ZMod 3)
    (a : ℤ × ℤ) (h₀ : ℤ) : liftAt c a h₀ a = h₀ := by
  change lift (fun u => c (u + a)) h₀ (a - a) = h₀
  rw [show a - a = (0, 0) by abel]
  exact lift_origin _ _

private lemma liftAt_color (c : ℤ × ℤ → ZMod 3)
    (hc : IsProperColoring c) (a : ℤ × ℤ) (h₀ : ℤ)
    (hanchor : (h₀ : ZMod 3) = c a) (v : ℤ × ℤ) :
    (liftAt c a h₀ v : ZMod 3) = c v := by
  have hc' := isProperColoring_translate hc a
  have hanchor' : (h₀ : ZMod 3) = (fun u => c (u + a)) 0 := by
    simpa using hanchor
  have H := lift_color (fun u => c (u + a)) hc' h₀ hanchor' (v - a)
  simpa [liftAt] using H

private lemma height_ext_of_mod_three_at {h₁ h₂ : ℤ × ℤ → ℤ}
    (hh₁ : IsHeight h₁) (hh₂ : IsHeight h₂)
    (hcolor : ∀ v, (h₁ v : ZMod 3) = (h₂ v : ZMod 3))
    (a : ℤ × ℤ) (ha : h₁ a = h₂ a) : h₁ = h₂ := by
  have ht₁ := isHeight_translate hh₁ a
  have ht₂ := isHeight_translate hh₂ a
  have ha' : (fun v => h₁ (v + a)) 0 = (fun v => h₂ (v + a)) 0 := by
    simpa using ha
  have heq := height_ext_of_mod_three ht₁ ht₂
    (fun v => hcolor (v + a)) ha'
  funext v
  have H := congrFun heq (v - a)
  simpa using H

/-- Equality propagates across one edge for two heights having the same colours
at its endpoints. -/
private lemma height_eq_of_adjacent {h₁ h₂ : ℤ × ℤ → ℤ}
    (hh₁ : IsHeight h₁) (hh₂ : IsHeight h₂) {v w : ℤ × ℤ}
    (hvw : ColoringAdjacent v w)
    (hcv : (h₁ v : ZMod 3) = (h₂ v : ZMod 3))
    (hcw : (h₁ w : ZMod 3) = (h₂ w : ZMod 3))
    (hv : h₁ v = h₂ v) : h₁ w = h₂ w := by
  rcases hvw with h | h | h | h
  · subst w
    have hi : h₁ (east v) - h₁ v = h₂ (east v) - h₂ v :=
      eq_of_abs_one_of_cast_eq (hh₁ v).1 (hh₂ v).1 (by
        simp only [Int.cast_sub, hcv, hcw])
    linarith
  · subst v
    have hi : h₁ (east w) - h₁ w = h₂ (east w) - h₂ w :=
      eq_of_abs_one_of_cast_eq (hh₁ w).1 (hh₂ w).1 (by
        simp only [Int.cast_sub, hcv, hcw])
    linarith
  · subst w
    have hi : h₁ (north v) - h₁ v = h₂ (north v) - h₂ v :=
      eq_of_abs_one_of_cast_eq (hh₁ v).2 (hh₂ v).2 (by
        simp only [Int.cast_sub, hcv, hcw])
    linarith
  · subst v
    have hi : h₁ (north w) - h₁ w = h₂ (north w) - h₂ w :=
      eq_of_abs_one_of_cast_eq (hh₁ w).2 (hh₂ w).2 (by
        simp only [Int.cast_sub, hcv, hcw])
    linarith

/-- The full-plane height attached to a finite alternating-boundary colouring,
normalized to the standard parity height at a fixed exterior vertex. -/
private noncomputable def liftedHeight (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) : ℤ × ℤ → ℤ :=
  liftAt (extendColor c) (exteriorAnchor D) (parityHeight (exteriorAnchor D))

private lemma liftedHeight_isHeight (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) : IsHeight (liftedHeight D c) :=
  liftAt_isHeight _ (extendColor_proper c) _ _

private lemma liftedHeight_anchor_cast (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) :
    (parityHeight (exteriorAnchor D) : ZMod 3) = extendColor c (exteriorAnchor D) := by
  rw [parityHeight_cast, extendColor_of_not_mem c (exteriorAnchor_not_mem D)]

@[simp] private lemma liftedHeight_anchor (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) :
    liftedHeight D c (exteriorAnchor D) = parityHeight (exteriorAnchor D) :=
  liftAt_anchor _ _ _

private lemma liftedHeight_color (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) (v : ℤ × ℤ) :
    (liftedHeight D c v : ZMod 3) = extendColor c v :=
  liftAt_color _ (extendColor_proper c) _ _ (liftedHeight_anchor_cast D c) v

private lemma liftedHeight_exterior {D : Finset (ℤ × ℤ)}
    (hD : FiniteSimplyConnected D)
    (c : Coloring (squareLatticeModel D 0 1))
    {v : ℤ × ℤ} (hv : v ∉ D) : liftedHeight D c v = parityHeight v := by
  have ha : exteriorAnchor D ∈ ((D : Set (ℤ × ℤ))ᶜ) := by
    simpa using exteriorAnchor_not_mem D
  have hv' : v ∈ ((D : Set (ℤ × ℤ))ᶜ) := by simpa using hv
  have path := hD.complement.2 _ ha _ hv'
  clear hv hv'
  induction path with
  | refl => exact liftedHeight_anchor D c
  | tail p h ih =>
      apply height_eq_of_adjacent (liftedHeight_isHeight D c)
        parityHeight_isHeight h.1
      · rw [liftedHeight_color,
          extendColor_of_not_mem c (by simpa using h.2.1), parityHeight_cast]
      · rw [liftedHeight_color,
          extendColor_of_not_mem c (by simpa using h.2.2), parityHeight_cast]
      · exact ih

private lemma liftedHeight_eq_parity_of_adjacent_not_mem
    {D : Finset (ℤ × ℤ)} (hD : FiniteSimplyConnected D)
    (c : Coloring (squareLatticeModel D 0 1)) {v w : ℤ × ℤ}
    (hv : v ∈ D) (hb : (⟨v, hv⟩ : D) ∈ internalBoundary D)
    (hw : w ∉ D) (hvw : ColoringAdjacent v w) :
    liftedHeight D c v = parityHeight v := by
  apply height_eq_of_adjacent (liftedHeight_isHeight D c)
    parityHeight_isHeight (coloringAdjacent_symm hvw)
  · rw [liftedHeight_color, extendColor_of_not_mem c hw, parityHeight_cast]
  · rw [liftedHeight_color, extendColor_of_mem c hv,
      frozen_eq_alternating c ⟨v, hv⟩ hb, parityHeight_cast]
  · exact liftedHeight_exterior hD c hw

private lemma liftedHeight_boundary {D : Finset (ℤ × ℤ)}
    (hD : FiniteSimplyConnected D)
    (c : Coloring (squareLatticeModel D 0 1)) (v : D)
    (hv : v ∈ internalBoundary D) : liftedHeight D c v.1 = parityHeight v.1 := by
  have hb := hv
  rw [mem_internalBoundary] at hv
  rcases hv with he | hn | hw | hs
  · exact liftedHeight_eq_parity_of_adjacent_not_mem hD c v.2 hb he (Or.inl rfl)
  · exact liftedHeight_eq_parity_of_adjacent_not_mem hD c v.2 hb hn
      (Or.inr (Or.inr (Or.inl rfl)))
  · exact liftedHeight_eq_parity_of_adjacent_not_mem hD c v.2 hb hw
      (Or.inr (Or.inl (by simp [west, east])))
  · exact liftedHeight_eq_parity_of_adjacent_not_mem hD c v.2 hb hs
      (Or.inr (Or.inr (Or.inr (by simp [south, north]))))

/-- Integer heights on `D` with unit increments and the exact alternating `0/1`
values on the internal vertex boundary. -/
def Height01 (D : Finset (ℤ × ℤ)) :=
  {h : D → ℤ //
    (∀ v w : D, ColoringAdjacent v.1 w.1 → |h v - h w| = 1) ∧
    ∀ v ∈ internalBoundary D, h v = parityHeight v.1}

/-- Reduction modulo three from exact alternating-boundary heights to the
existing finite proper-colouring configuration type. -/
noncomputable def heightToColor (D : Finset (ℤ × ℤ)) (h : Height01 D) :
    Coloring (squareLatticeModel D 0 1) where
  val v := (h.1 v : ZMod 3)
  property := by
    constructor
    · intro v w hvw heq
      apply cast_ne_zero_of_abs_one (h.2.1 v w hvw)
      simp only [Int.cast_sub, heq, sub_self]
    · intro v hv
      change ((h.1 v : ℤ) : ZMod 3) = alternatingColor 0 1 v.1
      rw [h.2.2 v hv, parityHeight_cast]

/-- The inverse lift supplied by the full-plane construction and exterior
connectivity. -/
noncomputable def colorToHeight (D : Finset (ℤ × ℤ))
    (hD : FiniteSimplyConnected D)
    (c : Coloring (squareLatticeModel D 0 1)) : Height01 D where
  val v := liftedHeight D c v.1
  property := by
    constructor
    · intro v w hvw
      exact (isHeight_iff_adjacent _).mp (liftedHeight_isHeight D c) _ _ hvw
    · intro v hv
      exact liftedHeight_boundary hD c v hv

private lemma heightToColor_colorToHeight (D : Finset (ℤ × ℤ))
    (hD : FiniteSimplyConnected D)
    (c : Coloring (squareLatticeModel D 0 1)) :
    heightToColor D (colorToHeight D hD c) = c := by
  apply Subtype.ext
  funext v
  change (liftedHeight D c v.1 : ZMod 3) = c.1 v
  rw [liftedHeight_color]
  simpa using extendColor_of_mem c v.2

/-- Extend an exact finite height by the parity height outside `D`. -/
private noncomputable def extendHeight (D : Finset (ℤ × ℤ)) (h : Height01 D)
    (v : ℤ × ℤ) : ℤ := by
  classical
  exact if hv : v ∈ D then h.1 ⟨v, hv⟩ else parityHeight v

@[simp] private lemma extendHeight_of_mem {D : Finset (ℤ × ℤ)}
    (h : Height01 D) {v : ℤ × ℤ} (hv : v ∈ D) :
    extendHeight D h v = h.1 ⟨v, hv⟩ := by simp [extendHeight, hv]

@[simp] private lemma extendHeight_of_not_mem {D : Finset (ℤ × ℤ)}
    (h : Height01 D) {v : ℤ × ℤ} (hv : v ∉ D) :
    extendHeight D h v = parityHeight v := by simp [extendHeight, hv]

private lemma extendHeight_isHeight (D : Finset (ℤ × ℤ)) (h : Height01 D) :
    IsHeight (extendHeight D h) := by
  classical
  rw [isHeight_iff_adjacent]
  intro v w hvw
  by_cases hv : v ∈ D <;> by_cases hw : w ∈ D
  · rw [extendHeight_of_mem h hv, extendHeight_of_mem h hw]
    exact h.2.1 ⟨v, hv⟩ ⟨w, hw⟩ hvw
  · rw [extendHeight_of_mem h hv, extendHeight_of_not_mem h hw,
      h.2.2 ⟨v, hv⟩ (mem_internalBoundary_of_adjacent_not_mem hv hw hvw)]
    exact parityHeight_abs_sub_of_adjacent hvw
  · rw [extendHeight_of_not_mem h hv, extendHeight_of_mem h hw,
      h.2.2 ⟨w, hw⟩ (mem_internalBoundary_of_adjacent_not_mem hw hv
        (coloringAdjacent_symm hvw))]
    exact parityHeight_abs_sub_of_adjacent hvw
  · rw [extendHeight_of_not_mem h hv, extendHeight_of_not_mem h hw]
    exact parityHeight_abs_sub_of_adjacent hvw

private lemma extendHeight_cast (D : Finset (ℤ × ℤ)) (h : Height01 D)
    (v : ℤ × ℤ) :
    (extendHeight D h v : ZMod 3) = extendColor (heightToColor D h) v := by
  by_cases hv : v ∈ D
  · rw [extendHeight_of_mem h hv, extendColor_of_mem _ hv]
    rfl
  · rw [extendHeight_of_not_mem h hv, extendColor_of_not_mem _ hv,
      parityHeight_cast]

private lemma extendHeight_eq_liftedHeight (D : Finset (ℤ × ℤ))
    (h : Height01 D) :
    extendHeight D h = liftedHeight D (heightToColor D h) := by
  apply height_ext_of_mod_three_at (extendHeight_isHeight D h)
    (liftedHeight_isHeight D _)
  · intro v
    rw [extendHeight_cast, liftedHeight_color]
  · rw [extendHeight_of_not_mem h (exteriorAnchor_not_mem D), liftedHeight_anchor]

private lemma colorToHeight_heightToColor (D : Finset (ℤ × ℤ))
    (hD : FiniteSimplyConnected D) (h : Height01 D) :
    colorToHeight D hD (heightToColor D h) = h := by
  apply Subtype.ext
  funext v
  change liftedHeight D (heightToColor D h) v.1 = h.1 v
  rw [← extendHeight_eq_liftedHeight D h]
  exact extendHeight_of_mem h v.2

/-- The exact finite height/proper-colouring bijection for alternating `0/1`
internal boundary conditions on a finite simply connected domain. -/
noncomputable def heightColorEquiv (D : Finset (ℤ × ℤ))
    (hD : FiniteSimplyConnected D) :
    Height01 D ≃ Coloring (squareLatticeModel D 0 1) where
  toFun := heightToColor D
  invFun := colorToHeight D hD
  left_inv := colorToHeight_heightToColor D hD
  right_inv := heightToColor_colorToHeight D hD

private lemma even_iff_not_even_of_abs_sub_eq_one {a b : ℤ}
    (h : |a - b| = 1) : Even a ↔ ¬ Even b := by
  rw [Int.even_iff, Int.even_iff]
  rcases abs_one_cases h with h | h <;> omega

private lemma extendHeight_even_iff (D : Finset (ℤ × ℤ)) (h : Height01 D)
    (v : ℤ × ℤ) : Even (extendHeight D h v) ↔ EvenVertex v := by
  have path : Relation.ReflTransGen ColoringAdjacent (exteriorAnchor D) v := by
    have p := SquareIce.facePath_to_actual (exteriorAnchor D) v
    induction p with
    | refl => exact Relation.ReflTransGen.refl
    | tail p h ih =>
        exact ih.tail ((coloringAdjacent_iff_adjacent _ _).mpr h)
  have ha : Even (extendHeight D h (exteriorAnchor D)) ↔
      EvenVertex (exteriorAnchor D) := by
    rw [extendHeight_of_not_mem h (exteriorAnchor_not_mem D)]
    by_cases H : EvenVertex (exteriorAnchor D) <;> simp [parityHeight, H]
  induction path with
  | refl => exact ha
  | tail p hstep ih =>
      have hh := even_iff_not_even_of_abs_sub_eq_one
        ((isHeight_iff_adjacent _).mp (extendHeight_isHeight D h) _ _ hstep)
      have hv := evenVertex_iff_not_of_adjacent hstep
      tauto

/-- Every exact finite `0/1`-boundary height has the source's parity
normalization: it is even on even vertices and odd on odd vertices. -/
theorem height01_even_iff (D : Finset (ℤ × ℤ)) (h : Height01 D) (v : D) :
    Even (h.1 v) ↔ EvenVertex v.1 := by
  have H := extendHeight_even_iff D h v.1
  rw [extendHeight_of_mem h v.2] at H
  exact H

theorem height01_even (D : Finset (ℤ × ℤ)) (h : Height01 D) (v : D)
    (hv : EvenVertex v.1) : Even (h.1 v) := (height01_even_iff D h v).mpr hv

theorem height01_odd (D : Finset (ℤ × ℤ)) (h : Height01 D) (v : D)
    (hv : ¬ EvenVertex v.1) : Odd (h.1 v) := by
  rw [← Int.not_even_iff_odd]
  intro he
  exact hv ((height01_even_iff D h v).mp he)

/-- The finite type induced by the exact height/colouring equivalence. -/
@[instance_reducible] noncomputable def height01Fintype (D : Finset (ℤ × ℤ))
    (hD : FiniteSimplyConnected D) : Fintype (Height01 D) :=
  Fintype.ofEquiv (Coloring (squareLatticeModel D 0 1))
    (heightColorEquiv D hD).symm

private lemma height01Nonempty (D : Finset (ℤ × ℤ))
    (hD : FiniteSimplyConnected D) : Nonempty (Height01 D) :=
  ⟨colorToHeight D hD (alternatingSquareLatticeColoring D (by decide))⟩

/-- The source measure `φ_D^{01}`: the normalized finite uniform law on exact
alternating-boundary heights. -/
noncomputable def uniformHeight01Law (D : Finset (ℤ × ℤ))
    (hD : FiniteSimplyConnected D) : PMF (Height01 D) := by
  letI := height01Fintype D hD
  letI := height01Nonempty D hD
  exact PMF.uniformOfFintype _

private lemma uniformOfFintype_map_equiv {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply]
  conv_lhs => rw [← e.apply_symm_apply b]
  simp only [Equiv.apply_eq_iff_eq, PMF.uniformOfFintype_apply]
  rw [tsum_ite_eq' (e.symm b)]
  rw [Fintype.card_congr e]

/-- **Ray--Spinka Section 3.1, finite alternating-boundary pushforward.**
Reduction modulo three sends `φ_D^{01}` exactly to the existing normalized
finite uniform proper-colouring law `μ_D^{01}`. -/
theorem uniformHeight01Law_map_mod_three (D : Finset (ℤ × ℤ))
    (hD : FiniteSimplyConnected D) :
    (uniformHeight01Law D hD).map (heightToColor D) =
      squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1) := by
  letI := height01Fintype D hD
  letI := height01Nonempty D hD
  letI := squareLatticeColoringNonempty D (by decide : (0 : ZMod 3) ≠ 1)
  change (PMF.uniformOfFintype (Height01 D)).map (heightColorEquiv D hD) =
    PMF.uniformOfFintype (Coloring (squareLatticeModel D 0 1))
  exact uniformOfFintype_map_equiv (heightColorEquiv D hD)

/-- The cardinality normalizing `uniformHeight01Law`, with its finite instance
made explicit. -/
noncomputable def height01Card (D : Finset (ℤ × ℤ))
    (hD : FiniteSimplyConnected D) : ℕ :=
  @Fintype.card (Height01 D) (height01Fintype D hD)

theorem uniformHeight01Law_apply (D : Finset (ℤ × ℤ))
    (hD : FiniteSimplyConnected D) (h : Height01 D) :
    uniformHeight01Law D hD h = (height01Card D hD : ℝ≥0∞)⁻¹ := by
  letI := height01Fintype D hD
  letI := height01Nonempty D hD
  exact PMF.uniformOfFintype_apply h

end SquareIce.RaySpinka.FiniteAlternating
