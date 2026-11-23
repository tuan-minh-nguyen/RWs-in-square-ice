import SquareIce.TorusLimit.WiredRootedShellMomentInput

/-!
# Sharp values of actual finite-component potentials

The actual primitive uses `componentForm 1 (evenSpin h) C`. Consequently its
values are `0, c, 2c`, where `c = χ seed` is a sign. In particular `|χ| ≤ 2`;
this is precisely the coefficient estimate needed for the rooted shell energy.
The sign is essential: adding two to a height reverses this primitive.

The proof uses only finite graph paths. It assumes finiteness of the selected
component, not finiteness of every full-plane component.
-/

open Classical
open scoped BigOperators
namespace SquareIce

open InfiniteVolume ComponentBandBridge

/-- Along any nearest-neighbour path, either all edges used from the starting
point have zero form, or the starting point reaches a component face or the
even endpoint of a component boundary edge by zero-form edges. -/
lemma zeroConnected_or_component_or_boundary_of_adjacentPath
    {s : ℤ} {sigma : Lattice → ℤ} {C : Set Lattice} {z a : Lattice}
    (p : Relation.ReflTransGen Adjacent z a) :
    ZeroConnected (componentForm s sigma C) z a ∨
      (∃ v, v ∈ C ∧ ZeroConnected (componentForm s sigma C) z v) ∨
      (∃ u v, EvenFace u ∧ Adjacent u v ∧ v ∈ C ∧
        ZeroConnected (componentForm s sigma C) z u) := by
  induction p with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail w y hzw hstep ih =>
      rcases ih with hzw | hmem | hboundary
      · by_cases hzero : componentForm s sigma C w y = 0
        · exact Or.inl (hzw.tail ⟨hstep, hzero⟩)
        · by_cases hw : EvenFace w
          · have hyC : y ∈ C := by
              by_contra hyC
              exact hzero (componentForm_even_not_mem s sigma hw hyC)
            exact Or.inr (Or.inr ⟨w, y, hw, hstep, hyC, hzw⟩)
          · have hwOdd : OddFace w := Int.not_even_iff_odd.mp hw
            have hy : EvenFace y :=
              evenFace_of_odd_adjacent (adjacent_symm hstep) hwOdd
            have hwC : w ∈ C := by
              by_contra hwC
              apply hzero
              simp [componentForm, hw, hy, hwC]
            exact Or.inr (Or.inl ⟨w, hwC, hzw⟩)
      · exact Or.inr (Or.inl hmem)
      · exact Or.inr (Or.inr hboundary)

/-- An explicit two-leg nearest-neighbour path between arbitrary faces. -/
lemma facePath_int_map_actual (f : ℤ → Lattice)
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

lemma facePath_to_actual (z w : Lattice) :
    Relation.ReflTransGen Adjacent z w := by
  have hv := facePath_int_map_actual (fun k : ℤ => (z.1, k))
    (fun k => Or.inr (Or.inr (Or.inl (by ext <;> simp)))) z.2 (w.2 - z.2)
  rw [show z.2 + (w.2 - z.2) = w.2 by omega] at hv
  have hh := facePath_int_map_actual (fun k : ℤ => (k, w.2))
    (fun k => Or.inl (by ext <;> simp)) z.1 (w.1 - z.1)
  rw [show z.1 + (w.1 - z.1) = w.1 by omega] at hh
  exact (show Relation.ReflTransGen Adjacent z (z.1, w.2) from hv).trans hh

/-- The deleted-edge value cover for any component form and any destination. -/
lemma componentForm_cover_of_adjacentPath
    {s : ℤ} {sigma : Lattice → ℤ} {C : Set Lattice} {z a : Lattice}
    (p : Relation.ReflTransGen Adjacent z a) :
    ZeroConnected (componentForm s sigma C) z a ∨
      (∃ v, v ∈ C ∧ ZeroConnected (componentForm s sigma C) z v) ∨
      (∃ u v, EvenFace u ∧ Adjacent u v ∧ v ∈ C ∧
        ZeroConnected (componentForm s sigma C) z u) :=
  zeroConnected_or_component_or_boundary_of_adjacentPath p

/-- A zero-form path starting outside an actual odd component cannot enter it. -/
lemma not_mem_complementComponent_of_zeroConnected
    {h : Lattice → ℤ} {seed z w : Lattice} (hseed : OddFace seed)
    (hz : z ∉ complementComponent h seed)
    (p : ZeroConnected
      (componentForm 1 (evenSpin h) (complementComponent h seed)) z w) :
    w ∉ complementComponent h seed := by
  induction p with
  | refl => exact hz
  | @tail w y hzw hstep ih =>
      intro hyC
      rcases evenFace_or_oddFace w with hw | hw
      · have he := hstep.2
        rw [componentForm_even_mem 1 _ hw hyC] at he
        rcases evenSpin_eq_or h w with hs | hs <;> rw [hs] at he <;> norm_num at he
      · have hy : EvenFace y :=
          evenFace_of_odd_adjacent (adjacent_symm hstep.1) hw
        exact not_evenFace_of_oddFace
          (oddFace_of_mem_complementComponent hseed hyC) hy

/-- Every nonempty finite actual component has an external boundary edge. -/
lemma exists_exterior_boundary_complementComponent
    (h : Lattice → ℤ) {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) :
    ∃ u v, EvenFace u ∧ Adjacent u v ∧ v ∈ complementComponent h seed ∧
      ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h seed)) u
        (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor := by
  let R := finiteCoordinateBound hC
  let a := exteriorAnchor R
  have ha : a = (exteriorGeometryOfFinite
      (s := 1) (sigma := evenSpin h) hC).anchor := rfl
  have haC : a ∉ complementComponent h seed := by
    apply not_mem_of_outside_of_contained (containedInBox_finiteCoordinateBound hC)
    exact Or.inl (exteriorAnchor_first R)
  have p : Relation.ReflTransGen Adjacent a seed := facePath_to_actual a seed
  have cover := componentForm_cover_of_adjacentPath
    (s := 1) (sigma := evenSpin h) (C := complementComponent h seed) p
  rcases cover with hp | ⟨v, hv, hp⟩ | ⟨u, v, hu, huv, hv, hp⟩
  · exact False.elim ((not_mem_complementComponent_of_zeroConnected hseed haC hp)
      (seed_mem_complementComponent h seed))
  · exact False.elim ((not_mem_complementComponent_of_zeroConnected hseed haC hp) hv)
  · refine ⟨u, v, hu, huv, hv, ?_⟩
    rw [← ha]
    exact zeroConnected_symm (componentForm_skew 1 (evenSpin h)
      (complementComponent h seed)) hp

/-- An open diagonal step preserves every primitive of the actual component
form: either both odd endpoints are in the component, or both are outside. -/
lemma componentPotential_eq_of_openStep_actual
    {h χ : Lattice → ℤ} {seed v w : Lattice}
    (hχ : HasGradient χ
      (componentForm 1 (evenSpin h) (complementComponent h seed)))
    (hstep : OddOpenStep h v w) : χ v = χ w := by
  obtain ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩ := hstep
  have hev := hχ huv
  have hew := hχ huw
  have hmem := mem_complementComponent_iff_of_openStep seed v w
    ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
  by_cases hvC : v ∈ complementComponent h seed
  · have hwC := hmem.mp hvC
    rw [componentForm_even_mem 1 _ hu hvC] at hev
    rw [componentForm_even_mem 1 _ hu hwC] at hew
    linarith
  · have hwC : w ∉ complementComponent h seed := fun hwC => hvC (hmem.mpr hwC)
    rw [componentForm_even_not_mem 1 _ hu hvC] at hev
    rw [componentForm_even_not_mem 1 _ hu hwC] at hew
    linarith

/-- Every primitive of the actual component form is constant on the actual
connected complementary component. -/
lemma componentPotential_eq_seed_of_mem_actual
    {h χ : Lattice → ℤ} {seed v : Lattice}
    (hχ : HasGradient χ
      (componentForm 1 (evenSpin h) (complementComponent h seed)))
    (hv : v ∈ complementComponent h seed) : χ v = χ seed := by
  have aux : ∀ {x y : Lattice}, Relation.EqvGen (OddOpenStep h) x y → χ x = χ y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact componentPotential_eq_of_openStep_actual hχ hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz
  exact (aux hv).symm

/-- An external boundary edge normalizes the component value to a sign. -/
theorem componentPotential_seed_eq_one_or_neg_one
    (h : Lattice → ℤ) {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) :
    componentPotential h seed hC seed = 1 ∨
      componentPotential h seed hC seed = -1 := by
  obtain ⟨u, v, hu, huv, hv, hp⟩ :=
    exists_exterior_boundary_complementComponent h hseed hC
  have huval : componentPotential h seed hC u = 0 := by
    have heq := eq_of_zeroConnected (componentPotential_gradient h seed hC) hp
    rw [componentPotential_anchor h seed hC] at heq
    exact heq
  have he := componentPotential_gradient h seed hC huv
  rw [componentForm_even_mem 1 _ hu hv] at he
  have hvval : componentPotential h seed hC v = evenSpin h u := by linarith
  have hvs : componentPotential h seed hC v = componentPotential h seed hC seed :=
    componentPotential_eq_seed_of_mem_actual (componentPotential_gradient h seed hC) hv
  rw [← hvs, hvval]
  exact evenSpin_eq_or h u

/-- Specialize the path cover to the canonical finite-component anchor. -/
lemma componentPotential_cover_actual
    (h : Lattice → ℤ) (seed : Lattice)
    (hC : (complementComponent h seed).Finite) (z : Lattice) :
    ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h seed)) z
        (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor ∨
      (∃ v, v ∈ complementComponent h seed ∧
        ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h seed)) z v) ∨
      (∃ u v, EvenFace u ∧ Adjacent u v ∧ v ∈ complementComponent h seed ∧
        ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h seed)) z u) := by
  exact componentForm_cover_of_adjacentPath
    (facePath_to_actual z (exteriorAnchor (finiteCoordinateBound hC)))

/-- The sharp signed values of every actual finite-component primitive. -/
theorem componentPotential_values_up_to_sign
    (h : Lattice → ℤ) {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) (z : Lattice) :
    componentPotential h seed hC z = 0 ∨
      componentPotential h seed hC z = componentPotential h seed hC seed ∨
      componentPotential h seed hC z = 2 * componentPotential h seed hC seed := by
  have hc := componentPotential_seed_eq_one_or_neg_one h hseed hC
  rcases componentPotential_cover_actual h seed hC z with hz | ⟨v, hv, hz⟩ |
    ⟨u, v, hu, huv, hv, hz⟩
  · left
    have heq := eq_of_zeroConnected (componentPotential_gradient h seed hC) hz
    rw [componentPotential_anchor h seed hC] at heq
    exact heq
  · right; left
    have heq := eq_of_zeroConnected (componentPotential_gradient h seed hC) hz
    rw [heq]
    exact componentPotential_eq_seed_of_mem_actual
      (componentPotential_gradient h seed hC) hv
  · have hzu : componentPotential h seed hC z = componentPotential h seed hC u :=
      eq_of_zeroConnected (componentPotential_gradient h seed hC) hz
    have hvs : componentPotential h seed hC v = componentPotential h seed hC seed :=
      componentPotential_eq_seed_of_mem_actual (componentPotential_gradient h seed hC) hv
    have he := componentPotential_gradient h seed hC huv
    rw [componentForm_even_mem 1 _ hu hv] at he
    have he' : componentPotential h seed hC seed - componentPotential h seed hC z =
        evenSpin h u := by
      rw [← hvs, hzu]
      simpa only [one_mul] using he
    rcases hc with hc | hc <;> rcases evenSpin_eq_or h u with hs | hs <;>
      rw [hc, hs] at he'
    · left; omega
    · right; right; omega
    · right; right; omega
    · left; omega

/-- The exact coefficient bound used by the source `S_j ≤ 4 N` comparison. -/
theorem abs_componentPotential_le_two
    (h : Lattice → ℤ) {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) (z : Lattice) :
    |componentPotential h seed hC z| ≤ 2 := by
  have hc := componentPotential_seed_eq_one_or_neg_one h hseed hC
  rcases componentPotential_values_up_to_sign h hseed hC z with hz | hz | hz
  · norm_num [hz]
  · rcases hc with hc | hc <;> rw [hz, hc] <;> norm_num
  · rcases hc with hc | hc <;> rw [hz, hc] <;> norm_num [abs_of_nonneg, abs_of_nonpos]

/-- The same sharp bound holds for the zero-on-infinite actual extension. -/
theorem abs_componentPotentialOrZero_le_two
    (h : Lattice → ℤ) {seed : Lattice} (hseed : OddFace seed) (z : Lattice) :
    |componentPotentialOrZero h seed z| ≤ 2 := by
  by_cases hC : (complementComponent h seed).Finite
  · rw [componentPotentialOrZero_of_finite hC]
    exact abs_componentPotential_le_two h hseed hC z
  · rw [componentPotentialOrZero_of_infinite hC]
    norm_num

end SquareIce


namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

/-- The source squared-potential energy is at most four times the exact
duplicate-free rooted count on the same finite family and radius band. -/
theorem rootedShellEnergy_le_four_mul_rootedShellCount
    (h : Lattice → ℤ) (s : Finset Lattice)
    (hodd : ∀ seed ∈ s, OddFace seed) (x : Lattice) (R L : ℝ) :
    rootedShellEnergy h s x R L ≤
      4 * (rootedShellCount h s x R L : ℝ) := by
  classical
  unfold rootedShellEnergy rootedShellCount
  calc
    _ ≤ ∑ c : RootedComponentClass h s,
        if RootedClassActive h s c x R L then (4 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro c _hc
      by_cases hactive : RootedClassActive h s c x R L
      · rw [if_pos hactive, if_pos hactive]
        have hrep : OddFace (rootedClassRepresentative c) :=
          hodd _ (Quotient.out c).2
        have hp := abs_componentPotentialOrZero_le_two h hrep x
        have hpR : |(componentPotentialOrZero h
            (rootedClassRepresentative c) x : ℝ)| ≤ (2 : ℝ) := by
          exact_mod_cast hp
        have hprod : 0 ≤ ((2 : ℝ) -
            |(componentPotentialOrZero h (rootedClassRepresentative c) x : ℝ)|) *
            (|(componentPotentialOrZero h (rootedClassRepresentative c) x : ℝ)| + 2) :=
          mul_nonneg (sub_nonneg.mpr hpR)
            (add_nonneg (abs_nonneg _) (by norm_num))
        nlinarith [sq_abs (componentPotentialOrZero h
          (rootedClassRepresentative c) x : ℝ)]
      · rw [if_neg hactive, if_neg hactive]
    _ = 4 * (Fintype.card {c : RootedComponentClass h s //
        RootedClassActive h s c x R L} : ℝ) := by
      rw [Fintype.card_subtype]
      simp [Finset.sum_ite, mul_comm]

/-- Every finite candidate family produced by `rootedSeedCandidates` has the
source comparison, without any additional oddness hypothesis. -/
theorem rootedShellEnergy_candidates_le_four_mul_count
    (h : Lattice → ℤ) (x : Lattice) (L R T : ℝ) :
    rootedShellEnergy h (rootedSeedCandidates x L) x R T ≤
      4 * (rootedShellCount h (rootedSeedCandidates x L) x R T : ℝ) := by
  apply rootedShellEnergy_le_four_mul_rootedShellCount
  intro seed hseed
  exact (mem_rootedSeedCandidates.mp hseed).2

/-- In particular every positive-index dyadic source shell satisfies exactly
`S_{j+1} ≤ 4 N_{2^(j+1)}` on its actual finite candidate realization. -/
theorem sourceDyadicEnergy_succ_le_four_mul_sourceSameScaleCount
    (h : Lattice → ℤ) (x : Lattice) (j : ℕ) :
    sourceDyadicEnergy h x (j + 1) ≤
      4 * (sourceSameScaleCount h x (2 ^ (j + 1)) : ℝ) := by
  rw [sourceDyadicEnergy, if_neg (by omega : j + 1 ≠ 0)]
  unfold sourceSameScaleCount
  have hpow : 2 * (2 : ℝ) ^ (j + 1) = 2 ^ (j + 1 + 1) := by
    rw [pow_succ]
    ring
  rw [hpow]
  exact rootedShellEnergy_candidates_le_four_mul_count h x
    (2 ^ (j + 1 + 1)) (2 ^ (j + 1)) (2 ^ (j + 1 + 1))

end SquareIce.TorusLimit
