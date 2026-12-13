import SquareIce.Components.Geometry.ExteriorPaths

/-!
# Conditional deterministic component representation

The geometric structure below states precisely the path and boundary facts used
in `prop:comp.rep`. It does not postulate a potential, its values, or its
support. A finite exterior graph gives the primitive; odd-face connectivity and
the deleted-edge path cover give its values. The actual planar/dual facts needed
to construct this geometry are deliberately not claimed here.
-/

open Classical
namespace SquareIce

/-- A diagonal step between odd faces of `C` with a common even neighbour. -/
def OddComponentStep (C : Set (ℤ × ℤ)) (v w : ℤ × ℤ) : Prop :=
  v ∈ C ∧ w ∈ C ∧ ∃ u : ℤ × ℤ, EvenFace u ∧ Adjacent u v ∧ Adjacent u w

/-- The diagonal odd-face component relation used in the component argument. -/
def OddComponentConnected (C : Set (ℤ × ℤ)) (v w : ℤ × ℤ) : Prop :=
  Relation.ReflTransGen (OddComponentStep C) v w

/-- Explicit geometric input for one bounded component. `excluded` and `fill`
have different roles: the former certifies finite support, the latter is the
filled component. Zero-gradient paths are in the full nearest-neighbour face
lattice, unlike `OddComponentConnected`, which is diagonal. -/
structure ComponentGeometry (s : ℤ) (sigma : ℤ × ℤ → ℤ)
    (C : Set (ℤ × ℤ)) where
  /-- The component is bounded, expressed through its finite set of odd faces. -/
  component_finite : C.Finite
  /-- Components are recorded by their odd faces only. -/
  component_odd : ∀ v, v ∈ C → OddFace v
  /-- Signs are genuine Rademacher signs. -/
  boundary_sign : s = 1 ∨ s = -1
  selected_sign : ∀ u, EvenFace u → sigma u = 1 ∨ sigma u = -1
  /-- The set playing the role of `Fill(C) ∩ ℤ²`. -/
  fill : Set (ℤ × ℤ)
  component_subset_fill : C ⊆ fill
  /-- Planar duality: outside the filled set there is a zero-form path to the
  exterior anchor. -/
  outside_path : ∀ z, z ∉ fill →
    ZeroConnected (componentForm s sigma C) z (exteriorGeometryOfFinite (s := s) (sigma := sigma) (C := C) component_finite).anchor
  /-- An external-boundary edge and its inside odd endpoint. -/
  seedU : ℤ × ℤ
  seedV : ℤ × ℤ
  seed_even : EvenFace seedU
  seed_adjacent : Adjacent seedU seedV
  seed_mem : seedV ∈ C
  /-- The even spin equals the external-boundary sign. -/
  seed_spin : s * sigma seedU = 1
  /-- The external even endpoint has a zero-form path to infinity. -/
  seed_path : ZeroConnected (componentForm s sigma C) seedU (exteriorGeometryOfFinite (s := s) (sigma := sigma) (C := C) component_finite).anchor
  /-- The odd faces of `C` are diagonally connected to the seed. -/
  odd_connected : ∀ v, v ∈ C → OddComponentConnected C seedV v
  /-- Connected components after deleting active edges are of exactly the three
  kinds occurring in the paper: exterior, an odd component face, or a finite
  hole touching an odd face of `C` at an even boundary face. -/
  value_cover : ∀ z,
    ZeroConnected (componentForm s sigma C) z (exteriorGeometryOfFinite (s := s) (sigma := sigma) (C := C) component_finite).anchor ∨
    (∃ v, v ∈ C ∧ ZeroConnected (componentForm s sigma C) z v) ∨
    (∃ u v, EvenFace u ∧ Adjacent u v ∧ v ∈ C ∧
      ZeroConnected (componentForm s sigma C) z u)

/-- The canonical finite exterior computed from boundedness of the component. -/
noncomputable def ComponentGeometry.exterior {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} (G : ComponentGeometry s sigma C) :
    ExteriorGeometry (componentForm s sigma C) :=
  exteriorGeometryOfFinite G.component_finite

lemma seedU_eq_zero {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} {χ : ℤ × ℤ → ℤ}
    (G : ComponentGeometry s sigma C)
    (hχ : HasGradient χ (componentForm s sigma C))
    (hχ0 : χ (exteriorGeometryOfFinite (s := s) (sigma := sigma) (C := C) G.component_finite).anchor = 0) : χ G.seedU = 0 := by
  have hp := eq_of_zeroConnected hχ G.seed_path
  rw [hχ0] at hp
  exact hp

lemma seedV_eq_one {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} {χ : ℤ × ℤ → ℤ}
    (G : ComponentGeometry s sigma C)
    (hχ : HasGradient χ (componentForm s sigma C))
    (hχ0 : χ (exteriorGeometryOfFinite (s := s) (sigma := sigma) (C := C) G.component_finite).anchor = 0) : χ G.seedV = 1 := by
  have hu := seedU_eq_zero G hχ hχ0
  have he := hχ G.seed_adjacent
  rw [componentForm_even_mem s sigma G.seed_even G.seed_mem,
    G.seed_spin] at he
  linarith

/-- The potential is identically one on the odd faces of the component. -/
theorem potential_eq_one_on_component {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} {χ : ℤ × ℤ → ℤ}
    (G : ComponentGeometry s sigma C)
    (hχ : HasGradient χ (componentForm s sigma C))
    (hχ0 : χ (exteriorGeometryOfFinite (s := s) (sigma := sigma) (C := C) G.component_finite).anchor = 0) : ∀ v, v ∈ C → χ v = 1 := by
  intro v hv
  have hp := G.odd_connected v hv
  induction hp with
  | refl => exact seedV_eq_one G hχ hχ0
  | @tail w z hzw hstep ih =>
      obtain ⟨hwC, hzC, u, hu, huw, huz⟩ := hstep
      have hw := hχ huw
      have hz' := hχ huz
      rw [componentForm_even_mem s sigma hu hwC] at hw
      rw [componentForm_even_mem s sigma hu hzC] at hz'
      have hwval : χ w = 1 := ih hwC
      linarith

/-- Every face in the deleted-edge exterior has potential zero. -/
lemma potential_eq_zero_of_anchor_path {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} {χ : ℤ × ℤ → ℤ} {z : ℤ × ℤ}
    (G : ComponentGeometry s sigma C)
    (hχ : HasGradient χ (componentForm s sigma C))
    (hχ0 : χ (exteriorGeometryOfFinite (s := s) (sigma := sigma) (C := C) G.component_finite).anchor = 0)
    (hz : ZeroConnected (componentForm s sigma C) z (exteriorGeometryOfFinite (s := s) (sigma := sigma) (C := C) G.component_finite).anchor) :
    χ z = 0 := by
  have hp := eq_of_zeroConnected hχ hz
  rw [hχ0] at hp
  exact hp

/-- At an even face adjacent to the component, the boundary increment forces
value zero or two. -/
lemma potential_eq_zero_or_two_at_boundary {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} {χ : ℤ × ℤ → ℤ} {u v : ℤ × ℤ}
    (G : ComponentGeometry s sigma C)
    (hχ : HasGradient χ (componentForm s sigma C))
    (hχ0 : χ (exteriorGeometryOfFinite (s := s) (sigma := sigma) (C := C) G.component_finite).anchor = 0)
    (hu : EvenFace u) (huv : Adjacent u v) (hv : v ∈ C) :
    χ u = 0 ∨ χ u = 2 := by
  have hone : χ v = 1 := potential_eq_one_on_component G hχ hχ0 v hv
  have he := hχ huv
  rw [componentForm_even_mem s sigma hu hv] at he
  have hsign : s * sigma u = 1 ∨ s * sigma u = -1 := by
    rcases G.boundary_sign with hs | hs <;>
      rcases G.selected_sign u hu with hσ | hσ <;>
      rw [hs, hσ] <;> norm_num
  rcases hsign with hs | hs <;> rw [hs] at he <;> omega

/-- Support in the filled component follows solely from exterior zero-form
paths and finite support at the anchor. -/
theorem potential_support_subset_fill {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} {χ : ℤ × ℤ → ℤ}
    (G : ComponentGeometry s sigma C)
    (hχ : HasGradient χ (componentForm s sigma C))
    (hχ0 : χ (exteriorGeometryOfFinite (s := s) (sigma := sigma) (C := C) G.component_finite).anchor = 0) : Function.support χ ⊆ G.fill := by
  intro z hz
  by_contra hzC
  have hp := potential_eq_zero_of_anchor_path G hχ hχ0 (G.outside_path z hzC)
  exact hz hp

/-- The complete `{0,1,2}` value assertion from the deleted-edge trichotomy. -/
theorem potential_values {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} {χ : ℤ × ℤ → ℤ}
    (G : ComponentGeometry s sigma C)
    (hχ : HasGradient χ (componentForm s sigma C))
    (hχ0 : χ (exteriorGeometryOfFinite (s := s) (sigma := sigma) (C := C) G.component_finite).anchor = 0) (z : ℤ × ℤ) :
    χ z = 0 ∨ χ z = 1 ∨ χ z = 2 := by
  rcases G.value_cover z with hz | ⟨v, hv, hz⟩ | ⟨u, v, hu, huv, hv, hz⟩
  · exact Or.inl (potential_eq_zero_of_anchor_path G hχ hχ0 hz)
  · right; left
    have hzp := eq_of_zeroConnected hχ hz
    rw [hzp]
    exact potential_eq_one_on_component G hχ hχ0 v hv
  · have hzp := eq_of_zeroConnected hχ hz
    have huval := potential_eq_zero_or_two_at_boundary G hχ hχ0 hu huv hv
    rw [hzp]
    rcases huval with hu0 | hu2
    · exact Or.inl hu0
    · exact Or.inr (Or.inr hu2)

/-- The deterministic component-potential proposition, conditional on the
explicit planar inputs in `ComponentGeometry` and the exact spin flip. -/
theorem exists_unique_component_potential {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} (F : FlipRealization (componentForm s sigma C))
    (G : ComponentGeometry s sigma C) :
    ∃! χ : ℤ × ℤ → ℤ,
      HasGradient χ (componentForm s sigma C) ∧
      (Function.support χ).Finite ∧
      Function.support χ ⊆ G.fill ∧
      ∀ z, χ z = 0 ∨ χ z = 1 ∨ χ z = 2 := by
  obtain ⟨χ, hgrad, hfin, hzero, hexcluded⟩ :=
    exists_finitelySupported_primitive (closed_of_flip F)
      (componentForm_skew s sigma C) G.exterior
  have hfill := potential_support_subset_fill G hgrad hzero
  have hvalues := potential_values G hgrad hzero
  refine ⟨χ, ⟨hgrad, hfin, hfill, hvalues⟩, ?_⟩
  intro η hη
  exact finiteSupported_primitive_unique hη.1 hgrad hη.2.1 hfin

/-- Multiplication by the component sign reconstructs the original height
increment on an edge entering that component. -/
theorem component_gradient_factor {h χ : ℤ × ℤ → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) (s tau : ℤ)
    (hs : s = 1 ∨ s = -1)
    {C : Set (ℤ × ℤ)} {u v : ℤ × ℤ}
    (hχ : HasGradient χ (componentForm s (evenSpin h) C))
    (huv : Adjacent u v) (hu : EvenFace u) (hv : v ∈ C)
    (htau : oddSpin h v = tau) :
    (s * tau) * (χ v - χ u) = h v - h u := by
  calc
    (s * tau) * (χ v - χ u) = (s * oddSpin h v) * (s * evenSpin h u) := by
      rw [hχ huv, componentForm_even_mem s (evenSpin h) hu hv, ← htau]
    _ = evenSpin h u * oddSpin h v := by
      rcases hs with hs | hs <;> rw [hs] <;> ring
    _ = h v - h u := (spin_height h0 hh huv hu).symm

/-- All other component potentials have zero derivative on an edge whose odd
endpoint is not in their odd component. -/
theorem other_component_gradient_zero_of_adjacent {h χ : ℤ × ℤ → ℤ}
    (s : ℤ) {C : Set (ℤ × ℤ)} {u v : ℤ × ℤ}
    (hχ : HasGradient χ (componentForm s (evenSpin h) C))
    (huv : Adjacent u v) (hu : EvenFace u) (hv : v ∉ C) : χ v - χ u = 0 := by
  rw [hχ huv, componentForm_even_not_mem s (evenSpin h) hu hv]

/-- Exact finite-family edge reconstruction. Distinct components are required
only to have disjoint sets of odd faces; their signs and potentials may be
arbitrary elsewhere. -/
theorem height_eq_sum_component_gradients {h : ℤ × ℤ → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s tau : ι → ℤ) (C : ι → Set (ℤ × ℤ)) (χ : ι → ℤ × ℤ → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hχ : ∀ i, HasGradient (χ i) (componentForm (s i) (evenSpin h) (C i)))
    (hdisjoint : ∀ i j z, z ∈ C i → z ∈ C j → i = j)
    (htau : ∀ i v, v ∈ C i → oddSpin h v = tau i)
    {u v : ℤ × ℤ} (huv : Adjacent u v) (hu : EvenFace u)
    {i : ι} (hvi : v ∈ C i) :
    h v - h u = ∑ j, (s j * tau j) * (χ j v - χ j u) := by
  have hfactor := component_gradient_factor h0 hh (s i) (tau i) (hs i)
    (hχ i) huv hu hvi (htau i v hvi)
  have hsum : (∑ j, (s j * tau j) * (χ j v - χ j u)) =
      (s i * tau i) * (χ i v - χ i u) := by
    apply Finset.sum_eq_single i
    · intro j hj hji
      have hvj : v ∉ C j := by
        intro hvj
        have hEq := hdisjoint j i v hvj hvi
        exact hji hEq
      rw [other_component_gradient_zero_of_adjacent (s j) (hχ j) huv hu hvj]
      ring
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [← hfactor, ← hsum]

end SquareIce
