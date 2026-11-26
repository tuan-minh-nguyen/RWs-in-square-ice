import SquareIce.Probability.RaySpinkaHeightRSWMechanisms
import SquareIce.TorusLimit.ZeroWindingWeakLimit

/-!
# Symmetric-quad crossing estimates for finite uniform homomorphisms

This file develops the uniform-law and symmetry part of DCHLRR's RSW argument
on the source model `Hom(D,B,κ)`. An admissible finite homomorphism space carries
its normalized uniform counting law. A spatial equivalence composed with
`h ↦ q-h` transports both that law and genuine path-crossing events.

The main comparison theorem is the symmetric-quad estimate
`p = 1-P(V₀)`, `P(V₀) ≤ P(V₁) ≤ p`, hence `p ≥ 1/2`.
DCHLRR Lemma 2.4(i), the planar blocking-path theorem, is an explicit premise
of its corollary; it is not replaced by Bernoulli-percolation RSW. No
scale-dependent configuration, product law, or independence assumption occurs.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.SymmetricQuad

open SquareIce.RaySpinka.HeightRSW

noncomputable section

/-- A finite graph with boundary constraints, in the exact `Hom(D,B,κ)` form.
The ambient vertex type is finite; the boundary values themselves may be
infinite sets. Admissibility (finiteness and nonemptiness of `Hom`) is kept as
an explicit premise of the uniform law. -/
structure FiniteHomModel (V : Type*) [Fintype V] where
  Adj : V → V → Prop
  frozen : Finset V
  κ : V → Set ℤ

/-- Integer homomorphisms compatible with the boundary constraints. -/
def Hom {V : Type*} [Fintype V] (M : FiniteHomModel V) :=
  {h : V → ℤ //
    (∀ v w, M.Adj v w → |h v - h w| = 1) ∧
      ∀ v ∈ M.frozen, h v ∈ M.κ v}

namespace FiniteHomModel

variable {V : Type*} [Fintype V] (M : FiniteHomModel V)

noncomputable instance homFintype [Finite (Hom M)] : Fintype (Hom M) :=
  Fintype.ofFinite _

noncomputable instance homDecidableEq [Finite (Hom M)] : DecidableEq (Hom M) := by
  classical
  infer_instance

/-- The finite configuration space is discrete. -/
noncomputable instance homMeasurableSpace : MeasurableSpace (Hom M) := ⊤

instance homMeasurableSingletonClass : MeasurableSingletonClass (Hom M) :=
  ⟨fun _ => trivial⟩

/-- The normalized uniform law on an admissible finite homomorphism space. -/
noncomputable def uniformMeasure [Finite (Hom M)] [Nonempty (Hom M)] :
    Measure (Hom M) :=
  (PMF.uniformOfFintype (Hom M)).toMeasure

instance uniformMeasure_isProbability [Finite (Hom M)] [Nonempty (Hom M)] :
    IsProbabilityMeasure (uniformMeasure M) := by
  unfold uniformMeasure
  infer_instance

/-- Every point mass is the reciprocal of the cardinality of the actual Hom
space; the law is not a conditional or improperly normalized substitute. -/
theorem uniformMeasure_apply_singleton [Finite (Hom M)] [Nonempty (Hom M)]
    (h : Hom M) :
    uniformMeasure M {h} = (Fintype.card (Hom M) : ℝ≥0∞)⁻¹ := by
  rw [uniformMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton h)]
  simp [PMF.uniformOfFintype_apply]

/-- Package a configuration by its boundary values. -/
def toKappa (hfrozen : ∀ v, v ∈ M.frozen) (h : Hom M) :
    (v : V) → M.κ v :=
  fun v => ⟨h.1 v, h.2.2 v (hfrozen v)⟩

/-- Boundary packaging is injective whenever all vertices are constrained. -/
theorem toKappa_injective (hfrozen : ∀ v, v ∈ M.frozen) :
    Function.Injective (M.toKappa hfrozen) := by
  intro h g heq
  apply Subtype.ext
  funext v
  exact congrArg (fun f => (f v).1) heq

/-- A completely constrained, pointwise-finite boundary condition is
admissible after supplying one height. This is a convenient executable
sufficient condition, not an assumption hidden in the general law. -/
@[instance_reducible] noncomputable def finiteOfAllFrozen [∀ v, Finite (M.κ v)]
    (hfrozen : ∀ v, v ∈ M.frozen) : Finite (Hom M) :=
  Finite.of_injective (M.toKappa hfrozen) (M.toKappa_injective hfrozen)

end FiniteHomModel

/-- A spatial bijection together with reflection about level `q`.
The boundary condition is required to be invariant exactly under this
operation. -/
structure HomSymmetry {V : Type*} [Fintype V] (M : FiniteHomModel V) where
  e : V ≃ V
  level : ℤ
  adj : ∀ v w, M.Adj (e v) (e w) ↔ M.Adj v w
  mem_frozen : ∀ v, e v ∈ M.frozen ↔ v ∈ M.frozen
  kappa : ∀ v, M.κ (e v) = (fun x => level - x) '' M.κ v

namespace HomSymmetry

variable {V : Type*} [Fintype V] {M : FiniteHomModel V} (S : HomSymmetry M)

/-- The forward height field, `x ↦ q-h(e⁻¹x)`. -/
def forwardHeight (h : Hom M) : V → ℤ :=
  fun x => S.level - h.1 (S.e.symm x)

/-- The inverse height field, `x ↦ q-h(ex)`. -/
def backwardHeight (h : Hom M) : V → ℤ :=
  fun x => S.level - h.1 (S.e x)

omit M in
private lemma abs_forward_sub {q a b : ℤ} :
    |(q - a) - (q - b)| = |a - b| := by
  have heq : (q - a) - (q - b) = -(a - b) := by abel
  rw [heq, abs_neg]

/-- Forward transport preserves all homomorphism and boundary constraints. -/
def forward (h : Hom M) : Hom M := by
  refine ⟨S.forwardHeight h, ?_, ?_⟩
  · intro x y hxy
    have hxy' : M.Adj (S.e.symm x) (S.e.symm y) := by
      apply (S.adj (S.e.symm x) (S.e.symm y)).mp
      simpa only [Equiv.apply_symm_apply] using hxy
    change |S.forwardHeight h x - S.forwardHeight h y| = 1
    unfold forwardHeight
    rw [abs_forward_sub]
    exact h.2.1 _ _ hxy'
  · intro x hx
    have hx' : S.e.symm x ∈ M.frozen := by
      apply (S.mem_frozen (S.e.symm x)).mp
      simpa only [Equiv.apply_symm_apply] using hx
    have hmem := h.2.2 (S.e.symm x) hx'
    change S.forwardHeight h x ∈ M.κ x
    rw [← S.e.apply_symm_apply x, S.kappa]
    exact ⟨h.1 (S.e.symm x), hmem, by simp [forwardHeight]⟩

/-- Backward transport is the actual two-sided inverse of `forward`. -/
def backward (h : Hom M) : Hom M := by
  refine ⟨S.backwardHeight h, ?_, ?_⟩
  · intro x y hxy
    have hxy' : M.Adj (S.e x) (S.e y) := (S.adj x y).mpr hxy
    change |S.backwardHeight h x - S.backwardHeight h y| = 1
    unfold backwardHeight
    rw [abs_forward_sub]
    exact h.2.1 _ _ hxy'
  · intro x hx
    have hx' : S.e x ∈ M.frozen := (S.mem_frozen x).mpr hx
    have hmem := h.2.2 (S.e x) hx'
    rw [S.kappa] at hmem
    obtain ⟨y, hy, heq⟩ := hmem
    change S.level - y = h.1 (S.e x) at heq
    change S.backwardHeight h x ∈ M.κ x
    unfold backwardHeight
    have : S.level - h.1 (S.e x) = y := by omega
    rwa [this]

/-- The affine/spatial reflection as an equivalence of the source Hom space. -/
def equiv : Hom M ≃ Hom M where
  toFun := S.forward
  invFun := S.backward
  left_inv h := by
    apply Subtype.ext
    funext x
    simp only [backward, forward, backwardHeight, forwardHeight,
      Equiv.symm_apply_apply]
    omega
  right_inv h := by
    apply Subtype.ext
    funext x
    simp only [backward, forward, backwardHeight, forwardHeight,
      Equiv.apply_symm_apply]
    omega

/-- Uniform counting measure is invariant under every such exact symmetry. -/
theorem map_uniformMeasure [Finite (Hom M)] [Nonempty (Hom M)] :
    Measure.map S.equiv (FiniteHomModel.uniformMeasure M) =
      FiniteHomModel.uniformMeasure M := by
  exact TorusLimit.uniformPmfMeasure_map_equiv S.equiv

/-- Transporting a relation on vertices by `e`. -/
def targetRelation (r : V → V → Prop) : V → V → Prop :=
  fun x y => r (S.e.symm x) (S.e.symm y)

omit [Fintype V] in
private lemma isChain_map (e : V ≃ V) (r : V → V → Prop) :
    ∀ γ : List V, γ.IsChain r →
      (γ.map e).IsChain (fun x y => r (e.symm x) (e.symm y))
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: γ, h => by
      rw [List.isChain_cons_cons] at h
      simp only [List.map_cons, List.isChain_cons_cons]
      refine ⟨?_, isChain_map e r (b :: γ) h.2⟩
      simpa only [Equiv.symm_apply_apply] using h.1

/-- Genuine paths, including both endpoints and every intermediate vertex,
transport under the spatial equivalence. -/
lemma isCrossingPath_map (e : V ≃ V) {D A B : Set V}
    {r : V → V → Prop} {P : V → Prop} {γ : List V}
    (hγ : IsCrossingPath D A B r P γ) :
    IsCrossingPath (e '' D) (e '' A) (e '' B)
      (fun x y => r (e.symm x) (e.symm y)) (fun x => P (e.symm x))
      (γ.map e) := by
  obtain ⟨hne, hhead, hlast, hmem, hchain⟩ := hγ
  have hne' : γ.map e ≠ [] := by simp [hne]
  refine ⟨hne', ?_, ?_, ?_, isChain_map e r γ hchain⟩
  · rw [List.head_map]
    exact ⟨γ.head hne, hhead, rfl⟩
  · rw [List.getLast_map]
    exact ⟨γ.getLast hne, hlast, rfl⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    have hw' := hmem w hw
    exact ⟨⟨w, hw'.1, rfl⟩, by simpa only [Equiv.symm_apply_apply] using hw'.2⟩

/-- Existence of a crossing transports with the path, not merely a trace or
vertex-set statistic. -/
lemma crossing_map (e : V ≃ V) {D A B : Set V}
    {r : V → V → Prop} {P : V → Prop} :
    Crossing D A B r P →
      Crossing (e '' D) (e '' A) (e '' B)
        (fun x y => r (e.symm x) (e.symm y)) (fun x => P (e.symm x)) := by
  rintro ⟨γ, hγ⟩
  exact ⟨γ.map e, isCrossingPath_map e hγ⟩

end HomSymmetry

/-- A crossing event depending on the integer height along a path. -/
def HeightCrossing {V : Type*} [Fintype V] {M : FiniteHomModel V}
    (D A B : Set V) (r : V → V → Prop) (p : ℤ → Prop) : Set (Hom M) :=
  {h | Crossing D A B r (fun z => p (h.1 z))}

/-- The target crossing event after an affine/spatial transformation. -/
def TransportCrossing {V : Type*} [Fintype V] {M : FiniteHomModel V}
    (S : HomSymmetry M) (D A B : Set V) (r : V → V → Prop)
    (p : ℤ → Prop) : Set (Hom M) :=
  {g | Crossing (S.e '' D) (S.e '' A) (S.e '' B) (S.targetRelation r)
    (fun z => p (S.level - g.1 z))}

/-- Every source crossing is transported to the corresponding target crossing
by `S.equiv`. -/
theorem source_subset_preimage_transport {V : Type*} [Fintype V]
    {M : FiniteHomModel V} (S : HomSymmetry M)
    (D A B : Set V) (r : V → V → Prop) (p : ℤ → Prop) :
    HeightCrossing D A B r p ⊆
      S.equiv ⁻¹' TransportCrossing S D A B r p := by
  rintro ⟨h, hh⟩ ⟨γ, hγ⟩
  change Crossing (S.e '' D) (S.e '' A) (S.e '' B) (S.targetRelation r)
    (fun z => p (S.level - (S.equiv ⟨h, hh⟩).1 z))
  have hval (z : V) :
      S.level - (S.equiv ⟨h, hh⟩).1 (S.e z) = h z := by
    change S.level - (S.level - h (S.e.symm (S.e z))) = h z
    rw [Equiv.symm_apply_apply]
    omega
  have hc := HomSymmetry.isCrossingPath_map S.e hγ
  change IsCrossingPath (S.e '' D) (S.e '' A) (S.e '' B)
    (S.targetRelation r) (fun x => p (h (S.e.symm x))) (γ.map S.e) at hc
  obtain ⟨hne, hhead, hlast, hmem, hchain⟩ := hc
  refine ⟨γ.map S.e, hne, hhead, hlast, ?_, hchain⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  have hw' := hmem (S.e w) (List.mem_map.mpr ⟨w, hw, rfl⟩)
  refine ⟨hw'.1, ?_⟩
  change p (S.level - (S.equiv ⟨h, hh⟩).1 (S.e w))
  rw [hval]
  simpa only [Equiv.symm_apply_apply] using hw'.2

/-- Exact uniform-law transport gives a comparison of crossing probabilities,
with all paths and threshold values retained. -/
theorem measureReal_le_transport {V : Type*} [Fintype V]
    {M : FiniteHomModel V} [Finite (Hom M)] [Nonempty (Hom M)]
    (S : HomSymmetry M) (D A B : Set V) (r : V → V → Prop) (p : ℤ → Prop) :
    (FiniteHomModel.uniformMeasure M).real (HeightCrossing D A B r p) ≤
      (FiniteHomModel.uniformMeasure M).real (TransportCrossing S D A B r p) := by
  have hmap := S.map_uniformMeasure
  have heq := congrArg (fun μ : Measure (Hom M) =>
    μ.real (TransportCrossing S D A B r p)) hmap
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete] at heq
  rw [← heq]
  exact measureReal_mono (source_subset_preimage_transport S D A B r p)

/-- The four arcs and two connection relations of a quad. -/
structure Quad (V : Type*) where
  D : Set V
  ab : Set V
  cd : Set V
  bc : Set V
  da : Set V
  horizontalRel : V → V → Prop
  verticalRel : V → V → Prop

/-- Horizontal `h ≥ m` crossing. -/
def horizontalGe {V : Type*} [Fintype V] {M : FiniteHomModel V}
    (Q : Quad V) (m : ℤ) : Set (Hom M) :=
  HeightCrossing Q.D Q.ab Q.cd Q.horizontalRel (fun t => m ≤ t)

/-- Vertical `h ≤ m` crossing. -/
def verticalLe {V : Type*} [Fintype V] {M : FiniteHomModel V}
    (Q : Quad V) (m : ℤ) : Set (Hom M) :=
  HeightCrossing Q.D Q.bc Q.da Q.verticalRel (fun t => t ≤ m)

/-- Inclusion of vertical thresholds, at the level of genuine paths. -/
theorem verticalLe_zero_subset_one {V : Type*} [Fintype V]
    {M : FiniteHomModel V} (Q : Quad V) :
    verticalLe (M := M) Q 0 ⊆ verticalLe (M := M) Q 1 := by
  rintro h ⟨γ, hne, hhead, hlast, hmem, hchain⟩
  refine ⟨γ, hne, hhead, hlast, ?_, hchain⟩
  intro z hz
  exact ⟨(hmem z hz).1, by have := (hmem z hz).2; omega⟩

/-- **Symmetric-quad comparison.** This is exactly the probability half of
DCHLRR's symmetric RSW argument. `hdual` is the planar blocking equality,
and `hcompare` is the source symmetry/CBC comparison. -/
theorem one_half_le_horizontal_of_dual_of_compare {V : Type*} [Fintype V]
    (M : FiniteHomModel V) [Finite (Hom M)] [Nonempty (Hom M)]
    (Q : Quad V)
    (hdual : horizontalGe (M := M) Q 1 = (verticalLe (M := M) Q 0)ᶜ)
    (hcompare : (FiniteHomModel.uniformMeasure M).real (verticalLe (M := M) Q 1) ≤
      (FiniteHomModel.uniformMeasure M).real (horizontalGe (M := M) Q 1)) :
    (1 / 2 : ℝ) ≤
      (FiniteHomModel.uniformMeasure M).real (horizontalGe (M := M) Q 1) := by
  let μ := FiniteHomModel.uniformMeasure M
  have hzero : μ.real (verticalLe (M := M) Q 0) ≤ μ.real (verticalLe (M := M) Q 1) :=
    measureReal_mono (verticalLe_zero_subset_one Q)
  have hcompl : μ.real (horizontalGe (M := M) Q 1) = 1 - μ.real (verticalLe (M := M) Q 0) := by
    rw [hdual, measureReal_compl MeasurableSet.of_discrete]
    simp [Measure.real]
  rw [hcompl] at hcompare ⊢
  linarith

/-- **Level-two rotational reflection form.** No CBC premise is needed when
rotation composed with `h ↦ 2-h` transports the vertical `h ≤ 1` event exactly
onto the horizontal `h ≥ 1` event. The planar duality premise remains the
literal blocking equality; all other steps are proved on the uniform Hom law. -/
theorem one_half_le_horizontal_of_levelTwo_reflection {V : Type*} [Fintype V]
    (M : FiniteHomModel V) [Finite (Hom M)] [Nonempty (Hom M)]
    (S : HomSymmetry M) (Q : Quad V)
    (hlevel : S.level = 2)
    (hD : S.e '' Q.D = Q.D)
    (hab : S.e '' Q.bc = Q.ab)
    (hcd : S.e '' Q.da = Q.cd)
    (hrel : S.targetRelation Q.verticalRel = Q.horizontalRel)
    (hdual : horizontalGe (M := M) Q 1 = (verticalLe (M := M) Q 0)ᶜ) :
    (1 / 2 : ℝ) ≤
      (FiniteHomModel.uniformMeasure M).real (horizontalGe (M := M) Q 1) := by
  apply one_half_le_horizontal_of_dual_of_compare M Q hdual
  have hle := measureReal_le_transport S Q.D Q.bc Q.da Q.verticalRel
    (fun t : ℤ => t ≤ 1)
  have heq : TransportCrossing S Q.D Q.bc Q.da Q.verticalRel
      (fun t : ℤ => t ≤ 1) = horizontalGe (M := M) Q 1 := by
    unfold TransportCrossing horizontalGe HeightCrossing
    rw [hD, hab, hcd, hrel, hlevel]
    congr 1
    funext g
    congr 1
    funext z
    exact propext (by omega)
  rw [heq] at hle
  exact hle

end
end SquareIce.RaySpinka.SymmetricQuad
