import SquareIce.Components.Geometry.DualFill

/-! # Bounded complementary components indexed by their sets of odd faces -/

namespace SquareIce

/-- A bounded complementary component, indexed by its actual set of faces.
Different seeds in the same component therefore name the same object. -/
def BoundedOddComponent (h : ℤ × ℤ → ℤ) :=
  {C : Set (ℤ × ℤ) // C.Finite ∧ ∃ v, OddFace v ∧ complementComponent h v = C}

namespace BoundedOddComponent

variable {h : ℤ × ℤ → ℤ}

/-- The component at an odd face, when it is finite. -/
def ofSeed (v : ℤ × ℤ) (hv : OddFace v) (hf : (complementComponent h v).Finite) :
    BoundedOddComponent h :=
  ⟨complementComponent h v, hf, v, hv, rfl⟩

theorem ofSeed_eq_of_mem {v w : ℤ × ℤ} (hv : OddFace v) (hw : OddFace w)
    (hf : (complementComponent h v).Finite) (hg : (complementComponent h w).Finite)
    (hmem : w ∈ complementComponent h v) :
    ofSeed v hv hf = ofSeed w hw hg := by
  apply Subtype.ext
  ext z
  exact ⟨fun hz => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hmem) hz,
    fun hz => Relation.EqvGen.trans _ _ _ hmem hz⟩

open Classical

/-- An odd face in the component, used to access the native definitions. -/
noncomputable def representative (C : BoundedOddComponent h) : ℤ × ℤ :=
  C.2.2.choose

theorem complementComponent_representative (C : BoundedOddComponent h) :
    complementComponent h C.representative = C.1 :=
  C.2.2.choose_spec.2

theorem finite_complementComponent_representative (C : BoundedOddComponent h) :
    (complementComponent h C.representative).Finite := by
  rw [C.complementComponent_representative]
  exact C.2.1

/-- The existing finite component potential, now indexed by the component. -/
noncomputable def potential (C : BoundedOddComponent h) (z : ℤ × ℤ) : ℤ :=
  componentPotential h C.representative C.finite_complementComponent_representative z

/-- The existing discrete dual fill, now indexed by the component. -/
noncomputable def fill (C : BoundedOddComponent h) : Set (ℤ × ℤ) :=
  dualFill h C.representative C.finite_complementComponent_representative

theorem potential_ofSeed (v : ℤ × ℤ) (hv : OddFace v)
    (hf : (complementComponent h v).Finite) (z : ℤ × ℤ) :
    (ofSeed v hv hf).potential z = componentPotential h v hf z := by
  let C := ofSeed v hv hf
  have hcomp : complementComponent h C.representative = complementComponent h v :=
    C.complementComponent_representative
  have hg : HasGradient (componentPotential h C.representative
      C.finite_complementComponent_representative)
      (componentForm 1 (evenSpin h) (complementComponent h v)) := by
    rw [← hcomp]
    exact componentPotential_gradient _ _ _
  exact congrFun (finiteSupported_primitive_unique hg (componentPotential_gradient h v hf)
    (componentPotential_finite _ _ _) (componentPotential_finite h v hf)) z

theorem fill_ofSeed (v : ℤ × ℤ) (hv : OddFace v) (hf : (complementComponent h v).Finite) :
    (ofSeed v hv hf).fill = dualFill h v hf := by
  let C := ofSeed v hv hf
  have hcomp : complementComponent h C.representative = complementComponent h v :=
    C.complementComponent_representative
  have hbound : finiteCoordinateBound C.finite_complementComponent_representative =
      finiteCoordinateBound hf := by
    unfold finiteCoordinateBound
    rw [Set.Finite.toFinset_inj.mpr hcomp]
  ext z
  change (¬ ZeroConnected (componentForm 1 (evenSpin h)
    (complementComponent h C.representative)) z
    (exteriorAnchor (finiteCoordinateBound C.finite_complementComponent_representative))) ↔
    (¬ ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h v)) z
      (exteriorAnchor (finiteCoordinateBound hf)))
  rw [hbound, hcomp]

end BoundedOddComponent

end SquareIce
