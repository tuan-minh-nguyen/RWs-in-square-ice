import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.UniformSpace.Uniformizable
import SquareIce.InfiniteVolume.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The full-plane ice configuration space is compact metrizable

The topology is the cylinder topology, transported through the Boolean arrow
field.  The ice rule is a closed condition.  This gives a genuine compact
metrizable Borel space on which finite-torus cylinder laws have weak cluster
points.  No compactness of normalized (unbounded) height functions is used.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory Set TopologicalSpace Topology
open SquareIce

namespace SquareIce.EnvironmentCompact

open InfiniteVolume

abbrev BitField := Axis × Lattice → Bool
abbrev IntField := Axis × Lattice → ℤ

/-- Encode an integer sign as a bit. -/
def bitOfInt (a : ℤ) : Bool := decide (a = 1)

/-- Decode a bit as an element of `{-1,1}`. -/
def intOfBit (b : Bool) : ℤ := if b then 1 else -1

@[simp] lemma bitOfInt_intOfBit (b : Bool) : bitOfInt (intOfBit b) = b := by
  cases b <;> simp [bitOfInt, intOfBit]

lemma intOfBit_bitOfInt {a : ℤ} (ha : a = 1 ∨ a = -1) :
    intOfBit (bitOfInt a) = a := by
  rcases ha with rfl | rfl <;> decide

/-- All arrow evaluations as a Boolean product field. -/
def bitField (ω : Environment) : BitField :=
  fun q => bitOfInt (arrow q.1 ω q.2)

/-- Convert a Boolean field to an integer arrow field. -/
def intFieldOfBitField (u : BitField) : IntField :=
  fun q => intOfBit (u q)

/-- Convert an integer arrow field to a Boolean field. -/
def bitFieldOfIntField (u : IntField) : BitField :=
  fun q => bitOfInt (u q)

lemma intFieldOfBitField_bitField (ω : Environment) :
    intFieldOfBitField (bitField ω) = arrowField ω := by
  funext q
  exact intOfBit_bitOfInt (arrow_pm q.1 ω q.2)

@[simp] lemma bitFieldOfIntField_arrowField (ω : Environment) :
    bitFieldOfIntField (arrowField ω) = bitField ω := rfl

/-- The ice rule for a raw Boolean product field. -/
def RawIce (u : BitField) : Prop :=
  ∀ x, intOfBit (u (0, x)) - intOfBit (u (0, x - (1, 0))) +
    (intOfBit (u (1, x)) - intOfBit (u (1, x - (0, 1)))) = 0

lemma rawIce_bitField (ω : Environment) : RawIce (bitField ω) := by
  intro x
  have h := ω.ice x
  have h0 := intOfBit_bitOfInt (ω.omega1_pm x)
  have h0' := intOfBit_bitOfInt (ω.omega1_pm (x - (1, 0)))
  have h1 := intOfBit_bitOfInt (ω.omega2_pm x)
  have h1' := intOfBit_bitOfInt (ω.omega2_pm (x - (0, 1)))
  change intOfBit (bitOfInt (ω.omega1 x)) - intOfBit (bitOfInt (ω.omega1 (x - (1, 0)))) +
    (intOfBit (bitOfInt (ω.omega2 x)) - intOfBit (bitOfInt (ω.omega2 (x - (0, 1))))) = 0
  rw [h0, h0', h1, h1']
  exact h

/-- Reconstruct a full-plane ice environment from a raw field satisfying the
ice rule.  Both `±1` conditions hold by definition of `intOfBit`. -/
def ofRaw (u : BitField) (hu : RawIce u) : Environment where
  omega1 x := intOfBit (u (0, x))
  omega2 x := intOfBit (u (1, x))
  omega1_pm x := by cases u (0, x) <;> simp [intOfBit]
  omega2_pm x := by cases u (1, x) <;> simp [intOfBit]
  ice := hu

@[simp] lemma bitField_ofRaw (u : BitField) (hu : RawIce u) :
    bitField (ofRaw u hu) = u := by
  funext q
  rcases q with ⟨i, x⟩
  fin_cases i <;> simp [bitField, ofRaw]

lemma bitField_injective : Function.Injective bitField := by
  intro ω η h
  have hf := congrArg intFieldOfBitField h
  rw [intFieldOfBitField_bitField, intFieldOfBitField_bitField] at hf
  apply Environment.ext
  · funext x
    exact congrFun hf (0, x)
  · funext x
    exact congrFun hf (1, x)

theorem range_bitField : Set.range bitField = {u | RawIce u} := by
  ext u
  constructor
  · rintro ⟨ω, rfl⟩
    exact rawIce_bitField ω
  · intro hu
    exact ⟨ofRaw u hu, bitField_ofRaw u hu⟩

/-- The scalar ice-rule function at one vertex. -/
def rawIceFunction (x : Lattice) (u : BitField) : ℤ :=
  intOfBit (u (0, x)) - intOfBit (u (0, x - (1, 0))) +
    (intOfBit (u (1, x)) - intOfBit (u (1, x - (0, 1))))

lemma continuous_intOfBit : Continuous intOfBit := continuous_of_discreteTopology

lemma continuous_bit_coordinate (q : Axis × Lattice) :
    Continuous (fun u : BitField => intOfBit (u q)) :=
  continuous_intOfBit.comp (continuous_apply q)

lemma continuous_rawIceFunction (x : Lattice) : Continuous (rawIceFunction x) := by
  exact (((continuous_bit_coordinate (0, x)).sub
    (continuous_bit_coordinate (0, x - (1, 0)))).add
    ((continuous_bit_coordinate (1, x)).sub
    (continuous_bit_coordinate (1, x - (0, 1)))))

lemma isClosed_rawIce : IsClosed {u | RawIce u} := by
  have hset : {u | RawIce u} = ⋂ x, {u | rawIceFunction x u = 0} := by
    ext u
    simp [RawIce, rawIceFunction]
  rw [hset]
  exact isClosed_iInter (fun x => isClosed_eq (continuous_rawIceFunction x) continuous_const)

/-- The cylinder topology on actual ice environments. -/
instance environmentTopologicalSpace : TopologicalSpace Environment :=
  TopologicalSpace.induced bitField inferInstance

lemma isInducing_bitField : IsInducing bitField := ⟨rfl⟩

lemma isClosedEmbedding_bitField : IsClosedEmbedding bitField where
  toIsEmbedding := ⟨isInducing_bitField, bitField_injective⟩
  isClosed_range := by rw [range_bitField]; exact isClosed_rawIce

instance environmentCompactSpace : CompactSpace Environment :=
  isClosedEmbedding_bitField.compactSpace

instance environmentT2Space : T2Space Environment :=
  isClosedEmbedding_bitField.isEmbedding.t2Space

instance environmentSecondCountableTopology : SecondCountableTopology Environment :=
  isClosedEmbedding_bitField.isEmbedding.secondCountableTopology

instance environmentMetrizableSpace : MetrizableSpace Environment :=
  isClosedEmbedding_bitField.isEmbedding.metrizableSpace

@[continuity, fun_prop]
lemma continuous_bitField : Continuous bitField := isInducing_bitField.continuous

lemma continuous_arrow (i : Axis) (x : Lattice) :
    Continuous (fun ω : Environment => arrow i ω x) := by
  have h : Continuous (fun ω : Environment => intOfBit (bitField ω (i, x))) :=
    continuous_intOfBit.comp ((continuous_apply (i, x)).comp continuous_bitField)
  have heq : (fun ω : Environment => arrow i ω x) =
      (fun ω => intOfBit (bitField ω (i, x))) := by
    funext ω
    exact (intOfBit_bitOfInt (arrow_pm i ω x)).symm
  rw [heq]
  exact h

lemma continuous_translate (z : Lattice) : Continuous (translate z) := by
  rw [continuous_induced_rng]
  apply continuous_pi
  intro q
  rcases q with ⟨i, x⟩
  simp only [Function.comp_def, bitField, arrow_translate]
  change Continuous (fun ω => bitOfInt (arrow i ω (x + z)))
  have h : Continuous (fun ω : Environment => arrow i ω (x + z)) := continuous_arrow i (x + z)
  have hb : Continuous (bitOfInt : ℤ → Bool) := continuous_of_discreteTopology
  exact hb.comp h

lemma continuous_reverse : Continuous SquareIce.reverse := by
  rw [continuous_induced_rng]
  apply continuous_pi
  intro q
  rcases q with ⟨i, x⟩
  simp only [Function.comp_def, bitField, arrow_reverse]
  change Continuous (fun ω => bitOfInt (-arrow i ω x))
  have h : Continuous (fun ω : Environment => -arrow i ω x) := (continuous_arrow i x).neg
  have hb : Continuous (bitOfInt : ℤ → Bool) := continuous_of_discreteTopology
  exact hb.comp h

end SquareIce.EnvironmentCompact

namespace SquareIce.EnvironmentCompact

open InfiniteVolume

lemma measurable_intFieldOfBitField : Measurable intFieldOfBitField := by
  apply measurable_pi_lambda _
  intro q
  exact Measurable.of_discrete.comp (measurable_pi_apply q)

lemma measurable_bitFieldOfIntField : Measurable bitFieldOfIntField := by
  apply measurable_pi_lambda _
  intro q
  exact Measurable.of_discrete.comp (measurable_pi_apply q)

/-- The Boolean and integer presentations generate exactly the same cylinder
sigma-algebra on full-plane ice environments. -/
lemma measurableSpace_eq_comap_bitField :
    (inferInstance : MeasurableSpace Environment) =
      MeasurableSpace.comap bitField inferInstance := by
  change MeasurableSpace.comap arrowField inferInstance = _
  apply le_antisymm
  · apply MeasurableSpace.comap_le_comap_of_eq_comp intFieldOfBitField
      measurable_intFieldOfBitField
    funext ω
    exact (intFieldOfBitField_bitField ω).symm
  · apply MeasurableSpace.comap_le_comap_of_eq_comp bitFieldOfIntField
      measurable_bitFieldOfIntField
    funext ω
    exact (bitFieldOfIntField_arrowField ω).symm

instance environmentBorelSpace : BorelSpace Environment where
  measurable_eq := by
    refine measurableSpace_eq_comap_bitField.trans ?_
    rw [show environmentTopologicalSpace =
      TopologicalSpace.induced bitField inferInstance from rfl, borel_comap]
    exact congrArg (MeasurableSpace.comap bitField)
      (BorelSpace.measurable_eq (α := BitField))

end SquareIce.EnvironmentCompact
