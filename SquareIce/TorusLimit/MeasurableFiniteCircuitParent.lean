import SquareIce.Components.FiniteParentExternalBoundary
import SquareIce.Components.AlmostEverywhereActualBand
import SquareIce.TorusLimit.PlanarExternalReachability

/-!
# Finite-record measurable selection of an immediate external parent

A finite record consists of actual odd-component seeds and literal signed
agreement circuits. On environments carrying that record, the geometry uses
the native component potentials and fills and the Jordan bounded sides of
those circuits. Activity is measurable through the native zero-on-infinite
potential. Since the circuit polygons are fixed, the complete consecutive-
parent relation is measurable as well.

On the subtype where a child has an immediate parent, least-code selection
therefore gives a measurable parent function. The parent is unique under the
explicit `NestingAlternationInputAt` hypothesis, and has strict Jordan
nesting and exact boundary-sign reversal. This is a local finite-record
result, not a full-plane nesting theorem or a probability statement.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators Topology
open Set Filter Classical

namespace SquareIce.FiniteParentExternalBoundary.MeasurableFiniteCircuitParent

open Components ComponentBandBridge InfiniteVolume TorusLimit

noncomputable section

/-- Native data determining a finite family of signed-circuit records.
The signs and circuit lengths are fixed; validity on an environment is a
separate proposition below. -/
structure FiniteSignedCircuitRecord (ι : Type*) where
  seed : ι → Lattice
  sign : ι → ℤ
  sign_values : ∀ i, sign i = 1 ∨ sign i = -1
  circuit : ι → List Lattice
  circuit_pos : ∀ i, 0 < (circuit i).dropLast.length

namespace FiniteSignedCircuitRecord

variable {ι : Type*} (F : FiniteSignedCircuitRecord ι)

/-- The polygon determined solely by the record, independently of its proof
in any particular environment. -/
def polygon (i : ι) : Pick.LatticePolygon :=
  closedListPolygon (F.circuit i).dropLast (F.circuit_pos i)

/-- The finite component and literal signed-circuit requirements on one
actual square-ice environment. -/
def Valid (ω : Environment) : Prop := ∀ i,
  FiniteComponentAt (F.seed i) ω ∧
    SignedAgreementCircuit (normalizedHeight ω) (F.sign i) (F.circuit i)

/-- Environments carrying exactly the chosen finite signed-circuit record. -/
abbrev EnvironmentOfRecord := {ω : Environment // F.Valid ω}

lemma finite (ω : F.EnvironmentOfRecord) (i : ι) :
    (complementComponent (normalizedHeight ω.1) (F.seed i)).Finite :=
  (ω.2 i).1

lemma signedCircuit (ω : F.EnvironmentOfRecord) (i : ι) :
    SignedAgreementCircuit (normalizedHeight ω.1) (F.sign i) (F.circuit i) :=
  (ω.2 i).2

/-- The polygon of the realized circuit is definitionally the fixed record
polygon; changing the height or its validity proof changes no geometry. -/
lemma agreementCircuitPolygon_eq (ω : F.EnvironmentOfRecord) (i : ι) :
    agreementCircuitPolygon (F.signedCircuit ω i) = F.polygon i := rfl

/-- Native finite-component geometry on a fixed signed-circuit record.
No support or nesting clause is included in the record itself. -/
noncomputable def geometry (ω : F.EnvironmentOfRecord) :
    Geometry ι (ℝ × ℝ) Lattice where
  toAmbient := integerToPlane
  potential i := componentPotential (normalizedHeight ω.1) (F.seed i) (F.finite ω i)
  fill i := planeFill (normalizedHeight ω.1) (F.seed i) (F.finite ω i)
  interior i := boundedComplementInterior (F.polygon i)
  boundarySign := F.sign
  boundarySign_values := F.sign_values
  fill_bounded i := planeFill_bounded (normalizedHeight ω.1) (F.seed i) (F.finite ω i)

/-- The literal circuit is exactly the one whose Jordan interior is used. -/
lemma interior_eq (ω : F.EnvironmentOfRecord) (i : ι) :
    (F.geometry ω).interior i = boundedComplementInterior
      (agreementCircuitPolygon (F.signedCircuit ω i)) := by
  rw [F.agreementCircuitPolygon_eq ω i]
  rfl

/-- The native potential and fill are unchanged by the record construction. -/
lemma potential_eq (ω : F.EnvironmentOfRecord) (i : ι) :
    (F.geometry ω).potential i = componentPotential
      (normalizedHeight ω.1) (F.seed i) (F.finite ω i) := rfl

lemma fill_eq (ω : F.EnvironmentOfRecord) (i : ι) :
    (F.geometry ω).fill i = planeFill
      (normalizedHeight ω.1) (F.seed i) (F.finite ω i) := rfl

/-- Package the source-simple compatibility proof for the realized geometry. -/
noncomputable def sourceSimple (ω : F.EnvironmentOfRecord) :
    SourceSimpleFiniteGeometry (normalizedHeight ω.1) ι where
  geometry := F.geometry ω
  seed := F.seed
  finite := F.finite ω
  circuit := F.circuit
  signedCircuit := F.signedCircuit ω
  potential_eq := F.potential_eq ω
  fill_eq := F.fill_eq ω
  interior_eq := F.interior_eq ω

/-- On the finite record, activity is the measurable zero-on-infinite native
potential being nonzero. -/
lemma active_iff (ω : F.EnvironmentOfRecord) (i : ι) (x : Lattice) :
    (F.geometry ω).Active i x ↔
      componentPotentialOrZero (normalizedHeight ω.1) (F.seed i) x ≠ 0 := by
  change componentPotential (normalizedHeight ω.1) (F.seed i) (F.finite ω i) x ≠ 0 ↔ _
  rw [componentPotentialOrZero_of_finite (F.finite ω i)]

/-- Construct a fixed record directly from the newly proved `IsCycles`-only
ordered external circuits. The output records both the exhaustive external-
edge identity and the native component signs; arbitrary hole-enclosing
circuits cannot be supplied to this constructor. -/
theorem exists_record_of_isCycles
    (ω : Environment) (seed : ι → Lattice) (oddSeed : ∀ i, OddFace (seed i))
    (hC : ∀ i, (complementComponent (normalizedHeight ω) (seed i)).Finite)
    (S : ∀ i, ExteriorInterfaceSeed
      (BoundedOddComponent.ofSeed (seed i) (oddSeed i) (hC i)))
    (he : ∀ i, ((S i).u, (S i).z) ∈ planarExternalBoundaryEdges (normalizedHeight ω)
      (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
        (Pick.toReal (BoundedOddComponent.ofSeed (seed i) (oddSeed i) (hC i)).representative)))
    (hcyc : ∀ i, (planarExternalBoundaryGraph
      (BoundedOddComponent.ofSeed (seed i) (oddSeed i) (hC i))).IsCycles) :
    ∃ F : FiniteSignedCircuitRecord ι, F.Valid ω ∧ F.seed = seed ∧
      (∀ i, F.sign i = (BoundedOddComponent.ofSeed (seed i) (oddSeed i) (hC i)).potential
        (BoundedOddComponent.ofSeed (seed i) (oddSeed i) (hC i)).representative) ∧
      ∀ i, ∃ p : (dualBoundaryGraph
          (complementComponent (normalizedHeight ω) (seed i))).Walk (S i).u (S i).u,
        p.IsCycle ∧
        (∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
          (u, z) ∈ planarExternalBoundaryEdges (normalizedHeight ω)
            (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
              (Pick.toReal (BoundedOddComponent.ofSeed (seed i) (oddSeed i) (hC i)).representative))) ∧
        p.support = F.circuit i := by
  let C := fun i => BoundedOddComponent.ofSeed (seed i) (oddSeed i) (hC i)
  choose p hpc hpe hps using fun i =>
    exists_ordered_planarExternalBoundary_of_isCycles (C i) (S i) (he i) (hcyc i)
  let F : FiniteSignedCircuitRecord ι :=
    { seed := seed
      sign := fun i => (C i).potential (C i).representative
      sign_values i := by
        exact componentPotential_seed_eq_one_or_neg_one (normalizedHeight ω)
          (C i).2.2.choose_spec.1 (C i).finite_complementComponent_representative
      circuit := fun i => (p i).support
      circuit_pos i := by
        have hlen := (hps i).2.2.2
        simp only [List.length_dropLast]
        omega }
  have hvalid : F.Valid ω := by
    intro i
    exact ⟨hC i, hps i⟩
  refine ⟨F, hvalid, rfl, fun _i => rfl, ?_⟩
  intro i
  exact ⟨p i, hpc i, hpe i, rfl⟩

section RecordMeasurability

/-- Record validity is arrow-cylinder measurable: both finite components and
fixed signed circuits are finite-height conditions. -/
theorem measurable_valid [Countable ι] : MeasurableSet {ω : Environment | F.Valid ω} := by
  rw [measurableSet_setOfPred]
  apply Measurable.forall
  intro i
  exact measurableSet_setOfPred.mp
    ((_root_.SquareIce.ComponentBandBridge.measurableSet_finiteComponentAt (F.seed i)).inter
      (measurableSet_fixedAgreementCircuit (F.sign i) (F.circuit i)))

/-- Activity of each recorded component is measurable on the record subtype. -/
theorem measurable_active (i : ι) (x : Lattice) :
    Measurable (fun ω : F.EnvironmentOfRecord => (F.geometry ω).Active i x) := by
  have hm : Measurable (fun ω : F.EnvironmentOfRecord =>
      componentPotentialOrZero (normalizedHeight ω.1) (F.seed i) x) :=
    (_root_.SquareIce.ComponentBandBridge.measurable_componentPotentialOrZero (F.seed i) x).comp
      measurable_subtype_coe
  have hs : MeasurableSet {ω : F.EnvironmentOfRecord |
      componentPotentialOrZero (normalizedHeight ω.1) (F.seed i) x ≠ 0} := by
    change MeasurableSet {ω : F.EnvironmentOfRecord |
      ¬componentPotentialOrZero (normalizedHeight ω.1) (F.seed i) x = 0}
    rw [← Set.compl_ofPred]
    exact (measurableSet_eq_fun hm measurable_const).compl
  exact measurableSet_setOfPred.mp (by
    convert hs using 1
    ext ω
    exact F.active_iff ω i x)

/-- Strict interior precedence is independent of the environment on a fixed circuit record. -/
theorem measurable_prec (c d : ι) :
    Measurable (fun _ω : F.EnvironmentOfRecord => (F.geometry _ω).Prec c d) := by
  rw [← measurableSet_setOfPred]
  change MeasurableSet {_ω : F.EnvironmentOfRecord |
    boundedComplementInterior (F.polygon c) ⊂ boundedComplementInterior (F.polygon d)}
  exact MeasurableSet.const _

/-- The full immediate-parent relation, including the no-intermediate-
component clause, is measurable on the finite record. -/
theorem measurable_consecutiveAt [Countable ι] (x : Lattice) (c p : ι) :
    Measurable (fun ω : F.EnvironmentOfRecord =>
      (F.geometry ω).ConsecutiveAt x c p) := by
  apply Measurable.and (F.measurable_active c x)
  apply Measurable.and (F.measurable_active p x)
  apply Measurable.and (F.measurable_prec c p)
  apply Measurable.forall
  intro e
  apply Measurable.imp (F.measurable_active e x)
  rw [← measurableSet_setOfPred]
  change MeasurableSet {_ω : F.EnvironmentOfRecord |
    ¬(boundedComplementInterior (F.polygon c) ⊂ boundedComplementInterior (F.polygon e) ∧
      boundedComplementInterior (F.polygon e) ⊂ boundedComplementInterior (F.polygon p))}
  exact MeasurableSet.const _

end RecordMeasurability

/-- A child together with a record environment in which an immediate parent
actually exists. -/
abbrev ParentEnvironment (x : Lattice) (c : ι) :=
  {ω : F.EnvironmentOfRecord // ∃ p, (F.geometry ω).ConsecutiveAt x c p}

variable {x : Lattice} {c : ι}

section Selection

variable [Fintype ι] [Nonempty ι]

/-- Total decoding of a natural number into the nonempty finite index type. -/
noncomputable def indexOfNat (n : ℕ) : ι :=
  (Fintype.equivFin ι).symm (Fin.ofNat (Fintype.card ι) n)

/-- The standard finite code of an index. -/
noncomputable def indexCode (i : ι) : ℕ := (Fintype.equivFin ι i).val

lemma indexOfNat_indexCode (i : ι) : indexOfNat (indexCode i) = i := by
  have hfin : Fin.ofNat (Fintype.card ι) ((Fintype.equivFin ι) i).val =
      (Fintype.equivFin ι) i := by
    apply Fin.ext
    simp only [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt ((Fintype.equivFin ι) i).2
  unfold indexOfNat indexCode
  rw [hfin]
  exact (Fintype.equivFin ι).symm_apply_apply i

lemma exists_parentCode (ω : F.ParentEnvironment x c) :
    ∃ n : ℕ, (F.geometry ω.1).ConsecutiveAt x c (indexOfNat n) := by
  obtain ⟨p, hp⟩ := ω.2
  refine ⟨indexCode p, ?_⟩
  rw [indexOfNat_indexCode]
  exact hp

/-- The coded consecutive-parent relation on the nonempty parent subtype. -/
def parentCodePredicate (n : ℕ) (ω : F.ParentEnvironment x c) : Prop :=
  (F.geometry ω.1).ConsecutiveAt x c (indexOfNat n)

/-- Least code of an immediate parent. -/
noncomputable def parentCode (ω : F.ParentEnvironment x c) : ℕ :=
  Nat.find (F.exists_parentCode ω)

/-- The measurably selected immediate parent. -/
noncomputable def selectedParent (ω : F.ParentEnvironment x c) : ι :=
  indexOfNat (F.parentCode ω)

/-- The selected entry is an actual immediate parent of the prescribed child. -/
theorem selectedParent_consecutive (ω : F.ParentEnvironment x c) :
    (F.geometry ω.1).ConsecutiveAt x c (F.selectedParent ω) := by
  simpa only [selectedParent, parentCode, parentCodePredicate] using
    Nat.find_spec (F.exists_parentCode ω)

/-- Each coded parent relation is measurable. -/
theorem measurableSet_parentCodePredicate (n : ℕ) :
    MeasurableSet {ω : F.ParentEnvironment x c | F.parentCodePredicate n ω} := by
  exact ((F.measurable_consecutiveAt x c (indexOfNat n)).comp
    measurable_subtype_coe).setOf

/-- Parent selection is measurable, not merely classical choice. -/
theorem measurable_selectedParent [MeasurableSpace ι] :
    Measurable (F.selectedParent (x := x) (c := c)) := by
  unfold selectedParent parentCode
  exact Measurable.find (fun _ => measurable_const)
    (F.measurableSet_parentCodePredicate) (F.exists_parentCode)

omit [Fintype ι] [Nonempty ι] in
/-- An immediate parent of a fixed child is unique under the same explicit
nesting interface used by the finite ordered-parent construction. -/
theorem consecutive_parent_unique {N : ∀ ω : F.EnvironmentOfRecord,
    NestingAlternationInputAt (F.geometry ω) x}
    {p q : ι} (ω : F.ParentEnvironment x c)
    (hp : (F.geometry ω.1).ConsecutiveAt x c p)
    (hq : (F.geometry ω.1).ConsecutiveAt x c q) : p = q := by
  rcases (N ω.1).nested hp.2.1 hq.2.1 with heq | hpq | hqp
  · exact heq
  · exact False.elim (hq.2.2.2 p hp.2.1 ⟨hp.2.2.1, hpq⟩)
  · exact False.elim (hp.2.2.2 q hq.2.1 ⟨hq.2.2.1, hqp⟩)

/-- Consequently the measurable selector returns every concurrent candidate. -/
theorem selectedParent_eq_of_consecutive {N : ∀ ω : F.EnvironmentOfRecord,
    NestingAlternationInputAt (F.geometry ω) x}
    (ω : F.ParentEnvironment x c) {p : ι}
    (hp : (F.geometry ω.1).ConsecutiveAt x c p) : F.selectedParent ω = p :=
  F.consecutive_parent_unique (N := N) ω (F.selectedParent_consecutive ω) hp

/-- Genuine strict Jordan nesting of child and selected parent. -/
theorem selectedParent_prec (ω : F.ParentEnvironment x c) :
    (F.geometry ω.1).Prec c (F.selectedParent ω) :=
  (F.selectedParent_consecutive ω).2.2.1

/-- Both the child and selected parent are active at the prescribed face. -/
theorem selectedParent_active (ω : F.ParentEnvironment x c) :
    (F.geometry ω.1).Active c x ∧
      (F.geometry ω.1).Active (F.selectedParent ω) x :=
  ⟨(F.selectedParent_consecutive ω).1, (F.selectedParent_consecutive ω).2.1⟩

/-- Exact consecutive external-sign reversal, retaining the nesting interface
as an explicit hypothesis rather than deriving it from an arbitrary hole. -/
theorem selectedParent_sign_reversal {N : ∀ ω : F.EnvironmentOfRecord,
    NestingAlternationInputAt (F.geometry ω) x}
    (ω : F.ParentEnvironment x c) :
    (F.geometry ω.1).boundarySign (F.selectedParent ω) =
      -(F.geometry ω.1).boundarySign c :=
  (N ω.1).sign_alternation (F.selectedParent_consecutive ω)

end Selection

end FiniteSignedCircuitRecord

end
end SquareIce.FiniteParentExternalBoundary.MeasurableFiniteCircuitParent
