import SquareIce.Probability.RaySpinkaGeneralHeight
import SquareIce.Probability.RaySpinkaFinite
import SquareIce.TorusLimit.GraphComponentSubmodular
import SquareIce.TorusLimit.FiniteMonotoneFKG
import SquareIce.TorusLimit.TorusHeightHolley
import SquareIce.TorusLimit.AdaptedRawStationaryOrderedCoupling
import SquareIce.TorusLimit.FinitePeriodicSchedule

/-!
# Finite planar signed and absolute-height monotonicity

Ray--Spinka's actual finite `Hom(D,B,κ)` model. Heights are integer functions
on finite square-lattice domains, with unit jumps and even values on the even
sublattice. Boundary values are extended-integer intervals on `Bpos ∪ Bsym`.
The absolute-height law has the signed-component weight `2^k`.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinkaPlanarFKG

open SimpleGraph

noncomputable section

local instance planarFKGPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- An interval in `EInt`, intersected with the integers. -/
def IntegerInterval (a b : EInt) : Set ℤ := {z | a ≤ (z : EInt) ∧ (z : EInt) ≤ b}

@[simp] lemma mem_IntegerInterval {a b : EInt} {z : ℤ} :
    z ∈ IntegerInterval a b ↔ a ≤ (z : EInt) ∧ (z : EInt) ≤ b := Iff.rfl

/-- Ray--Spinka's height normalization on a subset of the square lattice. -/
def IsPlanarHeight (D : Set Lattice) (h : D → ℤ) : Prop :=
  RaySpinkaGeneralHeight.IsHeightOn D h ∧
    ∀ v : D, EvenVertex v.1 → Even (h v)

/-- Two source heights have the same parity at both ends of every internal
edge. At an isolated odd vertex no compatibility condition is needed. -/
lemma planarHeight_modEq_two_of_adj {D : Set Lattice}
    {h k : D → ℤ} (hh : IsPlanarHeight D h) (hk : IsPlanarHeight D k)
    {u v : D} (huv : (RaySpinkaGeneralHeight.latticeGraph.induce D).Adj u v) :
    h u ≡ k u [ZMOD 2] ∧ h v ≡ k v [ZMOD 2] := by
  have huv' : ColoringAdjacent u.1 v.1 := huv
  have hstep_h := hh.1 huv
  have hstep_k := hk.1 huv
  have hpar : EvenVertex u.1 ↔ ¬ EvenVertex v.1 :=
    evenVertex_iff_not_of_adjacent huv'
  have aux {a b c d : ℤ} (hab : |a - b| = 1) (hcd : |c - d| = 1)
      (ha : Even a) (hc : Even c) : a ≡ c [ZMOD 2] ∧ b ≡ d [ZMOD 2] := by
    rcases ha with ⟨a', rfl⟩
    rcases hc with ⟨c', rfl⟩
    rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hab with hab | hab
    <;> rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hcd with hcd | hcd
    <;> constructor <;> simp only [Int.ModEq] <;> omega
  by_cases hu : EvenVertex u.1
  · exact aux hstep_h hstep_k (hh.2 u hu) (hk.2 u hu)
  · have hv : EvenVertex v.1 := by
      by_contra hv
      exact hu (hpar.mpr hv)
    rcases hh.2 v hv with ⟨b, hb⟩
    rcases hk.2 v hv with ⟨d, hd⟩
    have hs := hh.1 huv.symm
    have ht := hk.1 huv.symm
    rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hs with hs | hs
    <;> rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp ht with ht | ht
    <;> constructor <;> simp only [Int.ModEq] <;> omega

/-- The finite source height lattice. -/
def planarHeightSublattice (D : Set Lattice) : Sublattice (D → ℤ) where
  carrier := {h | IsPlanarHeight D h}
  supClosed' := by
    intro h hh k hk
    constructor
    · intro u v huv
      exact (TorusLimit.abs_max_min_sub_eq_one
        (planarHeight_modEq_two_of_adj hh hk huv).1
        (planarHeight_modEq_two_of_adj hh hk huv).2
        (hh.1 huv) (hk.1 huv)).1
    · intro v hv
      rcases hh.2 v hv with ⟨a, ha⟩
      rcases hk.2 v hv with ⟨b, hb⟩
      exact ⟨max a b, by change max (h v) (k v) = _; rw [ha, hb]; omega⟩
  infClosed' := by
    intro h hh k hk
    constructor
    · intro u v huv
      exact (TorusLimit.abs_max_min_sub_eq_one
        (planarHeight_modEq_two_of_adj hh hk huv).1
        (planarHeight_modEq_two_of_adj hh hk huv).2
        (hh.1 huv) (hk.1 huv)).2
    · intro v hv
      rcases hh.2 v hv with ⟨a, ha⟩
      rcases hk.2 v hv with ⟨b, hb⟩
      exact ⟨min a b, by change min (h v) (k v) = _; rw [ha, hb]; omega⟩

/-- Compatible signed heights before boundary conditioning. -/
abbrev PlanarHeight (D : Set Lattice) := ↥(planarHeightSublattice D)

noncomputable instance planarHeightDistribLattice (D : Set Lattice) :
    DistribLattice (PlanarHeight D) :=
  inferInstanceAs (DistribLattice ↥(planarHeightSublattice D))

@[simp] lemma planarHeight_sup_apply {D : Set Lattice}
    (h k : PlanarHeight D) (v : D) : (h ⊔ k).1 v = max (h.1 v) (k.1 v) := rfl

@[simp] lemma planarHeight_inf_apply {D : Set Lattice}
    (h k : PlanarHeight D) (v : D) : (h ⊓ k).1 v = min (h.1 v) (k.1 v) := rfl

/-- Pointwise absolute values again form a source height. -/
def planarAbs {D : Set Lattice} (h : PlanarHeight D) : PlanarHeight D where
  val := fun v => |h.1 v|
  property := by
    constructor
    · intro u v huv
      have hh := h.2.1 huv
      change abs (|h.1 u| - |h.1 v|) = 1
      have hab : h.1 v = h.1 u - 1 ∨ h.1 v = h.1 u + 1 := by
        rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hh with hd | hd
        · left; omega
        · right; omega
      rcases hab with hy | hy <;> rw [hy]
      · set a := h.1 u
        rcases le_or_gt a 0 with ha | ha
        · rw [abs_of_nonpos ha, abs_of_nonpos (by omega : a - 1 ≤ 0)]
          have he : -a - (-(a - 1)) = (-1 : ℤ) := by ring
          rw [he]
          norm_num
        · by_cases ha1 : a = 1
          · norm_num [ha1]
          · rw [abs_of_nonneg (by omega : 0 ≤ a),
              abs_of_nonneg (by omega : 0 ≤ a - 1)]
            norm_num
      · set a := h.1 u
        rcases le_or_gt a (-1) with ha | ha
        · rw [abs_of_nonpos (by omega : a ≤ 0),
            abs_of_nonpos (by omega : a + 1 ≤ 0)]
          norm_num
        · by_cases ha0 : a = 0
          · norm_num [ha0]
          · rw [abs_of_nonneg (by omega : 0 ≤ a),
              abs_of_nonneg (by omega : 0 ≤ a + 1)]
            norm_num
    · intro v hv
      rcases h.2.2 v hv with ⟨a, ha⟩
      refine ⟨|a|, ?_⟩
      change |h.1 v| = |a| + |a|
      rw [ha]
      rcases le_total 0 a with hna | hna
      · rw [abs_of_nonneg (add_nonneg hna hna), abs_of_nonneg hna]
      · rw [abs_of_nonpos (add_nonpos hna hna), abs_of_nonpos hna]
        ring

@[simp] lemma planarAbs_apply {D : Set Lattice} (h : PlanarHeight D) (v : D) :
    (planarAbs h).1 v = |h.1 v| := rfl

/-- Nonnegative absolute-height profiles. -/
def planarProfileSublattice (D : Set Lattice) : Sublattice (D → ℤ) where
  carrier := {h | IsPlanarHeight D h ∧ ∀ v, 0 ≤ h v}
  supClosed' := by
    intro h hh k hk
    exact ⟨(planarHeightSublattice D).supClosed hh.1 hk.1,
      fun v => le_max_of_le_left (hh.2 v)⟩
  infClosed' := by
    intro h hh k hk
    exact ⟨(planarHeightSublattice D).infClosed hh.1 hk.1,
      fun v => le_min (hh.2 v) (hk.2 v)⟩

abbrev PlanarProfile (D : Set Lattice) := ↥(planarProfileSublattice D)

noncomputable instance planarProfileDistribLattice (D : Set Lattice) :
    DistribLattice (PlanarProfile D) :=
  inferInstanceAs (DistribLattice ↥(planarProfileSublattice D))

@[simp] lemma planarProfile_sup_apply {D : Set Lattice}
    (x y : PlanarProfile D) (v : D) :
    (x ⊔ y).1 v = max (x.1 v) (y.1 v) := rfl

@[simp] lemma planarProfile_inf_apply {D : Set Lattice}
    (x y : PlanarProfile D) (v : D) :
    (x ⊓ y).1 v = min (x.1 v) (y.1 v) := rfl

/-- The absolute profile of a signed height. -/
def planarProfileOfHeight {D : Set Lattice} (h : PlanarHeight D) : PlanarProfile D where
  val := (planarAbs h).1
  property := ⟨(planarAbs h).2, fun _ => abs_nonneg _⟩

@[simp] lemma planarProfileOfHeight_apply {D : Set Lattice}
    (h : PlanarHeight D) (v : D) : (planarProfileOfHeight h).1 v = |h.1 v| := rfl

/-- Literal `Bpos ⊔ Bsym` interval boundary data on `D`. -/
structure PlanarBoundaryData (D : Set Lattice) where
  Bpos : Set D
  Bsym : Set D
  lower : D → EInt
  upper : D → EInt
  ordered : ∀ v, lower v ≤ upper v
  disjoint : Disjoint Bpos Bsym
  positive : ∀ v ∈ Bpos, IntegerInterval (lower v) (upper v) ⊆ Set.Ici 1
  symmetric : ∀ v ∈ Bsym,
    IntegerInterval (lower v) (upper v) = -IntegerInterval (lower v) (upper v)

namespace PlanarBoundaryData

variable {D : Set Lattice} (C : PlanarBoundaryData D)

def boundary : Set D := C.Bpos ∪ C.Bsym

def κ (v : D) : Set ℤ := IntegerInterval (C.lower v) (C.upper v)

lemma value_pos {v : D} (hv : v ∈ C.Bpos) {z : ℤ} (hz : z ∈ C.κ v) : 0 < z := by
  exact lt_of_lt_of_le (by omega : (0 : ℤ) < 1) (C.positive v hv hz)

lemma neg_mem_κ {v : D} (hv : v ∈ C.Bsym) {z : ℤ} (hz : z ∈ C.κ v) : -z ∈ C.κ v := by
  change -z ∈ IntegerInterval (C.lower v) (C.upper v)
  rw [C.symmetric v hv]
  exact Set.neg_mem_neg.mpr hz

lemma abs_mem_κ_iff {v : D} (hv : v ∈ C.Bsym) (z : ℤ) :
    |z| ∈ C.κ v ↔ z ∈ C.κ v := by
  constructor
  · intro hz
    rcases le_total 0 z with hzn | hzn
    · rwa [abs_of_nonneg hzn] at hz
    · rw [abs_of_nonpos hzn] at hz
      simpa using C.neg_mem_κ hv hz
  · intro hz
    rcases le_total 0 z with hzn | hzn
    · rwa [abs_of_nonneg hzn]
    · rw [abs_of_nonpos hzn]
      exact C.neg_mem_κ hv hz

end PlanarBoundaryData

/-- Membership in the actual finite `Hom(D,B,κ)`. -/
def SignedCondition {D : Set Lattice} (C : PlanarBoundaryData D)
    (h : PlanarHeight D) : Prop := ∀ v ∈ C.boundary, h.1 v ∈ C.κ v

/-- Compatibility of a nonnegative exterior profile with the same data. -/
def AbsoluteCondition {D : Set Lattice} (C : PlanarBoundaryData D)
    (x : PlanarProfile D) : Prop := ∀ v ∈ C.boundary, x.1 v ∈ C.κ v

/-- The ambient signed weight is uniform on the actual `Hom` set. -/
def signedRawWeight {D : Set Lattice} (C : PlanarBoundaryData D)
    (h : PlanarHeight D) : ℝ := if SignedCondition C h then 1 else 0

/-- The source's ordered signed interval comparison on the same `B`. -/
structure SignedBoundaryOrder {D : Set Lattice}
    (C C' : PlanarBoundaryData D) : Prop where
  boundary_eq : C.boundary = C'.boundary
  lower_le : ∀ v, C.lower v ≤ C'.lower v
  upper_le : ∀ v, C.upper v ≤ C'.upper v

/-- The source's ordered nonnegative endpoint comparison on the same `B`.
`Bpos` may grow, so `Bsym` correspondingly shrinks. -/
structure BoundaryOrder {D : Set Lattice}
    (C C' : PlanarBoundaryData D) : Prop where
  boundary_eq : C.boundary = C'.boundary
  Bpos_subset : C.Bpos ⊆ C'.Bpos
  lower_le : ∀ v, C.lower v ≤ C'.lower v
  upper_le : ∀ v, C.upper v ≤ C'.upper v

/-- Meet/join closure for ordered signed interval data. -/
theorem signed_condition_inf_sup {D : Set Lattice}
    {C C' : PlanarBoundaryData D} (hCC' : SignedBoundaryOrder C C')
    {h : PlanarHeight D} (hh : SignedCondition C h)
    {k : PlanarHeight D} (hk : SignedCondition C' k) :
    SignedCondition C (h ⊓ k) ∧ SignedCondition C' (h ⊔ k) := by
  constructor
  · intro v hv
    have hv' : v ∈ C'.boundary := hCC'.boundary_eq ▸ hv
    have a := hh v hv
    have b := hk v hv'
    change C.lower v ≤ (min (h.1 v) (k.1 v) : EInt) ∧
      (min (h.1 v) (k.1 v) : EInt) ≤ C.upper v
    change C.lower v ≤ (h.1 v : EInt) ∧ (h.1 v : EInt) ≤ C.upper v at a
    change C'.lower v ≤ (k.1 v : EInt) ∧ (k.1 v : EInt) ≤ C'.upper v at b
    exact ⟨le_min a.1 ((hCC'.lower_le v).trans b.1),
      (min_le_left _ _).trans a.2⟩
  · intro v hv
    have hv' : v ∈ C.boundary := hCC'.boundary_eq.symm ▸ hv
    have a := hh v hv'
    have b := hk v hv
    change C'.lower v ≤ (max (h.1 v) (k.1 v) : EInt) ∧
      (max (h.1 v) (k.1 v) : EInt) ≤ C'.upper v
    change C.lower v ≤ (h.1 v : EInt) ∧ (h.1 v : EInt) ≤ C.upper v at a
    change C'.lower v ≤ (k.1 v : EInt) ∧ (k.1 v : EInt) ≤ C'.upper v at b
    have hklower : C'.lower v ≤ (max (h.1 v : EInt) (k.1 v : EInt)) :=
      le_trans b.1 (le_max_right _ _)
    exact ⟨hklower, max_le (a.2.trans (hCC'.upper_le v)) b.2⟩


/-- The internal nearest-neighbour graph of `D`. -/
abbrev planarGraph (D : Set Lattice) : SimpleGraph D :=
  RaySpinkaGeneralHeight.latticeGraph.induce D

/-- Positive vertices of an exterior absolute profile. -/
abbrev positiveSupport {D : Set Lattice} (x : PlanarProfile D) : Set D :=
  {v | 0 < x.1 v}

abbrev positiveSupportGraph {D : Set Lattice} (x : PlanarProfile D) :
    SimpleGraph (positiveSupport x) := (planarGraph D).induce (positiveSupport x)

abbrev PositiveComponent {D : Set Lattice} (x : PlanarProfile D) :=
  (positiveSupportGraph x).ConnectedComponent

/-- Components whose sign is fixed by positive boundary wiring. -/
def ComponentTouches {D : Set Lattice} (x : PlanarProfile D)
    (B : Set D) (c : PositiveComponent x) : Prop :=
  ∃ u : positiveSupport x, u.1 ∈ B ∧ (positiveSupportGraph x).connectedComponentMk u = c

/-- Precisely the independently signed components in DCHLRR's formula. -/
abbrev FreeComponent {D : Set Lattice} (x : PlanarProfile D) (B : Set D) :=
  {c : PositiveComponent x // ¬ ComponentTouches x B c}

/-- The exact exterior-profile weight. -/
noncomputable def absoluteRawWeight {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (x : PlanarProfile D) : ℝ :=
  if AbsoluteCondition C x then 2 ^ Fintype.card (FreeComponent x C.Bpos) else 0

/-- Signed heights satisfying exactly the adapted boundary conditions. -/
abbrev SignedHom {D : Set Lattice} (C : PlanarBoundaryData D) :=
  {h : PlanarHeight D // SignedCondition C h}

/-- Compatible exterior nonnegative profiles. -/
abbrev AbsoluteHom {D : Set Lattice} (C : PlanarBoundaryData D) :=
  {x : PlanarProfile D // AbsoluteCondition C x}

/-- Admissibility: the actual `Hom` set is finite and nonempty. -/
class Admissible {D : Set Lattice} (C : PlanarBoundaryData D) : Prop where
  finite : Finite (SignedHom C)
  nonempty : Nonempty (SignedHom C)

/-- Positive-support graph with one additional root wired to `B`. -/
def rootedPositiveGraph {D : Set Lattice} (ξ : PlanarProfile D)
    (B : Set (D)) : SimpleGraph (Option (D)) where
  Adj x y := match x, y with
    | none, some v => v ∈ B ∧ 0 < ξ.1 v
    | some u, none => u ∈ B ∧ 0 < ξ.1 u
    | some u, some v => (planarGraph D).Adj u v ∧
        0 < ξ.1 u ∧ 0 < ξ.1 v
    | none, none => False
  symm := ⟨by
    intro x y h
    cases x with
    | none => cases y <;> exact h
    | some u =>
      cases y with
      | none => exact h
      | some v => exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by
    intro x
    cases x <;> simp⟩

@[simp] lemma rootedPositiveGraph_none_some {D : Set Lattice}
    (ξ : PlanarProfile D) (B : Set (D)) (v : D) :
    (rootedPositiveGraph ξ B).Adj none (some v) ↔
      v ∈ B ∧ 0 < ξ.1 v := Iff.rfl

@[simp] lemma rootedPositiveGraph_some_none {D : Set Lattice}
    (ξ : PlanarProfile D) (B : Set (D)) (u : D) :
    (rootedPositiveGraph ξ B).Adj (some u) none ↔
      u ∈ B ∧ 0 < ξ.1 u := Iff.rfl

@[simp] lemma rootedPositiveGraph_some_some {D : Set Lattice}
    (ξ : PlanarProfile D) (B : Set (D)) (u v : D) :
    (rootedPositiveGraph ξ B).Adj (some u) (some v) ↔
      (planarGraph D).Adj u v ∧ 0 < ξ.1 u ∧
        0 < ξ.1 v := Iff.rfl

/-- Embedding of the ordinary positive-support graph in its rooted version. -/
def positiveSupportToRootedHom {D : Set Lattice} (ξ : PlanarProfile D)
    (B : Set (D)) : positiveSupportGraph ξ →g rootedPositiveGraph ξ B where
  toFun u := some u.1
  map_rel' := by
    intro u v huv
    exact ⟨huv, u.2, v.2⟩

/-- The vertex at a zero height is isolated in the rooted graph. -/
lemma rootedPositiveGraph_isolated_of_eq_zero {D : Set Lattice}
    {ξ : PlanarProfile D} (B : Set (D)) {u : D}
    (hu : ξ.1 u = 0) {x : Option (D)} :
    ¬ (rootedPositiveGraph ξ B).Adj (some u) x := by
  cases x <;> simp [hu]

lemma eq_of_rooted_reachable_of_eq_zero_left {D : Set Lattice}
    {ξ : PlanarProfile D} (B : Set (D)) {u : D}
    (hu : ξ.1 u = 0) {x : Option (D)}
    (h : (rootedPositiveGraph ξ B).Reachable (some u) x) : some u = x := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons huv p => exact False.elim (rootedPositiveGraph_isolated_of_eq_zero B hu huv)

/-- Progress along a rooted walk either wires the initial positive component
or remains in that ordinary positive-support component. -/
def RootedProgress {D : Set Lattice} {ξ : PlanarProfile D}
    (B : Set (D)) (u : positiveSupport ξ) : Option (D) → Prop
  | none => ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u)
  | some v => ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u) ∨
      ∃ hv : 0 < ξ.1 v, (positiveSupportGraph ξ).Reachable u ⟨v, hv⟩

lemma rootedProgress_step {D : Set Lattice} {ξ : PlanarProfile D}
    (B : Set (D)) (u : positiveSupport ξ) {x y : Option (D)}
    (hxy : (rootedPositiveGraph ξ B).Adj x y) :
    RootedProgress B u x → RootedProgress B u y := by
  cases x <;> cases y
  · exact False.elim hxy
  · rename_i v
    exact fun h => Or.inl h
  · rename_i v
    intro h
    by_cases ht : ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u)
    · exact ht
    · exfalso
      apply ht
      rcases h with ht | ⟨hv, huv⟩
      · exact ht
      · exact ⟨⟨v, hv⟩, hxy.1, ConnectedComponent.sound huv.symm⟩
  · rename_i v w
    intro h
    rcases h with ht | ⟨hv, huv⟩
    · exact Or.inl ht
    · refine Or.inr ⟨hxy.2.2, huv.trans ?_⟩
      exact (show (positiveSupportGraph ξ).Adj ⟨v, hv⟩ ⟨w, hxy.2.2⟩ from hxy.1).reachable

lemma rootedProgress_of_reachable {D : Set Lattice} {ξ : PlanarProfile D}
    (B : Set (D)) (u : positiveSupport ξ) {x : Option (D)}
    (h : (rootedPositiveGraph ξ B).Reachable (some u.1) x) : RootedProgress B u x := by
  obtain ⟨p⟩ := h
  have aux : ∀ {x y : Option (D)} (p : (rootedPositiveGraph ξ B).Walk x y),
      RootedProgress B u x → RootedProgress B u y := by
    intro x y p
    induction p with
    | nil => exact fun h => h
    | cons hxy p ih => exact fun h => ih (rootedProgress_step B u hxy h)
  apply aux p
  exact Or.inr ⟨u.2, SimpleGraph.Reachable.rfl⟩

lemma touches_of_rooted_reachable_root {D : Set Lattice} {ξ : PlanarProfile D}
    (B : Set (D)) (u : positiveSupport ξ)
    (h : (rootedPositiveGraph ξ B).Reachable (some u.1) none) :
    ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u) := by
  exact rootedProgress_of_reachable B u h

lemma rooted_reachable_root_of_touches {D : Set Lattice} {ξ : PlanarProfile D}
    (B : Set (D)) (u : positiveSupport ξ)
    (h : ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u)) :
    (rootedPositiveGraph ξ B).Reachable (some u.1) none := by
  obtain ⟨v, hvB, huv⟩ := h
  have hr : (positiveSupportGraph ξ).Reachable u v :=
    ConnectedComponent.exact huv.symm
  have hr' := hr.map (positiveSupportToRootedHom ξ B)
  have hw : (rootedPositiveGraph ξ B).Adj (some v.1) none := ⟨hvB, v.2⟩
  exact hr'.trans hw.reachable



local instance rootedPositiveComponentsNonrootPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Rooted components other than the boundary root. -/
abbrev RootedNonroot {D : Set Lattice} (ξ : PlanarProfile D)
    (B : Set (D)) :=
  {c : (rootedPositiveGraph ξ B).ConnectedComponent //
    c ≠ (rootedPositiveGraph ξ B).connectedComponentMk none}

/-- Vertices of zero height, which are isolated in the rooted graph. -/
abbrev ZeroSupport {D : Set Lattice} (ξ : PlanarProfile D) :=
  {u : D // ξ.1 u = 0}

lemma rootedComponent_eq_root_iff_touches {D : Set Lattice}
    (ξ : PlanarProfile D) (B : Set (D)) (c : PositiveComponent ξ) :
    ConnectedComponent.map (positiveSupportToRootedHom ξ B) c =
        (rootedPositiveGraph ξ B).connectedComponentMk none ↔
      ComponentTouches ξ B c := by
  constructor
  · intro h
    refine ConnectedComponent.ind
      (β := fun c => ConnectedComponent.map (positiveSupportToRootedHom ξ B) c =
        (rootedPositiveGraph ξ B).connectedComponentMk none → ComponentTouches ξ B c)
      (fun u hu => touches_of_rooted_reachable_root B u (ConnectedComponent.exact hu)) c h
  · refine ConnectedComponent.ind
      (β := fun c => ComponentTouches ξ B c →
        ConnectedComponent.map (positiveSupportToRootedHom ξ B) c =
          (rootedPositiveGraph ξ B).connectedComponentMk none)
      (fun u hu => ConnectedComponent.sound (rooted_reachable_root_of_touches B u hu)) c

/-- The disjoint sum of free components and zero vertices maps to non-root
components of the rooted graph. -/
def freeZeroToRootedNonroot {D : Set Lattice} (ξ : PlanarProfile D)
    (B : Set (D)) : FreeComponent ξ B ⊕ ZeroSupport ξ → RootedNonroot ξ B
  | .inl c => ⟨ConnectedComponent.map (positiveSupportToRootedHom ξ B) c.1,
      (rootedComponent_eq_root_iff_touches ξ B c.1).not.mpr c.2⟩
  | .inr u => ⟨(rootedPositiveGraph ξ B).connectedComponentMk (some u.1), by
      intro hu
      have hr := ConnectedComponent.exact hu
      have heq := eq_of_rooted_reachable_of_eq_zero_left B u.2 hr
      cases heq⟩

lemma freeZeroToRootedNonroot_injective {D : Set Lattice} (ξ : PlanarProfile D)
    (B : Set (D)) : Function.Injective (freeZeroToRootedNonroot ξ B) := by
  intro s t h
  cases s with
  | inl c =>
    obtain ⟨u, hu⟩ := c.1.nonempty_supp
    have huc : (positiveSupportGraph ξ).connectedComponentMk u = c.1 :=
      (c.1.mem_supp_iff u).mp hu
    have hcu : ¬ ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u) := by
      simpa only [huc] using c.2
    cases t with
    | inl d =>
      obtain ⟨v, hv⟩ := d.1.nonempty_supp
      have hvc : (positiveSupportGraph ξ).connectedComponentMk v = d.1 :=
        (d.1.mem_supp_iff v).mp hv
      apply congrArg Sum.inl
      apply Subtype.ext
      change c.1 = d.1
      rw [← huc, ← hvc]
      replace h := congrArg Subtype.val h
      change ConnectedComponent.map (positiveSupportToRootedHom ξ B) c.1 =
        ConnectedComponent.map (positiveSupportToRootedHom ξ B) d.1 at h
      rw [← huc, ← hvc] at h
      have hp := rootedProgress_of_reachable B u (ConnectedComponent.exact h)
      rcases hp with ht | ⟨hvpos, huv⟩
      · exact False.elim (hcu ht)
      · exact ConnectedComponent.sound huv
    | inr z =>
      exfalso
      replace h := congrArg Subtype.val h
      change ConnectedComponent.map (positiveSupportToRootedHom ξ B) c.1 =
        (rootedPositiveGraph ξ B).connectedComponentMk (some z.1) at h
      rw [← huc] at h
      have hp := rootedProgress_of_reachable B u (ConnectedComponent.exact h)
      rcases hp with ht | ⟨hzpos, huv⟩
      · exact hcu ht
      · rw [z.2] at hzpos
        exact (lt_irrefl 0 hzpos)
  | inr z =>
    cases t with
    | inl c =>
      exfalso
      obtain ⟨u, hu⟩ := c.1.nonempty_supp
      have huc : (positiveSupportGraph ξ).connectedComponentMk u = c.1 :=
        (c.1.mem_supp_iff u).mp hu
      have hcu : ¬ ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u) := by
        simpa only [huc] using c.2
      replace h := congrArg Subtype.val h
      change (rootedPositiveGraph ξ B).connectedComponentMk (some z.1) =
        ConnectedComponent.map (positiveSupportToRootedHom ξ B) c.1 at h
      rw [← huc] at h
      have hp := rootedProgress_of_reachable B u (ConnectedComponent.exact h.symm)
      rcases hp with ht | ⟨hzpos, huv⟩
      · exact hcu ht
      · rw [z.2] at hzpos
        exact (lt_irrefl 0 hzpos)
    | inr w =>
      apply congrArg Sum.inr
      apply Subtype.ext
      replace h := congrArg Subtype.val h
      change (rootedPositiveGraph ξ B).connectedComponentMk (some z.1) =
        (rootedPositiveGraph ξ B).connectedComponentMk (some w.1) at h
      exact Option.some.inj (eq_of_rooted_reachable_of_eq_zero_left B z.2
        (ConnectedComponent.exact h))

lemma freeZeroToRootedNonroot_surjective {D : Set Lattice} (ξ : PlanarProfile D)
    (B : Set (D)) : Function.Surjective (freeZeroToRootedNonroot ξ B) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hx⟩ := c.nonempty_supp
  have hxc : (rootedPositiveGraph ξ B).connectedComponentMk x = c :=
    (c.mem_supp_iff x).mp hx
  cases x with
  | none => exact False.elim (hc hxc.symm)
  | some v =>
    by_cases hv : 0 < ξ.1 v
    · let u : positiveSupport ξ := ⟨v, hv⟩
      have hu : (rootedPositiveGraph ξ B).connectedComponentMk (some u.1) = c := hxc
      have hfree : ¬ ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u) := by
        intro ht
        apply hc
        rw [← hu]
        exact ConnectedComponent.sound (rooted_reachable_root_of_touches B u ht)
      refine ⟨.inl ⟨(positiveSupportGraph ξ).connectedComponentMk u, hfree⟩,
        Subtype.ext ?_⟩
      exact hu
    · have hv0 : ξ.1 v = 0 := by
        have hvnonneg : 0 ≤ ξ.1 v := ξ.2.2 v
        omega
      refine ⟨.inr ⟨v, hv0⟩, Subtype.ext ?_⟩
      exact hxc

/-- Exact decomposition of non-root components. -/
def freeZeroRootedNonrootEquiv {D : Set Lattice} (ξ : PlanarProfile D)
    (B : Set (D)) : FreeComponent ξ B ⊕ ZeroSupport ξ ≃ RootedNonroot ξ B :=
  Equiv.ofBijective (freeZeroToRootedNonroot ξ B)
    ⟨freeZeroToRootedNonroot_injective ξ B, freeZeroToRootedNonroot_surjective ξ B⟩

/-- Adjoining the distinguished root recovers every rooted component. -/
def optionNonrootRootedEquiv {D : Set Lattice} (ξ : PlanarProfile D)
    (B : Set (D)) : Option (RootedNonroot ξ B) ≃
      (rootedPositiveGraph ξ B).ConnectedComponent where
  toFun
    | none => (rootedPositiveGraph ξ B).connectedComponentMk none
    | some c => c.1
  invFun c := if hc : c = (rootedPositiveGraph ξ B).connectedComponentMk none
    then none else some ⟨c, hc⟩
  left_inv
    | none => by simp
    | some c => by simp [c.2]
  right_inv c := by
    by_cases hc : c = (rootedPositiveGraph ξ B).connectedComponentMk none
    · subst c
      simp
    · simp [hc]

/-- The rooted component count is the free-component count plus the number of
zero vertices and the one root component. -/
theorem card_free_add_card_zero_add_one_eq_card_rooted {D : Set Lattice} [Fintype D]
    (ξ : PlanarProfile D) (B : Set (D)) :
    Nat.card (FreeComponent ξ B) + Nat.card (ZeroSupport ξ) + 1 =
      Nat.card (rootedPositiveGraph ξ B).ConnectedComponent := by
  letI : Finite (PositiveComponent ξ) := TorusLimit.finite_connectedComponent _
  calc
    Nat.card (FreeComponent ξ B) + Nat.card (ZeroSupport ξ) + 1 =
        Nat.card (Option (FreeComponent ξ B ⊕ ZeroSupport ξ)) := by
      rw [Finite.card_option, Nat.card_sum]
    _ = Nat.card (Option (RootedNonroot ξ B)) :=
      Nat.card_congr (Equiv.optionCongr (freeZeroRootedNonrootEquiv ξ B))
    _ = Nat.card (rootedPositiveGraph ξ B).ConnectedComponent :=
      Nat.card_congr (optionNonrootRootedEquiv ξ B)


/-- All source heights have equal coordinate parity along an internal edge. -/
lemma planarProfile_modEq_two_of_adj {D : Set Lattice}
    (x y : PlanarProfile D) {u v : D} (huv : (planarGraph D).Adj u v) :
    x.1 u ≡ y.1 u [ZMOD 2] ∧ x.1 v ≡ y.1 v [ZMOD 2] :=
  planarHeight_modEq_two_of_adj x.2.1 y.2.1 huv

/-- A zero endpoint of one profile forces the other profile to be positive at
an adjacent vertex. -/
lemma positive_of_eq_zero_adj_planar {D : Set Lattice}
    (x y : PlanarProfile D) {u v : D} (huv : (planarGraph D).Adj u v)
    (hzero : x.1 u = 0) : 0 < y.1 v := by
  have hnonneg : 0 ≤ y.1 v := y.2.2 v
  by_contra hnot
  have hyzero : y.1 v = 0 := by omega
  have hstep := x.2.1.1 huv
  rw [hzero, zero_sub] at hstep
  have hxnonneg : 0 ≤ x.1 v := x.2.2 v
  have hxv : x.1 v = 1 := by
    rw [abs_neg, abs_eq_self.mpr hxnonneg] at hstep
    omega
  have hpar := (planarProfile_modEq_two_of_adj x y huv).2
  rw [hxv, hyzero] at hpar
  norm_num [Int.ModEq] at hpar

/-- On an internal edge, positivity at both ends of a maximum is witnessed by
one and the same profile. -/
lemma one_profile_pos_of_max_pos_adj_planar {D : Set Lattice}
    (x y : PlanarProfile D) {u v : D} (huv : (planarGraph D).Adj u v)
    (hu : 0 < max (x.1 u) (y.1 u)) (hv : 0 < max (x.1 v) (y.1 v)) :
    (0 < x.1 u ∧ 0 < x.1 v) ∨ (0 < y.1 u ∧ 0 < y.1 v) := by
  have hxu0 := x.2.2 u
  have hxv0 := x.2.2 v
  have hyu0 := y.2.2 u
  have hyv0 := y.2.2 v
  by_cases hxu : 0 < x.1 u
  · by_cases hxv : 0 < x.1 v
    · exact Or.inl ⟨hxu, hxv⟩
    · right
      have hxvz : x.1 v = 0 := by omega
      have hyu := positive_of_eq_zero_adj_planar x y huv.symm hxvz
      have hyv : 0 < y.1 v := by rwa [hxvz, max_eq_right hyv0] at hv
      exact ⟨hyu, hyv⟩
  · right
    have hxuz : x.1 u = 0 := by omega
    have hyv := positive_of_eq_zero_adj_planar x y huv hxuz
    have hyu : 0 < y.1 u := by rwa [hxuz, max_eq_right hyu0] at hu
    exact ⟨hyu, hyv⟩

/-- Intersection of two rooted positive-support graphs. -/
theorem rootedPositiveGraph_inter {D : Set Lattice}
    (x y : PlanarProfile D) (B C : Set D) (hBC : B ⊆ C) :
    rootedPositiveGraph x B ⊓ rootedPositiveGraph y C =
      rootedPositiveGraph (x ⊓ y) B := by
  ext u v
  cases u with
  | none =>
    cases v with
    | none => simp
    | some v =>
      simp only [rootedPositiveGraph_none_some, inf_adj]
      have hCv : v ∈ C → v ∈ C := id
      constructor
      · rintro ⟨⟨hvB, hx⟩, -, hy⟩
        exact ⟨hvB, lt_min hx hy⟩
      · rintro ⟨hvB, hxy⟩
        rw [planarProfile_inf_apply] at hxy
        exact ⟨⟨hvB, lt_of_lt_of_le hxy (min_le_left _ _)⟩,
          hBC hvB, lt_of_lt_of_le hxy (min_le_right _ _)⟩
  | some u =>
    cases v with
    | none =>
      simp only [rootedPositiveGraph_some_none, inf_adj]
      constructor
      · rintro ⟨⟨huB, hx⟩, -, hy⟩
        exact ⟨huB, lt_min hx hy⟩
      · rintro ⟨huB, hxy⟩
        rw [planarProfile_inf_apply] at hxy
        exact ⟨⟨huB, lt_of_lt_of_le hxy (min_le_left _ _)⟩,
          hBC huB, lt_of_lt_of_le hxy (min_le_right _ _)⟩
    | some v =>
      simp only [rootedPositiveGraph_some_some, inf_adj]
      rw [planarProfile_inf_apply, planarProfile_inf_apply]
      constructor
      · rintro ⟨⟨huv, hxu, hxv⟩, -, hyu, hyv⟩
        exact ⟨huv, lt_min hxu hyu, lt_min hxv hyv⟩
      · rintro ⟨huv, hu, hv⟩
        exact ⟨⟨huv, lt_of_lt_of_le hu (min_le_left _ _),
            lt_of_lt_of_le hv (min_le_left _ _)⟩,
          huv, lt_of_lt_of_le hu (min_le_right _ _),
            lt_of_lt_of_le hv (min_le_right _ _)⟩

/-- Union of rooted graphs with nested wiring. The target profile is positive
on the larger positive boundary, exactly as adapted boundary data require. -/
theorem rootedPositiveGraph_union {D : Set Lattice}
    (x y : PlanarProfile D) (B C : Set D) (hBC : B ⊆ C)
    (hyC : ∀ v ∈ C, 0 < y.1 v) :
    rootedPositiveGraph x B ⊔ rootedPositiveGraph y C =
      rootedPositiveGraph (x ⊔ y) C := by
  ext u v
  cases u with
  | none =>
    cases v with
    | none => simp
    | some v =>
      simp only [rootedPositiveGraph_none_some, sup_adj]
      rw [planarProfile_sup_apply]
      constructor
      · rintro (⟨hvB, hx⟩ | ⟨hvC, hy⟩)
        · exact ⟨hBC hvB, lt_of_lt_of_le hx (le_max_left _ _)⟩
        · exact ⟨hvC, lt_of_lt_of_le hy (le_max_right _ _)⟩
      · rintro ⟨hvC, hxy⟩
        exact Or.inr ⟨hvC, hyC v hvC⟩
  | some u =>
    cases v with
    | none =>
      simp only [rootedPositiveGraph_some_none, sup_adj]
      rw [planarProfile_sup_apply]
      constructor
      · rintro (⟨huB, hx⟩ | ⟨hvC, hy⟩)
        · exact ⟨hBC huB, lt_of_lt_of_le hx (le_max_left _ _)⟩
        · exact ⟨hvC, lt_of_lt_of_le hy (le_max_right _ _)⟩
      · rintro ⟨huC, hxy⟩
        exact Or.inr ⟨huC, hyC u huC⟩
    | some v =>
      simp only [rootedPositiveGraph_some_some, sup_adj]
      rw [planarProfile_sup_apply, planarProfile_sup_apply]
      constructor
      · rintro (⟨huv, hxu, hxv⟩ | ⟨huv, hyu, hyv⟩)
        · exact ⟨huv, lt_of_lt_of_le hxu (le_max_left _ _),
            lt_of_lt_of_le hxv (le_max_left _ _)⟩
        · exact ⟨huv, lt_of_lt_of_le hyu (le_max_right _ _),
            lt_of_lt_of_le hyv (le_max_right _ _)⟩
      · rintro ⟨huv, hu, hv⟩
        rcases one_profile_pos_of_max_pos_adj_planar x y huv hu hv with hx | hy
        · exact Or.inl ⟨huv, hx.1, hx.2⟩
        · exact Or.inr ⟨huv, hy.1, hy.2⟩

/-- Zero cardinality as a finite indicator sum. -/
lemma card_zeroSupport_planar {D : Set Lattice} [Fintype D] (x : PlanarProfile D) :
    Nat.card (ZeroSupport x) = ∑ v : D, if x.1 v = 0 then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- The same zero-count identity holds for arbitrary nested wirings. -/
lemma card_zeroSupport_inf_sup_planar {D : Set Lattice} [Fintype D]
    (x y : PlanarProfile D) (B C : Set D) :
    Nat.card (ZeroSupport x) + Nat.card (ZeroSupport y) =
      Nat.card (ZeroSupport (x ⊓ y)) + Nat.card (ZeroSupport (x ⊔ y)) := by
  rw [card_zeroSupport_planar, card_zeroSupport_planar,
    card_zeroSupport_planar, card_zeroSupport_planar]
  simp_rw [planarProfile_inf_apply, planarProfile_sup_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hx := x.2.2 v
  have hy := y.2.2 v
  have hmin : min (x.1 v) (y.1 v) = 0 ↔ x.1 v = 0 ∨ y.1 v = 0 := by
    constructor <;> omega
  have hmax : max (x.1 v) (y.1 v) = 0 ↔ x.1 v = 0 ∧ y.1 v = 0 := by
    constructor <;> omega
  simp only [hmin, hmax]
  by_cases hx0 : x.1 v = 0 <;> by_cases hy0 : y.1 v = 0 <;> simp [hx0, hy0]

/-- Cross-wiring log-supermodularity of the number of independently signed
components. -/
theorem card_freeComponent_add_le_cross_inf_sup {D : Set Lattice} [Fintype D]
    (x y : PlanarProfile D) (B C : Set D) (hBC : B ⊆ C)
    (hyC : ∀ v ∈ C, 0 < y.1 v) :
    Nat.card (FreeComponent x B) + Nat.card (FreeComponent y C) ≤
      Nat.card (FreeComponent (x ⊓ y) B) + Nat.card (FreeComponent (x ⊔ y) C) := by
  have hgraph := TorusLimit.card_components_add_le_card_inter_add_card_union
    (rootedPositiveGraph x B) (rootedPositiveGraph y C)
  rw [rootedPositiveGraph_inter x y B C hBC,
    rootedPositiveGraph_union x y B C hBC hyC] at hgraph
  have hx := card_free_add_card_zero_add_one_eq_card_rooted x B
  have hy := card_free_add_card_zero_add_one_eq_card_rooted y C
  have hmin := card_free_add_card_zero_add_one_eq_card_rooted (x ⊓ y) B
  have hmax := card_free_add_card_zero_add_one_eq_card_rooted (x ⊔ y) C
  have hzero := card_zeroSupport_inf_sup_planar x y B C
  omega

lemma absoluteCondition_Bpos_pos {D : Set Lattice} {C : PlanarBoundaryData D}
    {x : PlanarProfile D} (hx : AbsoluteCondition C x) {v : D} (hv : v ∈ C.Bpos) :
    0 < x.1 v := C.value_pos hv (hx v (Or.inl hv))

/-- The compatible absolute supports have the required mixed meet/join closure. -/
theorem absolute_condition_inf_sup {D : Set Lattice}
    {C C' : PlanarBoundaryData D} (hCC' : BoundaryOrder C C')
    {x : PlanarProfile D} (hx : AbsoluteCondition C x)
    {y : PlanarProfile D} (hy : AbsoluteCondition C' y) :
    AbsoluteCondition C (x ⊓ y) ∧ AbsoluteCondition C' (x ⊔ y) := by
  -- This proof depends only on the boundary intervals, not on sign clusters.
  have hsigned : SignedBoundaryOrder C C' :=
    ⟨hCC'.boundary_eq, hCC'.lower_le, hCC'.upper_le⟩
  let xh : PlanarHeight D := ⟨x.1, x.2.1⟩
  let yh : PlanarHeight D := ⟨y.1, y.2.1⟩
  have hxh : SignedCondition C xh := hx
  have hyh : SignedCondition C' yh := hy
  have h := signed_condition_inf_sup hsigned hxh hyh
  exact h

/-- Global Holley inequality for the literal signed-component weights of two
ordered adapted boundary conditions. -/
theorem absoluteRawWeight_cross_holley {D : Set Lattice} [Fintype D]
    {C C' : PlanarBoundaryData D} (hCC' : BoundaryOrder C C')
    (x y : PlanarProfile D) :
    absoluteRawWeight C x * absoluteRawWeight C' y ≤
      absoluteRawWeight C (x ⊓ y) * absoluteRawWeight C' (x ⊔ y) := by
  by_cases hx : AbsoluteCondition C x
  · by_cases hy : AbsoluteCondition C' y
    · have hxy := absolute_condition_inf_sup hCC' hx hy
      have hypos : ∀ v ∈ C'.Bpos, 0 < y.1 v :=
        fun _ hv => absoluteCondition_Bpos_pos hy hv
      have hk := card_freeComponent_add_le_cross_inf_sup x y C.Bpos C'.Bpos
        hCC'.Bpos_subset hypos
      simp only [absoluteRawWeight, if_pos hx, if_pos hy,
        if_pos hxy.1, if_pos hxy.2]
      simp only [← Nat.card_eq_fintype_card]
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hk
    · simp [absoluteRawWeight, hy]
      positivity
  · simp [absoluteRawWeight, hx]
    positivity

/-- The finite union of the two supports used in a cross-Holley comparison. -/
private abbrev UnionSubtype {α : Type*} (p q : α → Prop) := {a : α // p a ∨ q a}

private def unionSublattice {α : Type*} [DistribLattice α] (p q : α → Prop)
    (hp : ∀ {a b}, p a → p b → p (a ⊓ b) ∧ p (a ⊔ b))
    (hq : ∀ {a b}, q a → q b → q (a ⊓ b) ∧ q (a ⊔ b))
    (hpq : ∀ {a b}, p a → q b → p (a ⊓ b) ∧ q (a ⊔ b)) :
    Sublattice α where
  carrier := {a | p a ∨ q a}
  infClosed' := by
    intro a ha b hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (hp ha hb).1
    · exact Or.inl (hpq ha hb).1
    · exact Or.inl (by
        have h := (hpq hb ha).1
        simpa only [inf_comm] using h)
    · exact Or.inr (hq ha hb).1
  supClosed' := by
    intro a ha b hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (hp ha hb).2
    · exact Or.inr (hpq ha hb).2
    · exact Or.inr (by
        have h := (hpq hb ha).2
        simpa only [sup_comm] using h)
    · exact Or.inr (hq ha hb).2

private noncomputable def unionDistribLattice {α : Type*} [DistribLattice α]
    (p q : α → Prop)
    (hp : ∀ {a b}, p a → p b → p (a ⊓ b) ∧ p (a ⊔ b))
    (hq : ∀ {a b}, q a → q b → q (a ⊓ b) ∧ q (a ⊔ b))
    (hpq : ∀ {a b}, p a → q b → p (a ⊓ b) ∧ q (a ⊔ b)) :
    DistribLattice (UnionSubtype p q) :=
  inferInstanceAs (DistribLattice ↥(unionSublattice p q hp hq hpq))

private noncomputable instance unionFinite {α : Type*} (p q : α → Prop)
    [Finite (Subtype p)] [Finite (Subtype q)] : Finite (UnionSubtype p q) := by
  let e : Subtype p ⊕ Subtype q → UnionSubtype p q
    | .inl a => ⟨a.1, Or.inl a.2⟩
    | .inr b => ⟨b.1, Or.inr b.2⟩
  apply Finite.of_surjective e
  rintro ⟨a, ha | ha⟩
  · exact ⟨.inl ⟨a, ha⟩, rfl⟩
  · exact ⟨.inr ⟨a, ha⟩, rfl⟩

private lemma sum_left_on_union {α : Type*} (p q : α → Prop)
    [Fintype (UnionSubtype p q)] [Fintype (Subtype p)] (K : α → ℝ) :
    (∑ a : UnionSubtype p q, if p a.1 then K a.1 else 0) =
      ∑ a : Subtype p, K a.1 := by
  let e : (Subtype p) ≃ {a : UnionSubtype p q // p a.1} :=
    Equiv.mk (fun a => (⟨⟨a.1, Or.inl a.2⟩, a.2⟩ : {a : UnionSubtype p q // p a.1}))
      (fun a => (⟨a.1.1, a.2⟩ : Subtype p)) (fun _ => rfl) (fun _ => rfl)
  calc
    (∑ a : UnionSubtype p q, if p a.1 then K a.1 else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : UnionSubtype p q => p a.1), K a.1 := by
      rw [Finset.sum_filter]
    _ = ∑ a : {a : UnionSubtype p q // p a.1}, K a.1.1 := by
      apply Finset.sum_subtype
      simp
    _ = ∑ a : Subtype p, K a.1 := by
      symm
      exact Fintype.sum_equiv e (fun a => K a.1) (fun a => K a.1.1) (fun _ => rfl)

private lemma sum_right_on_union {α : Type*} (p q : α → Prop)
    [Fintype (UnionSubtype p q)] [Fintype (Subtype q)] (K : α → ℝ) :
    (∑ a : UnionSubtype p q, if q a.1 then K a.1 else 0) =
      ∑ a : Subtype q, K a.1 := by
  let e : (Subtype q) ≃ {a : UnionSubtype p q // q a.1} :=
    Equiv.mk (fun a => (⟨⟨a.1, Or.inr a.2⟩, a.2⟩ : {a : UnionSubtype p q // q a.1}))
      (fun a => (⟨a.1.1, a.2⟩ : Subtype q)) (fun _ => rfl) (fun _ => rfl)
  calc
    (∑ a : UnionSubtype p q, if q a.1 then K a.1 else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : UnionSubtype p q => q a.1), K a.1 := by
      rw [Finset.sum_filter]
    _ = ∑ a : {a : UnionSubtype p q // q a.1}, K a.1.1 := by
      apply Finset.sum_subtype
      simp
    _ = ∑ a : Subtype q, K a.1 := by
      symm
      exact Fintype.sum_equiv e (fun a => K a.1) (fun a => K a.1.1) (fun _ => rfl)

/-- Finite Holley comparison on two admissible supports of one possibly
infinite ambient lattice. -/
private theorem normalized_sum_le_of_cross_holley_aux
    {α : Type*} [DistribLattice α] (p q : α → Prop)
    [Fintype (Subtype p)] [Fintype (Subtype q)]
    (hp : ∀ {a b}, p a → p b → p (a ⊓ b) ∧ p (a ⊔ b))
    (hq : ∀ {a b}, q a → q b → q (a ⊓ b) ∧ q (a ⊔ b))
    (hpq : ∀ {a b}, p a → q b → p (a ⊓ b) ∧ q (a ⊔ b))
    (wL wR : α → ℝ) (hwL : 0 ≤ wL) (hwR : 0 ≤ wR)
    (hw : ∀ a b, wL a * wR b ≤ wL (a ⊓ b) * wR (a ⊔ b))
    (F : α → ℝ) (hF₀ : ∀ a, p a ∨ q a → 0 ≤ F a) (hF : Monotone F)
    (hZp : 0 < ∑ a : Subtype p, wL a.1)
    (hZq : 0 < ∑ a : Subtype q, wR a.1) :
    (∑ a : Subtype p, wL a.1 * F a.1) / (∑ a : Subtype p, wL a.1) ≤
      (∑ a : Subtype q, wR a.1 * F a.1) / (∑ a : Subtype q, wR a.1) := by
  letI : DistribLattice (UnionSubtype p q) := unionDistribLattice p q hp hq hpq
  letI : Finite (UnionSubtype p q) := unionFinite p q
  letI : Fintype (UnionSubtype p q) := Fintype.ofFinite _
  let Zp : ℝ := ∑ a : Subtype p, wL a.1
  let Zq : ℝ := ∑ a : Subtype q, wR a.1
  let f : UnionSubtype p q → ℝ := fun a => if p a.1 then wL a.1 / Zp else 0
  let g : UnionSubtype p q → ℝ := fun a => if q a.1 then wR a.1 / Zq else 0
  have hf : ∑ a, f a = 1 := by
    change (∑ a : UnionSubtype p q, if p a.1 then wL a.1 / Zp else 0) = 1
    rw [sum_left_on_union p q (fun a => wL a / Zp), ← Finset.sum_div]
    exact div_self (ne_of_gt hZp)
  have hg : ∑ a, g a = 1 := by
    change (∑ a : UnionSubtype p q, if q a.1 then wR a.1 / Zq else 0) = 1
    rw [sum_right_on_union p q (fun a => wR a / Zq), ← Finset.sum_div]
    exact div_self (ne_of_gt hZq)
  have hf0 : ∀ a, 0 ≤ f a := by
    intro a
    by_cases ha : p a.1 <;> simp [f, ha]
    exact div_nonneg (hwL a.1) hZp.le
  have hg0 : ∀ a, 0 ≤ g a := by
    intro a
    by_cases ha : q a.1 <;> simp [g, ha]
    exact div_nonneg (hwR a.1) hZq.le
  have hfg : ∀ a b, f a * g b ≤ f (a ⊓ b) * g (a ⊔ b) := by
    intro a b
    by_cases ha : p a.1
    · by_cases hb : q b.1
      · have hab := hpq ha hb
        have ha' : p (a ⊓ b).1 := hab.1
        have hb' : q (a ⊔ b).1 := hab.2
        have h := hw a.1 b.1
        have hZa : wL a.1 / Zp * (wR b.1 / Zq) =
            (wL a.1 * wR b.1) / (Zp * Zq) := by ring
        have hZab : wL (a ⊓ b).1 / Zp * (wR (a ⊔ b).1 / Zq) =
            (wL (a ⊓ b).1 * wR (a ⊔ b).1) / (Zp * Zq) := by ring
        simp only [f, g, ha, hb, ha', hb', if_true]
        rw [hZa, hZab]
        exact div_le_div_of_nonneg_right h (mul_nonneg hZp.le hZq.le)
      · simpa [f, g, hb] using mul_nonneg (hf0 (a ⊓ b)) (hg0 (a ⊔ b))
    · simpa [f, g, ha] using mul_nonneg (hf0 (a ⊓ b)) (hg0 (a ⊔ b))
  have h := holley f g (fun a : UnionSubtype p q => F a.1)
    (fun a => hF₀ a.1 a.2) hf0 hg0
    (fun _ _ hab => hF hab) (hf.trans hg.symm) hfg
  have hleft : (∑ a : UnionSubtype p q, F a.1 * f a) =
      (∑ a : Subtype p, wL a.1 * F a.1) / Zp := by
    calc
      _ = ∑ a : UnionSubtype p q,
          if p a.1 then wL a.1 * F a.1 / Zp else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : p a.1 <;> simp [f, ha] <;> ring
      _ = ∑ a : Subtype p, wL a.1 * F a.1 / Zp :=
        sum_left_on_union p q (fun a => wL a * F a / Zp)
      _ = _ := by rw [← Finset.sum_div]
  have hright : (∑ a : UnionSubtype p q, F a.1 * g a) =
      (∑ a : Subtype q, wR a.1 * F a.1) / Zq := by
    calc
      _ = ∑ a : UnionSubtype p q,
          if q a.1 then wR a.1 * F a.1 / Zq else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : q a.1 <;> simp [g, ha] <;> ring
      _ = ∑ a : Subtype q, wR a.1 * F a.1 / Zq :=
        sum_right_on_union p q (fun a => wR a * F a / Zq)
      _ = _ := by rw [← Finset.sum_div]
  change (∑ a : Subtype p, wL a.1 * F a.1) / Zp ≤
    (∑ a : Subtype q, wR a.1 * F a.1) / Zq
  rwa [← hleft, ← hright]

private lemma normalized_sum_add_const_left {α : Type*} (p : α → Prop)
    [Fintype (Subtype p)] (w : α → ℝ) (F : α → ℝ) (c : ℝ)
    (hZ : 0 < ∑ a : Subtype p, w a.1) :
    (∑ a : Subtype p, w a.1 * (F a.1 + c)) / (∑ a : Subtype p, w a.1) =
      (∑ a : Subtype p, w a.1 * F a.1) / (∑ a : Subtype p, w a.1) + c := by
  let Z : ℝ := ∑ a : Subtype p, w a.1
  let A : ℝ := ∑ a : Subtype p, w a.1 * F a.1
  have hsum : (∑ a : Subtype p, w a.1 * (F a.1 + c)) = A + c * Z := by
    calc
      _ = ∑ a : Subtype p, (w a.1 * F a.1 + c * w a.1) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = A + c * Z := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change (∑ a : Subtype p, w a.1 * (F a.1 + c)) / Z = A / Z + c
  rw [hsum]
  have hZn : Z ≠ 0 := ne_of_gt (by simpa [Z] using hZ)
  field_simp [hZn]

/-- Finite Holley comparison for real increasing observables on two
finite supports of a distributive lattice. -/
theorem normalized_sum_le_of_cross_holley
    {α : Type*} [DistribLattice α] (p q : α → Prop)
    [Fintype (Subtype p)] [Fintype (Subtype q)]
    (hp : ∀ {a b}, p a → p b → p (a ⊓ b) ∧ p (a ⊔ b))
    (hq : ∀ {a b}, q a → q b → q (a ⊓ b) ∧ q (a ⊔ b))
    (hpq : ∀ {a b}, p a → q b → p (a ⊓ b) ∧ q (a ⊔ b))
    (wL wR : α → ℝ) (hwL : 0 ≤ wL) (hwR : 0 ≤ wR)
    (hw : ∀ a b, wL a * wR b ≤ wL (a ⊓ b) * wR (a ⊔ b))
    (F : α → ℝ) (hF : Monotone F)
    (hZp : 0 < ∑ a : Subtype p, wL a.1)
    (hZq : 0 < ∑ a : Subtype q, wR a.1) :
    (∑ a : Subtype p, wL a.1 * F a.1) / (∑ a : Subtype p, wL a.1) ≤
      (∑ a : Subtype q, wR a.1 * F a.1) / (∑ a : Subtype q, wR a.1) := by
  let c : ℝ := (∑ a : Subtype p, |F a.1|) + ∑ a : Subtype q, |F a.1|
  have hc : ∀ a, p a ∨ q a → 0 ≤ F a + c := by
    intro a ha
    have hcp : 0 ≤ ∑ x : Subtype p, |F x.1| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hcq : 0 ≤ ∑ x : Subtype q, |F x.1| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hneg := neg_abs_le (F a)
    rcases ha with ha | ha
    · have hb : |F a| ≤ ∑ x : Subtype p, |F x.1| := by
        exact Finset.single_le_sum (fun j _ => abs_nonneg (F j.1))
          (Finset.mem_univ (⟨a, ha⟩ : Subtype p))
      dsimp [c]
      linarith
    · have hb : |F a| ≤ ∑ x : Subtype q, |F x.1| := by
        exact Finset.single_le_sum (fun j _ => abs_nonneg (F j.1))
          (Finset.mem_univ (⟨a, ha⟩ : Subtype q))
      dsimp [c]
      linarith
  have h := normalized_sum_le_of_cross_holley_aux p q hp hq hpq wL wR hwL hwR hw
    (fun a => F a + c) hc (fun _ _ hab => add_le_add (hF hab) (le_refl c)) hZp hZq
  rw [normalized_sum_add_const_left p wL F c hZp,
    normalized_sum_add_const_left q wR F c hZq] at h
  linarith

/-- Reflexivity of both exact source boundary orders. -/
theorem SignedBoundaryOrder.refl {D : Set Lattice} (C : PlanarBoundaryData D) :
    SignedBoundaryOrder C C := ⟨rfl, fun _ => le_rfl, fun _ => le_rfl⟩

theorem BoundaryOrder.refl {D : Set Lattice} (C : PlanarBoundaryData D) :
    BoundaryOrder C C := ⟨rfl, subset_rfl, fun _ => le_rfl, fun _ => le_rfl⟩

/-- The actual compatible signed heights form a distributive lattice. -/
def signedHomSublattice {D : Set Lattice} (C : PlanarBoundaryData D) :
    Sublattice (PlanarHeight D) where
  carrier := {h | SignedCondition C h}
  infClosed' := by
    intro h hh k hk
    exact (signed_condition_inf_sup (SignedBoundaryOrder.refl C) hh hk).1
  supClosed' := by
    intro h hh k hk
    exact (signed_condition_inf_sup (SignedBoundaryOrder.refl C) hh hk).2

noncomputable instance signedHomDistribLattice {D : Set Lattice}
    (C : PlanarBoundaryData D) : DistribLattice (SignedHom C) :=
  inferInstanceAs (DistribLattice ↥(signedHomSublattice C))

noncomputable instance signedHomFintype {D : Set Lattice} (C : PlanarBoundaryData D)
    [Finite (SignedHom C)] : Fintype (SignedHom C) := Fintype.ofFinite _

/-- The actual compatible absolute profiles form a distributive lattice. -/
def absoluteHomSublattice {D : Set Lattice} (C : PlanarBoundaryData D) :
    Sublattice (PlanarProfile D) where
  carrier := {x | AbsoluteCondition C x}
  infClosed' := by
    intro x hx y hy
    exact (absolute_condition_inf_sup (BoundaryOrder.refl C) hx hy).1
  supClosed' := by
    intro x hx y hy
    exact (absolute_condition_inf_sup (BoundaryOrder.refl C) hx hy).2

noncomputable instance absoluteHomDistribLattice {D : Set Lattice}
    (C : PlanarBoundaryData D) : DistribLattice (AbsoluteHom C) :=
  inferInstanceAs (DistribLattice ↥(absoluteHomSublattice C))

noncomputable instance absoluteHomFintype {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Finite (AbsoluteHom C)] :
    Fintype (AbsoluteHom C) := Fintype.ofFinite _

/-- Literal `2^k` weight on an actually compatible profile. -/
noncomputable def profileWeight {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (x : AbsoluteHom C) : ℝ :=
  2 ^ Fintype.card (FreeComponent x.1 C.Bpos)

lemma profileWeight_pos {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (x : AbsoluteHom C) : 0 < profileWeight C x := by
  exact pow_pos (by norm_num) _

lemma absoluteRawWeight_eq_profileWeight {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (x : AbsoluteHom C) :
    absoluteRawWeight C x.1 = profileWeight C x := by
  simp [absoluteRawWeight, profileWeight, x.2]

/-- Signed condition in terms of the absolute profile and positive wiring. -/
theorem signedCondition_iff_absoluteCondition {D : Set Lattice}
    (C : PlanarBoundaryData D) (h : PlanarHeight D) :
    SignedCondition C h ↔ AbsoluteCondition C (planarProfileOfHeight h) ∧
      ∀ v ∈ C.Bpos, 0 < h.1 v := by
  constructor
  · intro hh
    have hp : ∀ v ∈ C.Bpos, 0 < h.1 v := fun v hv => C.value_pos hv (hh v (Or.inl hv))
    refine ⟨?_, hp⟩
    intro v hv
    rcases hv with hvpos | hvsym
    · change |h.1 v| ∈ C.κ v
      rw [abs_of_pos (hp v hvpos)]
      exact hh v (Or.inl hvpos)
    · change |h.1 v| ∈ C.κ v
      exact (C.abs_mem_κ_iff hvsym _).mpr (hh v (Or.inr hvsym))
  · rintro ⟨ha, hp⟩ v hv
    rcases hv with hvpos | hvsym
    · have ha' := ha v (Or.inl hvpos)
      change |h.1 v| ∈ C.κ v at ha'
      rwa [abs_of_pos (hp v hvpos)] at ha'
    · have ha' := ha v (Or.inr hvsym)
      change |h.1 v| ∈ C.κ v at ha'
      exact (C.abs_mem_κ_iff hvsym _).mp ha'

/-- Exterior profile of a genuinely admissible signed height. -/
def absoluteOfSignedHom {D : Set Lattice} (C : PlanarBoundaryData D)
    (h : SignedHom C) : AbsoluteHom C :=
  ⟨planarProfileOfHeight h.1, ((signedCondition_iff_absoluteCondition C h.1).mp h.2).1⟩

/-- Every compatible absolute profile has its literal positive signed lift. -/
theorem absoluteOfSignedHom_surjective {D : Set Lattice} (C : PlanarBoundaryData D) :
    Function.Surjective (absoluteOfSignedHom C) := by
  intro x
  let h : PlanarHeight D := ⟨x.1.1, x.1.2.1⟩
  have hp : ∀ v ∈ C.Bpos, 0 < h.1 v := by
    intro v hv
    exact absoluteCondition_Bpos_pos x.2 hv
  have habs : planarProfileOfHeight h = x.1 := by
    apply Subtype.ext
    funext v
    change |h.1 v| = x.1.1 v
    exact abs_of_nonneg (x.1.2.2 v)
  have hs : SignedCondition C h := by
    apply (signedCondition_iff_absoluteCondition C h).mpr
    exact ⟨habs ▸ x.2, hp⟩
  refine ⟨⟨h, hs⟩, ?_⟩
  apply Subtype.ext
  exact habs

noncomputable instance absoluteFiniteOfAdmissible {D : Set Lattice}
    (C : PlanarBoundaryData D) [Admissible C] : Finite (AbsoluteHom C) := by
  letI : Finite (SignedHom C) := Admissible.finite
  exact Finite.of_surjective (absoluteOfSignedHom C) (absoluteOfSignedHom_surjective C)

noncomputable instance absoluteNonemptyOfAdmissible {D : Set Lattice}
    (C : PlanarBoundaryData D) [Admissible C] : Nonempty (AbsoluteHom C) := by
  letI : Nonempty (SignedHom C) := Admissible.nonempty
  exact Nonempty.map (absoluteOfSignedHom C) inferInstance

/-- Positive normalization of the actual profile weight. -/
theorem profileWeight_sum_pos {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Finite (AbsoluteHom C)] [Nonempty (AbsoluteHom C)] :
    0 < ∑ x : AbsoluteHom C, profileWeight C x := by
  letI : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  exact Finset.sum_pos (fun x _ => profileWeight_pos C x) Finset.univ_nonempty

noncomputable instance signedFiniteOfAdmissible {D : Set Lattice}
    (C : PlanarBoundaryData D) [Admissible C] : Finite (SignedHom C) :=
  Admissible.finite

noncomputable instance signedNonemptyOfAdmissible {D : Set Lattice}
    (C : PlanarBoundaryData D) [Admissible C] : Nonempty (SignedHom C) :=
  Admissible.nonempty

lemma absoluteRawWeight_nonneg {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (x : PlanarProfile D) :
    0 ≤ absoluteRawWeight C x := by
  unfold absoluteRawWeight
  split
  · exact (pow_pos (by norm_num) _).le
  · exact le_rfl

private theorem normalized_fkg_of_weighted_aux {ι : Type*} [Fintype ι]
    (w F G : ι → ℝ)
    (h : (∑ i, w i * F i) * (∑ i, w i * G i) ≤
      (∑ i, w i) * ∑ i, w i * (F i * G i))
    (hZ : 0 < ∑ i, w i) :
    ((∑ i, w i * F i) / (∑ i, w i)) *
        ((∑ i, w i * G i) / (∑ i, w i)) ≤
      (∑ i, w i * (F i * G i)) / (∑ i, w i) := by
  let Z : ℝ := ∑ i, w i
  let A : ℝ := ∑ i, w i * F i
  let C : ℝ := ∑ i, w i * G i
  let E : ℝ := ∑ i, w i * (F i * G i)
  change (A / Z) * (C / Z) ≤ E / Z
  rw [div_mul_div_comm]
  refine (div_le_div_iff₀ (mul_pos hZ hZ) hZ).2 ?_
  calc
    (A * C) * Z ≤ (Z * E) * Z := mul_le_mul_of_nonneg_right h hZ.le
    _ = E * (Z * Z) := by ring

/-- Positive normalization of the uniform signed law. -/
theorem signedUniform_sum_pos {D : Set Lattice}
    (C : PlanarBoundaryData D) [Admissible C] :
    0 < ∑ _h : SignedHom C, (1 : ℝ) := by
  simp
  exact Fintype.card_pos

/-- **Ray--Spinka Proposition 3.3, CBC.** Ordered interval boundary data on
any finite planar `D` increase every real increasing signed-height
observable under the actual normalized uniform `Hom` laws. -/
theorem signedHom_cbc {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : SignedBoundaryOrder C C') (F : PlanarHeight D → ℝ)
    (hF : Monotone F) :
    (∑ h : SignedHom C, F h.1) / (Fintype.card (SignedHom C) : ℝ) ≤
      (∑ h : SignedHom C', F h.1) / (Fintype.card (SignedHom C') : ℝ) := by
  letI : Fintype (SignedHom C) := Fintype.ofFinite _
  letI : Fintype (SignedHom C') := Fintype.ofFinite _
  have hp : ∀ {a b : PlanarHeight D}, SignedCondition C a → SignedCondition C b →
      SignedCondition C (a ⊓ b) ∧ SignedCondition C (a ⊔ b) :=
    fun ha hb => signed_condition_inf_sup (SignedBoundaryOrder.refl C) ha hb
  have hp' : ∀ {a b : PlanarHeight D}, SignedCondition C' a → SignedCondition C' b →
      SignedCondition C' (a ⊓ b) ∧ SignedCondition C' (a ⊔ b) :=
    fun ha hb => signed_condition_inf_sup (SignedBoundaryOrder.refl C') ha hb
  have hpp' : ∀ {a b : PlanarHeight D}, SignedCondition C a → SignedCondition C' b →
      SignedCondition C (a ⊓ b) ∧ SignedCondition C' (a ⊔ b) :=
    fun ha hb => signed_condition_inf_sup hCC' ha hb
  have h := normalized_sum_le_of_cross_holley
    (SignedCondition C) (SignedCondition C') hp hp' hpp'
    (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => zero_le_one)
    (fun _ _ => le_rfl) F hF (signedUniform_sum_pos C) (signedUniform_sum_pos C')
  simpa using h

/-- **Ray--Spinka Proposition 3.4, CBC.** The actual multicluster-weighted
absolute-height laws have the same comparison under nested `Bpos` and ordered
nonnegative interval endpoints. -/
theorem absoluteHom_cbc {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') (F : PlanarProfile D → ℝ)
    (hF : Monotone F) :
    (∑ x : AbsoluteHom C, profileWeight C x * F x.1) /
        (∑ x : AbsoluteHom C, profileWeight C x) ≤
      (∑ x : AbsoluteHom C', profileWeight C' x * F x.1) /
        (∑ x : AbsoluteHom C', profileWeight C' x) := by
  letI : Finite (AbsoluteHom C) := absoluteFiniteOfAdmissible C
  letI : Finite (AbsoluteHom C') := absoluteFiniteOfAdmissible C'
  letI : Nonempty (AbsoluteHom C) := absoluteNonemptyOfAdmissible C
  letI : Nonempty (AbsoluteHom C') := absoluteNonemptyOfAdmissible C'
  letI : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  letI : Fintype (AbsoluteHom C') := Fintype.ofFinite _
  have hp : ∀ {a b : PlanarProfile D}, AbsoluteCondition C a → AbsoluteCondition C b →
      AbsoluteCondition C (a ⊓ b) ∧ AbsoluteCondition C (a ⊔ b) :=
    fun ha hb => absolute_condition_inf_sup (BoundaryOrder.refl C) ha hb
  have hp' : ∀ {a b : PlanarProfile D}, AbsoluteCondition C' a → AbsoluteCondition C' b →
      AbsoluteCondition C' (a ⊓ b) ∧ AbsoluteCondition C' (a ⊔ b) :=
    fun ha hb => absolute_condition_inf_sup (BoundaryOrder.refl C') ha hb
  have hpp' : ∀ {a b : PlanarProfile D}, AbsoluteCondition C a → AbsoluteCondition C' b →
      AbsoluteCondition C (a ⊓ b) ∧ AbsoluteCondition C' (a ⊔ b) :=
    fun ha hb => absolute_condition_inf_sup hCC' ha hb
  have hZp : 0 < ∑ x : AbsoluteHom C, absoluteRawWeight C x.1 := by
    simpa only [absoluteRawWeight_eq_profileWeight] using profileWeight_sum_pos C
  have hZq : 0 < ∑ x : AbsoluteHom C', absoluteRawWeight C' x.1 := by
    simpa only [absoluteRawWeight_eq_profileWeight] using profileWeight_sum_pos C'
  have h := normalized_sum_le_of_cross_holley
    (AbsoluteCondition C) (AbsoluteCondition C') hp hp' hpp'
    (absoluteRawWeight C) (absoluteRawWeight C')
    (absoluteRawWeight_nonneg C) (absoluteRawWeight_nonneg C')
    (absoluteRawWeight_cross_holley hCC') F hF hZp hZq
  simpa only [absoluteRawWeight_eq_profileWeight] using h

/-- Unnormalized signed FKG with the exactly uniform weight. -/
theorem signedHom_weighted_fkg {D : Set Lattice}
    (C : PlanarBoundaryData D) [Admissible C]
    (F G : SignedHom C → ℝ) (hF : Monotone F) (hG : Monotone G) :
    (∑ h : SignedHom C, F h) * (∑ h : SignedHom C, G h) ≤
      (Fintype.card (SignedHom C) : ℝ) * ∑ h : SignedHom C, F h * G h := by
  letI : Fintype (SignedHom C) := Fintype.ofFinite _
  have base : ∀ K L : SignedHom C → ℝ, 0 ≤ K → 0 ≤ L → Monotone K → Monotone L →
      (∑ h : SignedHom C, (1 : ℝ) * K h) * (∑ h : SignedHom C, (1 : ℝ) * L h) ≤
        (∑ _h : SignedHom C, (1 : ℝ)) * ∑ h : SignedHom C,
          (1 : ℝ) * (K h * L h) := by
    intro K L hK hL hmK hmL
    apply fkg K L (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hK hL hmK hmL
    intro a b
    norm_num
  have h := TorusLimit.weighted_fkg_of_monotone_of_nonneg_version
    (fun _ : SignedHom C => (1 : ℝ)) base F G hF hG
  simpa using h

/-- **Ray--Spinka Proposition 3.3, FKG.** Positive association for arbitrary
real increasing signed-height observables. -/
theorem signedHom_fkg {D : Set Lattice}
    (C : PlanarBoundaryData D) [Admissible C]
    (F G : SignedHom C → ℝ) (hF : Monotone F) (hG : Monotone G) :
    ((∑ h : SignedHom C, F h) / (Fintype.card (SignedHom C) : ℝ)) *
        ((∑ h : SignedHom C, G h) / (Fintype.card (SignedHom C) : ℝ)) ≤
      (∑ h : SignedHom C, F h * G h) / (Fintype.card (SignedHom C) : ℝ) := by
  letI : Fintype (SignedHom C) := Fintype.ofFinite _
  have h := normalized_fkg_of_weighted_aux (fun _ : SignedHom C => (1 : ℝ)) F G
    (by simpa using signedHom_weighted_fkg C F G hF hG) (signedUniform_sum_pos C)
  simpa using h

/-- Unnormalized FKG for the literal adapted absolute profile weight. -/
theorem absoluteHom_weighted_fkg {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C]
    (F G : AbsoluteHom C → ℝ) (hF : Monotone F) (hG : Monotone G) :
    (∑ x : AbsoluteHom C, profileWeight C x * F x) *
        (∑ x : AbsoluteHom C, profileWeight C x * G x) ≤
      (∑ x : AbsoluteHom C, profileWeight C x) *
        ∑ x : AbsoluteHom C, profileWeight C x * (F x * G x) := by
  letI : Finite (AbsoluteHom C) := absoluteFiniteOfAdmissible C
  letI : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  have base : ∀ K L : AbsoluteHom C → ℝ, 0 ≤ K → 0 ≤ L → Monotone K → Monotone L →
      (∑ x : AbsoluteHom C, profileWeight C x * K x) *
          (∑ x : AbsoluteHom C, profileWeight C x * L x) ≤
        (∑ x : AbsoluteHom C, profileWeight C x) *
          ∑ x : AbsoluteHom C, profileWeight C x * (K x * L x) := by
    intro K L hK hL hmK hmL
    apply fkg K L (profileWeight C) (fun x => (profileWeight_pos C x).le) hK hL hmK hmL
    intro x y
    have hw := absoluteRawWeight_cross_holley (BoundaryOrder.refl C) x.1 y.1
    rw [absoluteRawWeight_eq_profileWeight C x, absoluteRawWeight_eq_profileWeight C y] at hw
    have hmi : (x ⊓ y).1 = x.1 ⊓ y.1 := rfl
    have hma : (x ⊔ y).1 = x.1 ⊔ y.1 := rfl
    rw [← hmi, ← hma] at hw
    simpa only [absoluteRawWeight_eq_profileWeight] using hw
  exact TorusLimit.weighted_fkg_of_monotone_of_nonneg_version
    (profileWeight C) base F G hF hG

/-- **Ray--Spinka Proposition 3.4, FKG.** Positive association for arbitrary
real increasing observables of the actual absolute height `|h|`. -/
theorem absoluteHom_fkg {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C]
    (F G : AbsoluteHom C → ℝ) (hF : Monotone F) (hG : Monotone G) :
    ((∑ x : AbsoluteHom C, profileWeight C x * F x) /
        (∑ x : AbsoluteHom C, profileWeight C x)) *
      ((∑ x : AbsoluteHom C, profileWeight C x * G x) /
        (∑ x : AbsoluteHom C, profileWeight C x)) ≤
    (∑ x : AbsoluteHom C, profileWeight C x * (F x * G x)) /
      (∑ x : AbsoluteHom C, profileWeight C x) := by
  letI : Finite (AbsoluteHom C) := absoluteFiniteOfAdmissible C
  letI : Nonempty (AbsoluteHom C) := absoluteNonemptyOfAdmissible C
  letI : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  exact normalized_fkg_of_weighted_aux (profileWeight C) F G
    (absoluteHom_weighted_fkg C F G hF hG) (profileWeight_sum_pos C)

/-- Multiplicative sign attached to a Boolean component colour. -/
def componentSign {D : Set Lattice} {x : PlanarProfile D}
    (σ : PositiveComponent x → Bool) (c : PositiveComponent x) : ℤ :=
  if σ c then 1 else -1

@[simp] lemma abs_componentSign {D : Set Lattice} {x : PlanarProfile D}
    (σ : PositiveComponent x → Bool) (c : PositiveComponent x) :
    |componentSign σ c| = 1 := by
  simp [componentSign]
  split <;> norm_num

/-- Arithmetic behind reconstruction of unit jumps from positive components. -/
lemma abs_signed_sub_of_abs_sub_eq_one {a b sa sb : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsa : |sa| = 1) (hsb : |sb| = 1)
    (hs : 0 < a → 0 < b → sa = sb) (hab : |a - b| = 1) :
    |(if 0 < a then sa * a else 0) - (if 0 < b then sb * b else 0)| = 1 := by
  by_cases ha0 : 0 < a
  · by_cases hb0 : 0 < b
    · rw [if_pos ha0, if_pos hb0, hs ha0 hb0, ← mul_sub, abs_mul, hsb, one_mul]
      exact hab
    · have hbz : b = 0 := le_antisymm (le_of_not_gt hb0) hb
      subst b
      simp only [if_pos ha0, if_neg (by omega : ¬ 0 < (0 : ℤ)), sub_zero,
        abs_mul, hsa, one_mul]
      simpa using hab
  · have haz : a = 0 := le_antisymm (le_of_not_gt ha0) ha
    subst a
    by_cases hb0 : 0 < b
    · simp only [if_neg (by omega : ¬ 0 < (0 : ℤ)), if_pos hb0, zero_sub,
        abs_neg, abs_mul, hsb, one_mul]
      simpa using hab
    · have hbz : b = 0 := le_antisymm (le_of_not_gt hb0) hb
      subst b
      simp at hab

/-- Reconstruct a source signed height by independently signing every ordinary
connected component of the positive support. -/
noncomputable def signedPlanarHeight {D : Set Lattice}
    (x : PlanarProfile D) (σ : PositiveComponent x → Bool) : PlanarHeight D where
  val := fun v => if hv : 0 < x.1 v then
    componentSign σ ((positiveSupportGraph x).connectedComponentMk ⟨v, hv⟩) * x.1 v else 0
  property := by
    constructor
    · intro u v huv
      change |(if hu : 0 < x.1 u then
          componentSign σ ((positiveSupportGraph x).connectedComponentMk ⟨u, hu⟩) * x.1 u
        else 0) - (if hv : 0 < x.1 v then
          componentSign σ ((positiveSupportGraph x).connectedComponentMk ⟨v, hv⟩) * x.1 v
        else 0)| = 1
      by_cases hu : 0 < x.1 u
      · by_cases hv : 0 < x.1 v
        · rw [dif_pos hu, dif_pos hv]
          have hc := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            (show (positiveSupportGraph x).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
          rw [hc, ← mul_sub, abs_mul, abs_componentSign, one_mul]
          exact x.2.1.1 huv
        · have hz : x.1 v = 0 := le_antisymm (le_of_not_gt hv) (x.2.2 v)
          rw [dif_pos hu, dif_neg hv]
          simp only [sub_zero, abs_mul, abs_componentSign, one_mul]
          have hh := x.2.1.1 huv
          rw [hz, sub_zero] at hh
          exact hh
      · have hz : x.1 u = 0 := le_antisymm (le_of_not_gt hu) (x.2.2 u)
        by_cases hv : 0 < x.1 v
        · rw [dif_neg hu, dif_pos hv]
          simp only [zero_sub, abs_neg, abs_mul, abs_componentSign, one_mul]
          have hh := x.2.1.1 huv
          rw [hz, zero_sub, abs_neg] at hh
          exact hh
        · have hz' : x.1 v = 0 := le_antisymm (le_of_not_gt hv) (x.2.2 v)
          have hh := x.2.1.1 huv
          simp [hz, hz'] at hh
    · intro v hv
      by_cases hx : 0 < x.1 v
      · simp only [hx, dif_pos]
        rcases x.2.1.2 v hv with ⟨a, ha⟩
        refine ⟨componentSign σ ((positiveSupportGraph x).connectedComponentMk ⟨v, hx⟩) * a, ?_⟩
        calc
          _ = componentSign σ ((positiveSupportGraph x).connectedComponentMk ⟨v, hx⟩) *
              (a + a) := congrArg (fun z => componentSign σ
                ((positiveSupportGraph x).connectedComponentMk ⟨v, hx⟩) * z) ha
          _ = _ := by ring
      · simp [hx]

lemma planarProfileOfHeight_signedPlanarHeight {D : Set Lattice}
    (x : PlanarProfile D) (σ : PositiveComponent x → Bool) :
    planarProfileOfHeight (signedPlanarHeight x σ) = x := by
  apply Subtype.ext
  funext v
  change |(if hv : 0 < x.1 v then
    componentSign σ ((positiveSupportGraph x).connectedComponentMk ⟨v, hv⟩) * x.1 v else 0)| = x.1 v
  by_cases hv : 0 < x.1 v
  · rw [dif_pos hv, abs_mul, abs_componentSign, one_mul, abs_of_pos hv]
  · have hz : x.1 v = 0 := le_antisymm (le_of_not_gt hv) (x.2.2 v)
    simp [hv, hz]

/-- The exact signed fibre over one compatible absolute profile. -/
abbrev AbsoluteHeightFiber {D : Set Lattice} (x : PlanarProfile D) :=
  {h : PlanarHeight D // planarProfileOfHeight h = x}

/-- Reconstruction with a prescribed component-sign vector lies in the fibre. -/
noncomputable abbrev fiberOfSign {D : Set Lattice}
    (x : PlanarProfile D) (σ : PositiveComponent x → Bool) : AbsoluteHeightFiber x :=
  ⟨signedPlanarHeight x σ, planarProfileOfHeight_signedPlanarHeight x σ⟩

lemma fiber_abs_at {D : Set Lattice} {x : PlanarProfile D}
    (h : AbsoluteHeightFiber x) (v : D) : |h.1.1 v| = x.1 v := by
  exact congrArg (fun z : PlanarProfile D => z.1 v) h.2

/-- A signed representative has one strict sign across every positive edge. -/
lemma fiber_positive_iff_of_adj {D : Set Lattice} {x : PlanarProfile D}
    (h : AbsoluteHeightFiber x) {u v : positiveSupport x}
    (huv : (positiveSupportGraph x).Adj u v) :
    (0 < h.1.1 u.1) ↔ (0 < h.1.1 v.1) := by
  have hax := fiber_abs_at h u.1
  have hby := fiber_abs_at h v.1
  have hstep := h.1.2.1 huv
  change |h.1.1 u.1 - h.1.1 v.1| = 1 at hstep
  have hu : 0 < x.1 u.1 := u.2
  have hv : 0 < x.1 v.1 := v.2
  constructor
  · intro hpos
    by_contra hneg
    have hy0 : h.1.1 v.1 ≤ 0 := le_of_not_gt hneg
    rw [abs_of_pos hpos] at hax
    rw [abs_of_nonpos hy0] at hby
    have hyv : h.1.1 v.1 = -x.1 v.1 := by omega
    rw [hax, hyv] at hstep
    rw [abs_of_pos (by omega : 0 < x.1 u.1 - -x.1 v.1)] at hstep
    omega
  · intro hpos
    by_contra hneg
    have hx0 : h.1.1 u.1 ≤ 0 := le_of_not_gt hneg
    rw [abs_of_pos hpos] at hby
    rw [abs_of_nonpos hx0] at hax
    have hxu : h.1.1 u.1 = -x.1 u.1 := by omega
    rw [hxu, hby] at hstep
    rw [abs_of_neg (by omega : -x.1 u.1 - x.1 v.1 < 0), neg_sub] at hstep
    omega

lemma fiber_positive_iff_of_reachable {D : Set Lattice} {x : PlanarProfile D}
    (h : AbsoluteHeightFiber x) {u v : positiveSupport x}
    (huv : (positiveSupportGraph x).Reachable u v) :
    (0 < h.1.1 u.1) ↔ (0 < h.1.1 v.1) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at huv
  induction huv with
  | refl => rfl
  | tail huv hstep ih => exact ih.trans (fiber_positive_iff_of_adj h hstep)

/-- Componentwise signs of an arbitrary representative. -/
noncomputable def fiberSign {D : Set Lattice} {x : PlanarProfile D}
    (h : AbsoluteHeightFiber x) : PositiveComponent x → Bool :=
  Quot.lift (fun u : positiveSupport x => decide (0 < h.1.1 u.1)) (by
    intro u v huv
    rw [decide_eq_decide]
    exact fiber_positive_iff_of_reachable h huv)

@[simp] lemma fiberSign_mk {D : Set Lattice} {x : PlanarProfile D}
    (h : AbsoluteHeightFiber x) (u : positiveSupport x) :
    fiberSign h ((positiveSupportGraph x).connectedComponentMk u) =
      decide (0 < h.1.1 u.1) := rfl

lemma signedPlanarHeight_at_positive {D : Set Lattice}
    (x : PlanarProfile D) (σ : PositiveComponent x → Bool) (u : positiveSupport x) :
    (signedPlanarHeight x σ).1 u.1 =
      componentSign σ ((positiveSupportGraph x).connectedComponentMk u) * x.1 u.1 := by
  change (if hu : 0 < x.1 u.1 then
    componentSign σ ((positiveSupportGraph x).connectedComponentMk ⟨u.1, hu⟩) * x.1 u.1
    else 0) = _
  rw [dif_pos (show 0 < x.1 u.1 from u.2)]

/-- Reconstruction is inverse to component-sign extraction. -/
lemma fiberSign_fiberOfSign {D : Set Lattice}
    (x : PlanarProfile D) (σ : PositiveComponent x → Bool) :
    fiberSign (fiberOfSign x σ) = σ := by
  funext c
  refine SimpleGraph.ConnectedComponent.ind (fun u => ?_) c
  rw [fiberSign_mk]
  change decide (0 < (signedPlanarHeight x σ).1 u.1) =
    σ ((positiveSupportGraph x).connectedComponentMk u)
  rw [signedPlanarHeight_at_positive]
  cases hs : σ ((positiveSupportGraph x).connectedComponentMk u)
  · have hu : 0 < x.1 u.1 := u.2
    have hn : ¬ 0 < (-1 : ℤ) * x.1 u.1 := by nlinarith
    have hsign : componentSign σ ((positiveSupportGraph x).connectedComponentMk u) = -1 := by
      rw [componentSign, hs]
      rfl
    rw [hsign, decide_eq_false hn]
  · have hu : 0 < x.1 u.1 := u.2
    have hp : 0 < (1 : ℤ) * x.1 u.1 := by simpa using hu
    have hsign : componentSign σ ((positiveSupportGraph x).connectedComponentMk u) = 1 := by
      rw [componentSign, hs]
      rfl
    rw [hsign, decide_eq_true hp]

lemma signedPlanarHeight_fiberSign {D : Set Lattice} {x : PlanarProfile D}
    (h : AbsoluteHeightFiber x) : signedPlanarHeight x (fiberSign h) = h.1 := by
  apply Subtype.ext
  funext v
  change (if hv : 0 < x.1 v then
    componentSign (fiberSign h) ((positiveSupportGraph x).connectedComponentMk ⟨v, hv⟩) * x.1 v
    else 0) = h.1.1 v
  by_cases hv : 0 < x.1 v
  · rw [dif_pos hv]
    let u : positiveSupport x := ⟨v, hv⟩
    have hc : componentSign (fiberSign h) ((positiveSupportGraph x).connectedComponentMk u) =
        (if decide (0 < h.1.1 u.1) then (1 : ℤ) else -1) :=
      congrArg (fun b : Bool => if b then (1 : ℤ) else -1) (fiberSign_mk h u)
    rw [hc]
    have habs := fiber_abs_at h u.1
    by_cases hp : 0 < h.1.1 u.1
    · have heq : x.1 u.1 = h.1.1 u.1 := by rw [← habs, abs_of_pos hp]
      have hpu : decide (0 < h.1.1 u.1) = true := decide_eq_true hp
      simp only [hpu, if_true, one_mul]
      exact heq
    · have heq : -x.1 u.1 = h.1.1 u.1 := by
        rw [← habs, abs_of_nonpos (le_of_not_gt hp)]
        simp
      have hpu : decide (0 < h.1.1 u.1) = false := decide_eq_false hp
      simp only [hpu, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
      exact heq
  · rw [dif_neg hv]
    have hz : x.1 v = 0 := le_antisymm (le_of_not_gt hv) (x.2.2 v)
    have habs := fiber_abs_at h v
    have hzero : h.1.1 v = 0 := by
      apply abs_eq_zero.mp
      exact habs.trans hz
    exact hzero.symm

/-- The exact equivalence between signed representatives and independent
component signs. -/
noncomputable def absoluteHeightFiberEquiv {D : Set Lattice}
    (x : PlanarProfile D) : AbsoluteHeightFiber x ≃ (PositiveComponent x → Bool) where
  toFun := fiberSign
  invFun := fiberOfSign x
  left_inv h := Subtype.ext (signedPlanarHeight_fiberSign h)
  right_inv σ := fiberSign_fiberOfSign x σ

noncomputable instance positiveComponentFinite {D : Set Lattice} [Fintype D]
    (x : PlanarProfile D) : Finite (PositiveComponent x) :=
  TorusLimit.finite_connectedComponent _

noncomputable instance absoluteHeightFiberFintype {D : Set Lattice} [Fintype D]
    (x : PlanarProfile D) : Fintype (AbsoluteHeightFiber x) :=
  Fintype.ofEquiv _ (absoluteHeightFiberEquiv x).symm

/-- Every absolute profile has exactly `2^k` signed lifts, before positive
boundary wiring is imposed. -/
theorem card_absoluteHeightFiber {D : Set Lattice} [Fintype D]
    (x : PlanarProfile D) :
    Fintype.card (AbsoluteHeightFiber x) = 2 ^ Fintype.card (PositiveComponent x) := by
  rw [Fintype.card_congr (absoluteHeightFiberEquiv x), Fintype.card_fun,
    Fintype.card_bool]

/-- Sum form of the exact `2^k` signed-fibre equivalence. -/
theorem sum_absoluteHeightFiber {D : Set Lattice} [Fintype D]
    (x : PlanarProfile D) (F : PlanarHeight D → ℝ) :
    (∑ h : AbsoluteHeightFiber x, F h.1) =
      ∑ σ : PositiveComponent x → Bool, F (signedPlanarHeight x σ) := by
  apply Fintype.sum_equiv (absoluteHeightFiberEquiv x)
  intro h
  change F h.1 = F (signedPlanarHeight x (fiberSign h))
  exact congrArg F (signedPlanarHeight_fiberSign h).symm

/-- Sign choices on exactly the components avoiding positive wiring. -/
noncomputable def extendBoundarySign {D : Set Lattice} {x : PlanarProfile D}
    {B : Set D} (τ : FreeComponent x B → Bool) : PositiveComponent x → Bool :=
  fun c => if hc : ComponentTouches x B c then true else τ ⟨c, hc⟩

@[simp] lemma extendBoundarySign_of_touches {D : Set Lattice}
    {x : PlanarProfile D} {B : Set D} (τ : FreeComponent x B → Bool)
    {c : PositiveComponent x} (hc : ComponentTouches x B c) :
    extendBoundarySign τ c = true := by simp [extendBoundarySign, hc]

@[simp] lemma extendBoundarySign_of_free {D : Set Lattice}
    {x : PlanarProfile D} {B : Set D} (τ : FreeComponent x B → Bool)
    (c : FreeComponent x B) : extendBoundarySign τ c.1 = τ c := by
  simp [extendBoundarySign, c.2]

/-- Signed lifts that are strictly positive on the prescribed wired set. -/
abbrev BoundaryHeightFiber {D : Set Lattice}
    (x : PlanarProfile D) (B : Set D) :=
  {h : AbsoluteHeightFiber x // ∀ v ∈ B, 0 < h.1.1 v}

noncomputable abbrev boundarySign {D : Set Lattice}
    {x : PlanarProfile D} {B : Set D} (h : BoundaryHeightFiber x B) :
    FreeComponent x B → Bool := fun c => fiberSign h.1 c.1

lemma fiberSign_eq_true_of_touches {D : Set Lattice}
    {x : PlanarProfile D} {B : Set D} (h : BoundaryHeightFiber x B)
    {c : PositiveComponent x} (hc : ComponentTouches x B c) :
    fiberSign h.1 c = true := by
  obtain ⟨u, hu, rfl⟩ := hc
  rw [fiberSign_mk]
  exact decide_eq_true (h.2 u.1 hu)

/-- Reconstruction with wired components forced positive. -/
noncomputable abbrev boundaryFiberOfSign {D : Set Lattice}
    (x : PlanarProfile D) (B : Set D) (hB : ∀ v ∈ B, 0 < x.1 v)
    (τ : FreeComponent x B → Bool) : BoundaryHeightFiber x B := by
  let σ : PositiveComponent x → Bool := extendBoundarySign τ
  refine ⟨fiberOfSign x σ, ?_⟩
  intro b hb
  have hx : 0 < x.1 b := hB b hb
  let u : positiveSupport x := ⟨b, hx⟩
  change 0 < (signedPlanarHeight x σ).1 u.1
  rw [signedPlanarHeight_at_positive]
  have ht : ComponentTouches x B ((positiveSupportGraph x).connectedComponentMk u) :=
    ⟨u, hb, rfl⟩
  have hs : σ ((positiveSupportGraph x).connectedComponentMk u) = true :=
    extendBoundarySign_of_touches τ ht
  have hone : componentSign σ ((positiveSupportGraph x).connectedComponentMk u) = 1 := by
    rw [componentSign, hs]
    rfl
  rw [hone, one_mul]
  exact hx

/-- Exact independent-sign parametrization after positive wiring. -/
noncomputable def boundaryHeightFiberEquiv {D : Set Lattice}
    (x : PlanarProfile D) (B : Set D) (hB : ∀ v ∈ B, 0 < x.1 v) :
    BoundaryHeightFiber x B ≃ (FreeComponent x B → Bool) where
  toFun := boundarySign
  invFun := boundaryFiberOfSign x B hB
  left_inv h := by
    apply Subtype.ext
    change fiberOfSign x (extendBoundarySign (boundarySign h)) = h.1
    apply (absoluteHeightFiberEquiv x).injective
    change fiberSign (fiberOfSign x (extendBoundarySign (boundarySign h))) = fiberSign h.1
    rw [fiberSign_fiberOfSign]
    funext c
    by_cases hc : ComponentTouches x B c
    · rw [extendBoundarySign_of_touches _ hc]
      exact (fiberSign_eq_true_of_touches h hc).symm
    · exact extendBoundarySign_of_free (boundarySign h) ⟨c, hc⟩
  right_inv τ := by
    funext c
    change fiberSign (fiberOfSign x (extendBoundarySign τ)) c.1 = τ c
    rw [fiberSign_fiberOfSign]
    exact extendBoundarySign_of_free τ c

noncomputable instance boundaryHeightFiberFintype {D : Set Lattice} [Fintype D]
    (x : PlanarProfile D) (B : Set D) : Fintype (BoundaryHeightFiber x B) :=
  Subtype.fintype _

/-- The exact `2^k` cardinality after imposing the positive wiring. -/
theorem card_boundaryHeightFiber {D : Set Lattice} [Fintype D]
    (x : PlanarProfile D) (B : Set D) (hB : ∀ v ∈ B, 0 < x.1 v) :
    Fintype.card (BoundaryHeightFiber x B) = 2 ^ Fintype.card (FreeComponent x B) := by
  rw [Fintype.card_congr (boundaryHeightFiberEquiv x B hB), Fintype.card_fun,
    Fintype.card_bool]

lemma absoluteHom_Bpos_pos {D : Set Lattice} {C : PlanarBoundaryData D}
    (x : AbsoluteHom C) : ∀ v ∈ C.Bpos, 0 < x.1.1 v :=
  fun _ hv => absoluteCondition_Bpos_pos x.2 hv

/-- The literal fibre of `absoluteOfSignedHom` is the positively wired signed
fibre, with no sign assumption on individual `Bsym` vertices. -/
noncomputable def adaptedFiberEquiv {D : Set Lattice}
    (C : PlanarBoundaryData D) (x : AbsoluteHom C) :
    {h : SignedHom C // absoluteOfSignedHom C h = x} ≃
      BoundaryHeightFiber x.1 C.Bpos where
  toFun q :=
    ⟨⟨q.1.1, congrArg (fun z : AbsoluteHom C => z.1) q.2⟩,
      ((signedCondition_iff_absoluteCondition C q.1.1).mp q.1.2).2⟩
  invFun h := by
    have habs : planarProfileOfHeight h.1.1 = x.1 := h.1.2
    have hs : SignedCondition C h.1.1 := by
      apply (signedCondition_iff_absoluteCondition C h.1.1).mpr
      have ha : AbsoluteCondition C (planarProfileOfHeight h.1.1) := by
        rw [habs]
        exact x.2
      exact ⟨ha, h.2⟩
    have heq : absoluteOfSignedHom C (⟨h.1.1, hs⟩ : SignedHom C) = x := by
      apply Subtype.ext
      exact habs
    exact ⟨(⟨h.1.1, hs⟩ : SignedHom C), heq⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- All admissible signed heights are the disjoint sum of their actual
absolute-profile fibres. -/
noncomputable def signedHomEquivSigma {D : Set Lattice}
    (C : PlanarBoundaryData D) : SignedHom C ≃
      (Σ x : AbsoluteHom C, BoundaryHeightFiber x.1 C.Bpos) :=
  (Equiv.sigmaFiberEquiv (@absoluteOfSignedHom D C)).symm.trans
    (Equiv.sigmaCongrRight (adaptedFiberEquiv C))

/-- Exact cardinality of an adapted absolute fibre. -/
theorem card_adapted_signed_fiber {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (x : AbsoluteHom C) :
    Fintype.card {h : SignedHom C // absoluteOfSignedHom C h = x} =
      2 ^ Fintype.card (FreeComponent x.1 C.Bpos) := by
  rw [Fintype.card_congr (adaptedFiberEquiv C x)]
  exact card_boundaryHeightFiber x.1 C.Bpos (absoluteHom_Bpos_pos x)

/-- The cardinality of the actual `Hom` set is the sum of its multicluster
weights. -/
theorem card_signedHom {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] :
    Fintype.card (SignedHom C) =
      ∑ x : AbsoluteHom C, 2 ^ Fintype.card (FreeComponent x.1 C.Bpos) := by
  letI : Finite (AbsoluteHom C) := absoluteFiniteOfAdmissible C
  letI : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  rw [Fintype.card_congr (signedHomEquivSigma C), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro x _
  exact card_boundaryHeightFiber x.1 C.Bpos (absoluteHom_Bpos_pos x)

/-- Pushforward of the uniform signed sum to the exact exterior-profile law.
Dividing both sides by `card (SignedHom C)` gives precisely DCHLRR's
normalized `2^k / |Hom|` formula. -/
theorem sum_signedHom_absolute {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (F : PlanarProfile D → ℝ) :
    (∑ h : SignedHom C, F (absoluteOfSignedHom C h).1) =
      ∑ x : AbsoluteHom C, profileWeight C x * F x.1 := by
  letI : Finite (AbsoluteHom C) := absoluteFiniteOfAdmissible C
  letI : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  calc
    (∑ h : SignedHom C, F (absoluteOfSignedHom C h).1) =
        ∑ q : (Σ x : AbsoluteHom C, BoundaryHeightFiber x.1 C.Bpos), F q.1.1 := by
      apply Fintype.sum_equiv (signedHomEquivSigma C)
      intro h
      rfl
    _ = ∑ x : AbsoluteHom C, ∑ _h : BoundaryHeightFiber x.1 C.Bpos, F x.1 := by
      rw [Fintype.sum_sigma]
    _ = ∑ x : AbsoluteHom C, profileWeight C x * F x.1 := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [card_boundaryHeightFiber x.1 C.Bpos (absoluteHom_Bpos_pos x)]
      simp only [profileWeight, Nat.cast_pow, Nat.cast_ofNat]

/-- Real-valued normalization identity for the full compatible signed set. -/
theorem card_signedHom_cast {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] :
    (Fintype.card (SignedHom C) : ℝ) = ∑ x : AbsoluteHom C, profileWeight C x := by
  letI : Finite (AbsoluteHom C) := absoluteFiniteOfAdmissible C
  letI : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  rw [card_signedHom C]
  simp only [profileWeight, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]



noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private def cum {α : Type*} [Fintype α] [LinearOrder α] (p : α → ℝ) (i : α) : ℝ :=
  ∑ k, if k ≤ i then p k else 0

private def pre {α : Type*} [Fintype α] [LinearOrder α] (p : α → ℝ) (i : α) : ℝ :=
  ∑ k, if k < i then p k else 0

private def w {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (p : α → ℝ) (q : β → ℝ) (i : α) (j : β) : ℝ :=
  max 0 (min (cum p i) (cum q j) - max (pre p i) (pre q j))

private lemma pre_le_cum {α : Type*} [Fintype α] [LinearOrder α]
    {p : α → ℝ} (hp : 0 ≤ p) (i : α) : pre p i ≤ cum p i := by
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k < i
  · simp [hk, hk.le, hp k]
  · simp only [hk, ↓reduceIte]
    split
    · exact hp k
    · exact le_rfl

private lemma cum_sub_pre {α : Type*} [Fintype α] [LinearOrder α]
    (p : α → ℝ) (i : α) : cum p i - pre p i = p i := by
  unfold cum pre
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    by_cases hbi : b ≤ i
    · have hlt : b < i := lt_of_le_of_ne hbi hb
      simp [hbi, hlt]
    · have hib : i ≤ b := le_of_not_ge hbi
      simp [hbi, not_lt.mpr hib]
  · simp

private lemma pre_nonneg {α : Type*} [Fintype α] [LinearOrder α]
    {p : α → ℝ} (hp : 0 ≤ p) (i : α) : 0 ≤ pre p i := by
  apply Finset.sum_nonneg
  intro k _
  split
  · exact hp k
  · exact le_rfl

private lemma cum_nonneg {α : Type*} [Fintype α] [LinearOrder α]
    {p : α → ℝ} (hp : 0 ≤ p) (i : α) : 0 ≤ cum p i := by
  apply Finset.sum_nonneg
  intro k _
  split
  · exact hp k
  · exact le_rfl

private lemma cum_le_one {α : Type*} [Fintype α] [LinearOrder α]
    {p : α → ℝ} (hp : 0 ≤ p) (hsum : ∑ k, p k = 1) (i : α) : cum p i ≤ 1 := by
  rw [← hsum]
  apply Finset.sum_le_sum
  intro k _
  split
  · exact le_rfl
  · exact hp k

private lemma overlap_identity {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (min b d - max a c) = max 0 (min b d - a) - max 0 (min b c - a) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma w_nonneg {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] (p : α → ℝ) (q : β → ℝ) (i : α) (j : β) :
    0 ≤ w p q i j := le_max_left _ _

/-- The one fixed row has the prescribed mass by a telescoping overlap sum. -/
private lemma sum_w_row {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] {p : α → ℝ} {q : β → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpsum : ∑ k, p k = 1) (hqsum : ∑ k, q k = 1)
    (i : α) : ∑ j : β, w p q i j = p i := by
  let n := Fintype.card β
  let eu : (↥(Finset.univ : Finset β)) ≃o β := {
    toFun := fun x => x.1
    invFun := fun x => ⟨x, Finset.mem_univ x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := by intros; rfl }
  let e : Fin n ≃o β := (Finset.orderIsoOfFin Finset.univ (by simp [n])).trans eu
  let Q : ℕ → ℝ := fun r => ∑ k : Fin n, if k.1 < r then q (e k) else 0
  let T : ℝ → ℝ := fun t => max 0 (min (cum p i) t - pre p i)
  have hcum (j : Fin n) : cum q (e j) = Q (j.1 + 1) := by
    unfold cum Q
    calc
      (∑ k, if k ≤ e j then q k else 0) =
          ∑ k : Fin n, if e k ≤ e j then q (e k) else 0 := by
        symm
        apply Fintype.sum_equiv e.toEquiv
        intro k
        rfl
      _ = Q (j.1 + 1) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k ≤ j
        · have hle : e k ≤ e j := e.le_iff_le.mpr hk
          have hlt : k.1 < j.1 + 1 := by omega
          simp [hle, hlt]
        · have hnle : ¬ e k ≤ e j := fun h => hk (e.le_iff_le.mp h)
          have hnlt : ¬ k.1 < j.1 + 1 := by omega
          simp [hnle, hnlt]
  have hpre (j : Fin n) : pre q (e j) = Q j.1 := by
    unfold pre Q
    calc
      (∑ k, if k < e j then q k else 0) =
          ∑ k : Fin n, if e k < e j then q (e k) else 0 := by
        symm
        apply Fintype.sum_equiv e.toEquiv
        intro k
        rfl
      _ = Q j.1 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k < j
        · have hlt : e k < e j := e.lt_iff_lt.mpr hk
          have hlt' : k.1 < j.1 := hk
          simp [hlt, hlt']
        · have hnlt : ¬ e k < e j := fun h => hk (e.lt_iff_lt.mp h)
          have hnlt' : ¬ k.1 < j.1 := hk
          simp [hnlt, hnlt']
  have hstep (j : Fin n) : w p q i (e j) = T (Q (j.1 + 1)) - T (Q j.1) := by
    unfold w T
    rw [hcum, hpre]
    have hQ : Q j.1 ≤ Q (j.1 + 1) := by
      rw [← hpre j, ← hcum j]
      exact pre_le_cum hq (e j)
    exact overlap_identity (pre_le_cum hp i) hQ
  calc
    (∑ j : β, w p q i j) = ∑ j : Fin n, w p q i (e j) := by
      symm
      apply Fintype.sum_equiv e.toEquiv
      intro j
      rfl
    _ = ∑ j : Fin n, (T (Q (j.1 + 1)) - T (Q j.1)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hstep j
    _ = ∑ r ∈ Finset.range n, (T (Q (r + 1)) - T (Q r)) := by
      exact Fin.sum_univ_eq_sum_range (fun r => T (Q (r + 1)) - T (Q r)) n
    _ = T (Q n) - T (Q 0) := Finset.sum_range_sub (fun r => T (Q r)) n
    _ = p i := by
      have hQn : Q n = 1 := by
        unfold Q
        calc
          _ = ∑ k : Fin n, q (e k) := by
            apply Finset.sum_congr rfl
            intro k _
            simp [k.2]
          _ = ∑ k : β, q k := e.toEquiv.sum_comp q
          _ = 1 := hqsum
      have hQ0 : Q 0 = 0 := by simp [Q]
      rw [hQn, hQ0]
      have hle : cum p i ≤ 1 := cum_le_one hp hpsum i
      have hnonneg : 0 ≤ cum p i := cum_nonneg hp i
      have hpre0 : 0 ≤ pre p i := pre_nonneg hp i
      have hpc : pre p i ≤ cum p i := pre_le_cum hp i
      simp only [T]
      rw [min_eq_left hle, min_eq_right hnonneg]
      rw [max_eq_right (by linarith : 0 ≤ cum p i - pre p i)]
      rw [max_eq_left (by linarith : 0 - pre p i ≤ 0)]
      simpa using cum_sub_pre p i


noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private lemma w_comm {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] (p : α → ℝ) (q : β → ℝ) (i : α) (j : β) :
    w p q i j = w q p j i := by
  unfold w
  rw [min_comm (cum p i) (cum q j), max_comm (pre p i) (pre q j)]

private lemma sum_w_col {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] {p : α → ℝ} {q : β → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpsum : ∑ k, p k = 1) (hqsum : ∑ k, q k = 1)
    (j : β) : ∑ i : α, w p q i j = q j := by
  calc
    _ = ∑ i : α, w q p j i := by
      apply Finset.sum_congr rfl
      intro i _
      exact w_comm p q i j
    _ = q j := sum_w_row hq hp hqsum hpsum j

private lemma sum_w {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] {p : α → ℝ} {q : β → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpsum : ∑ k, p k = 1) (hqsum : ∑ k, q k = 1) :
    ∑ z : α × β, w p q z.1 z.2 = 1 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : α, p i := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_w_row hp hq hpsum hqsum i
    _ = 1 := hpsum

private def valueCdf {α : Type*} [Fintype α] (a : α → ℤ) (p : α → ℝ) (z : ℤ) : ℝ :=
  ∑ i, if a i ≤ z then p i else 0

private lemma ordered_w_of_cdf {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] (a : α → ℤ) (b : β → ℤ)
    (ha : StrictMono a) (hb : StrictMono b) {p : α → ℝ} {q : β → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hcdf : ∀ z, valueCdf b q z ≤ valueCdf a p z)
    (i : α) (j : β) (hij : w p q i j ≠ 0) : a i ≤ b j := by
  by_contra hn
  have hba : b j < a i := lt_of_not_ge hn
  have hqp : cum q j ≤ pre p i := by
    have hpre : valueCdf a p (b j) ≤ pre p i := by
      unfold valueCdf pre
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : a k ≤ b j
      · have hki : k < i := ha.lt_iff_lt.mp (lt_of_le_of_lt hk hba)
        simp [hk, hki, hp k]
      · simp only [hk, ↓reduceIte]
        split
        · exact hp k
        · exact le_rfl
    have hcq : cum q j = valueCdf b q (b j) := by
      unfold cum valueCdf
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k ≤ j
      · have hv : b k ≤ b j := hb.le_iff_le.mpr hk
        simp [hk, hv]
      · have hv : ¬ b k ≤ b j := fun h => hk (hb.le_iff_le.mp h)
        simp [hk, hv]
    calc
      cum q j = valueCdf b q (b j) := hcq
      _ ≤ valueCdf a p (b j) := hcdf _
      _ ≤ pre p i := hpre
  have hmin : min (cum p i) (cum q j) ≤ max (pre p i) (pre q j) := by
    exact (min_le_right _ _).trans (hqp.trans (le_max_left _ _))
  apply hij
  unfold w
  exact max_eq_left (sub_nonpos.mpr hmin)

/-- The explicit finite quantile coupling for integer-valued one-site laws. -/
private theorem exists_integer_quantile_coupling {α β : Type*}
    [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (a : α → ℤ) (b : β → ℤ) (ha : StrictMono a) (hb : StrictMono b)
    (p : α → ℝ) (q : β → ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1)
    (hcdf : ∀ z, valueCdf b q z ≤ valueCdf a p z) :
    ∃ c : α × β → ℝ, (∀ z, 0 ≤ c z) ∧ (∑ z, c z = 1) ∧
      (∀ i, ∑ j, c (i, j) = p i) ∧ (∀ j, ∑ i, c (i, j) = q j) ∧
      (∀ i j, c (i, j) ≠ 0 → a i ≤ b j) := by
  refine ⟨fun z => w p q z.1 z.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact w_nonneg p q z.1 z.2
  · exact sum_w hp hq hpsum hqsum
  · intro i
    exact sum_w_row hp hq hpsum hqsum i
  · intro j
    exact sum_w_col hp hq hpsum hqsum j
  · exact ordered_w_of_cdf a b ha hb hp hq hcdf


/-- Finite common carrier for two adapted boundary conditions. -/
abbrev CrossProfiles {D : Set Lattice}
    (C C' : PlanarBoundaryData D) := UnionSubtype (AbsoluteCondition C) (AbsoluteCondition C')

noncomputable instance crossProfilesFinite {D : Set Lattice}
    (C C' : PlanarBoundaryData D) [Finite (AbsoluteHom C)] [Finite (AbsoluteHom C')] :
    Finite (CrossProfiles C C') := unionFinite _ _

noncomputable instance crossProfilesFintype {D : Set Lattice}
    (C C' : PlanarBoundaryData D) [Finite (AbsoluteHom C)] [Finite (AbsoluteHom C')] :
    Fintype (CrossProfiles C C') := Fintype.ofFinite _

/-- The first actual raw law on the common finite carrier. -/
def crossLeftLaw {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Finite (AbsoluteHom C)] [Finite (AbsoluteHom C')] : TorusLimit.SupportedFiniteLaw (CrossProfiles C C') where
  weight x := absoluteRawWeight C x.1
  support x := AbsoluteCondition C x.1
  weight_nonneg x := absoluteRawWeight_nonneg C x.1
  weight_pos x hx := by
    unfold absoluteRawWeight
    rw [if_pos hx]
    exact pow_pos (by norm_num) _
  weight_eq_zero x hx := by simp [absoluteRawWeight, hx]

/-- The second actual raw law on the same common finite carrier. -/
def crossRightLaw {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Finite (AbsoluteHom C)] [Finite (AbsoluteHom C')] : TorusLimit.SupportedFiniteLaw (CrossProfiles C C') where
  weight x := absoluteRawWeight C' x.1
  support x := AbsoluteCondition C' x.1
  weight_nonneg x := absoluteRawWeight_nonneg C' x.1
  weight_pos x hx := by
    unfold absoluteRawWeight
    rw [if_pos hx]
    exact pow_pos (by norm_num) _
  weight_eq_zero x hx := by simp [absoluteRawWeight, hx]

/-- One-coordinate exterior equality on the common carrier. -/
def SameOutside {D : Set Lattice} {C C' : PlanarBoundaryData D}
    (v : D) (x y : CrossProfiles C C') : Prop :=
  ∀ w : D, w ≠ v → x.1.1 w = y.1.1 w

lemma SameOutside.refl {D : Set Lattice} {C C' : PlanarBoundaryData D}
    (v : D) (x : CrossProfiles C C') : SameOutside v x x := fun _ _ => rfl

lemma SameOutside.symm {D : Set Lattice} {C C' : PlanarBoundaryData D}
    {v : D} {x y : CrossProfiles C C'} (h : SameOutside v x y) : SameOutside v y x :=
  fun w hw => (h w hw).symm

lemma SameOutside.trans {D : Set Lattice} {C C' : PlanarBoundaryData D}
    {v : D} {x y z : CrossProfiles C C'}
    (hxy : SameOutside v x y) (hyz : SameOutside v y z) : SameOutside v x z :=
  fun w hw => (hxy w hw).trans (hyz w hw)

private lemma sum_subtype_zero {α : Type*} (p : α → Prop)
    [Fintype α] [Fintype (Subtype p)] (f : α → ℝ) (hf : ∀ a, ¬ p a → f a = 0) :
    (∑ a : Subtype p, f a.1) = ∑ a, f a := by
  calc
    (∑ a : Subtype p, f a.1) = ∑ a ∈ Finset.univ.filter p, f a := by
      symm
      apply Finset.sum_subtype
      simp
    _ = ∑ a, f a := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a _ ha
      exact hf a (by simpa using ha)

private lemma sum_subtype_ite {α : Type*} (p : α → Prop)
    [Fintype α] [Fintype (Subtype p)] (f : α → ℝ) :
    (∑ a : Subtype p, f a.1) = ∑ a, if p a then f a else 0 := by
  calc
    (∑ a : Subtype p, f a.1) = ∑ a ∈ Finset.univ.filter p, f a := by
      symm
      apply Finset.sum_subtype
      simp
    _ = ∑ a, if p a then f a else 0 := by
      rw [Finset.sum_filter]

/-- Evaluation at the one updated coordinate. -/
def crossCentre {D : Set Lattice} {C C' : PlanarBoundaryData D}
    (v : D) (x : CrossProfiles C C') : ℤ := x.1.1 v

private lemma local_cdf_neg_comparison {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') (v : D)
    (s t : CrossProfiles C C')
    (hs : AbsoluteCondition C s.1) (ht : AbsoluteCondition C' t.1) (hst : s ≤ t)
    (z : ℤ) :
    (∑ x : {x : CrossProfiles C C' // SameOutside v s x},
      (crossLeftLaw C C').weight x.1 *
        -(if crossCentre v x.1 ≤ z then (1 : ℝ) else 0)) /
        (∑ x : {x : CrossProfiles C C' // SameOutside v s x},
          (crossLeftLaw C C').weight x.1) ≤
    (∑ x : {x : CrossProfiles C C' // SameOutside v t x},
      (crossRightLaw C C').weight x.1 *
        -(if crossCentre v x.1 ≤ z then (1 : ℝ) else 0)) /
        (∑ x : {x : CrossProfiles C C' // SameOutside v t x},
          (crossRightLaw C C').weight x.1) := by
  letI : DistribLattice (CrossProfiles C C') := unionDistribLattice _ _
    (fun ha hb => absolute_condition_inf_sup (BoundaryOrder.refl C) ha hb)
    (fun ha hb => absolute_condition_inf_sup (BoundaryOrder.refl C') ha hb)
    (fun ha hb => absolute_condition_inf_sup hCC' ha hb)
  letI : Finite (AbsoluteHom C) := absoluteFiniteOfAdmissible C
  letI : Finite (AbsoluteHom C') := absoluteFiniteOfAdmissible C'
  letI : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  letI : Fintype (AbsoluteHom C') := Fintype.ofFinite _
  letI : Finite (CrossProfiles C C') := crossProfilesFinite C C'
  letI : Fintype (CrossProfiles C C') := Fintype.ofFinite _
  have hp : ∀ {a b : CrossProfiles C C'}, SameOutside v s a → SameOutside v s b →
      SameOutside v s (a ⊓ b) ∧ SameOutside v s (a ⊔ b) := by
    intro a b ha hb
    constructor <;> intro w hw
    · change s.1.1 w = min (a.1.1 w) (b.1.1 w)
      rw [← ha w hw, ← hb w hw]
      simp
    · change s.1.1 w = max (a.1.1 w) (b.1.1 w)
      rw [← ha w hw, ← hb w hw]
      simp
  have hq : ∀ {a b : CrossProfiles C C'}, SameOutside v t a → SameOutside v t b →
      SameOutside v t (a ⊓ b) ∧ SameOutside v t (a ⊔ b) := by
    intro a b ha hb
    constructor <;> intro w hw
    · change t.1.1 w = min (a.1.1 w) (b.1.1 w)
      rw [← ha w hw, ← hb w hw]
      simp
    · change t.1.1 w = max (a.1.1 w) (b.1.1 w)
      rw [← ha w hw, ← hb w hw]
      simp
  have hpq : ∀ {a b : CrossProfiles C C'}, SameOutside v s a → SameOutside v t b →
      SameOutside v s (a ⊓ b) ∧ SameOutside v t (a ⊔ b) := by
    intro a b ha hb
    constructor
    · intro w hw
      change s.1.1 w = min (a.1.1 w) (b.1.1 w)
      rw [← ha w hw, ← hb w hw]
      exact (min_eq_left (hst w)).symm
    · intro w hw
      change t.1.1 w = max (a.1.1 w) (b.1.1 w)
      rw [← ha w hw, ← hb w hw]
      exact (max_eq_right (hst w)).symm
  let μ := crossLeftLaw C C'
  let ν := crossRightLaw C C'
  have hZp : 0 < ∑ x : {x : CrossProfiles C C' // SameOutside v s x}, μ.weight x.1 := by
    apply Finset.sum_pos'
    · intro x _
      exact μ.weight_nonneg x.1
    · refine ⟨⟨s, SameOutside.refl v s⟩, Finset.mem_univ _, ?_⟩
      exact μ.weight_pos s hs
  have hZq : 0 < ∑ x : {x : CrossProfiles C C' // SameOutside v t x}, ν.weight x.1 := by
    apply Finset.sum_pos'
    · intro x _
      exact ν.weight_nonneg x.1
    · refine ⟨⟨t, SameOutside.refl v t⟩, Finset.mem_univ _, ?_⟩
      exact ν.weight_pos t ht
  have hmono : Monotone (fun x : CrossProfiles C C' =>
      -(if crossCentre v x ≤ z then (1 : ℝ) else 0)) := by
    intro a b hab
    by_cases hb : crossCentre v b ≤ z
    · have ha : crossCentre v a ≤ z := (hab v).trans hb
      simp [ha, hb]
    · by_cases ha : crossCentre v a ≤ z <;> simp [ha, hb]
  exact normalized_sum_le_of_cross_holley
    (SameOutside v s) (SameOutside v t) hp hq hpq
    μ.weight ν.weight μ.weight_nonneg ν.weight_nonneg
    (fun a b => absoluteRawWeight_cross_holley hCC' a.1 b.1) _ hmono hZp hZq

private lemma local_neg_cdf_raw_eq_kernel {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (μ : TorusLimit.SupportedFiniteLaw (CrossProfiles C C'))
    (v : D) (s : CrossProfiles C C') (hs : μ.support s) (z : ℤ) :
    (∑ x : {x : CrossProfiles C C' // SameOutside v s x},
      μ.weight x.1 * -(if crossCentre v x.1 ≤ z then (1 : ℝ) else 0)) /
        (∑ x : {x : CrossProfiles C C' // SameOutside v s x}, μ.weight x.1) =
      -(∑ x : {x : CrossProfiles C C' // SameOutside v s x},
        if crossCentre v x.1 ≤ z then
          TorusLimit.PositiveFiniteLaw.fiberKernel μ.weight (SameOutside v) s x.1 else 0) := by
  let A := {x : CrossProfiles C C' // SameOutside v s x}
  let F : A → ℝ := fun x => if crossCentre v x.1 ≤ z then (1 : ℝ) else 0
  have hden : (∑ x : A, μ.weight x.1) =
      TorusLimit.PositiveFiniteLaw.fiberNorm μ.weight (SameOutside v) s := by
    exact sum_subtype_ite (SameOutside v s) μ.weight
  have hneg : (∑ x : A, μ.weight x.1 * -(if crossCentre v x.1 ≤ z then (1 : ℝ) else 0)) =
      -(∑ x : A, μ.weight x.1 * F x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [F]
    ring
  rw [hneg, neg_div, hden]
  congr 1
  calc
    (∑ x : A, μ.weight x.1 * F x) /
        TorusLimit.PositiveFiniteLaw.fiberNorm μ.weight (SameOutside v) s =
      ∑ x : A, (if crossCentre v x.1 ≤ z then μ.weight x.1 else 0) /
        TorusLimit.PositiveFiniteLaw.fiberNorm μ.weight (SameOutside v) s := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : crossCentre v x.1 ≤ z <;> simp [F, hx]
    _ = ∑ x : A, if crossCentre v x.1 ≤ z then
        TorusLimit.PositiveFiniteLaw.fiberKernel μ.weight (SameOutside v) s x.1 else 0 := by
      unfold TorusLimit.PositiveFiniteLaw.fiberKernel
      unfold TorusLimit.PositiveFiniteLaw.fiberWeight
      apply Finset.sum_congr rfl
      intro x _
      have hx : SameOutside v s x.1 := x.2
      simp only [hx, if_true]
      by_cases hz : crossCentre v x.1 ≤ z <;> simp [hz]

/-- The quantile hypothesis for the actual normalized one-site kernels. -/
private lemma local_cdf_le {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') (v : D)
    (s t : CrossProfiles C C')
    (hs : AbsoluteCondition C s.1) (ht : AbsoluteCondition C' t.1) (hst : s ≤ t) (z : ℤ) :
    (∑ x : {x : CrossProfiles C C' // SameOutside v t x},
      if crossCentre v x.1 ≤ z then
        TorusLimit.PositiveFiniteLaw.fiberKernel
          (crossRightLaw C C').weight (SameOutside v) t x.1 else 0) ≤
    ∑ x : {x : CrossProfiles C C' // SameOutside v s x},
      if crossCentre v x.1 ≤ z then
        TorusLimit.PositiveFiniteLaw.fiberKernel
          (crossLeftLaw C C').weight (SameOutside v) s x.1 else 0 := by
  have hL := local_neg_cdf_raw_eq_kernel C C' (crossLeftLaw C C') v s hs z
  have hR := local_neg_cdf_raw_eq_kernel C C' (crossRightLaw C C') v t ht z
  have h := local_cdf_neg_comparison C C' hCC' v s t hs ht hst z
  rw [hL, hR] at h
  exact neg_le_neg_iff.mp h

/-- Genuine ordered coupling of the two actual one-site absolute-height
kernels at any supported ordered source pair. -/
noncomputable def planarAbsoluteLocalOrderedCoupling {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') (v : D)
    (s t : CrossProfiles C C')
    (hs : AbsoluteCondition C s.1) (ht : AbsoluteCondition C' t.1) (hst : s ≤ t) :
    TorusLimit.LocalOrderedFiberCoupling
      (crossLeftLaw C C').weight (crossRightLaw C C').weight
      (SameOutside v) (SameOutside v) s t := by
  let μ := crossLeftLaw C C'
  let ν := crossRightLaw C C'
  let A := {x : CrossProfiles C C' // SameOutside v s x}
  let B := {x : CrossProfiles C C' // SameOutside v t x}
  let a : A → ℤ := fun x => crossCentre v x.1
  let b : B → ℤ := fun x => crossCentre v x.1
  have hainj : Function.Injective a := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext w
    by_cases hw : w = v
    · subst w
      exact hxy
    · exact (x.2 w hw).symm.trans (y.2 w hw)
  have hbinj : Function.Injective b := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext w
    by_cases hw : w = v
    · subst w
      exact hxy
    · exact (x.2 w hw).symm.trans (y.2 w hw)
  letI : LinearOrder A := LinearOrder.lift' a hainj
  letI : LinearOrder B := LinearOrder.lift' b hbinj
  have ha : @StrictMono A ℤ instDistribLatticeOfLinearOrder.toSemilatticeInf.toPreorder
    ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.toPreorder a := by
    intro x y hxy
    exact hxy
  have hb : @StrictMono B ℤ instDistribLatticeOfLinearOrder.toSemilatticeInf.toPreorder
    ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.toPreorder b := by
    intro x y hxy
    exact hxy
  let p : A → ℝ := fun x =>
    TorusLimit.PositiveFiniteLaw.fiberKernel μ.weight (SameOutside v) s x.1
  let q : B → ℝ := fun x =>
    TorusLimit.PositiveFiniteLaw.fiberKernel ν.weight (SameOutside v) t x.1
  have hp : 0 ≤ p := by
    intro x
    exact TorusLimit.fiberKernel_nonneg_of_weight_nonneg μ.weight_nonneg _ _
  have hq : 0 ≤ q := by
    intro x
    exact TorusLimit.fiberKernel_nonneg_of_weight_nonneg ν.weight_nonneg _ _
  have hpSum : ∑ x : A, p x = 1 := by
    calc
      (∑ x : A, p x) = ∑ x : CrossProfiles C C',
          TorusLimit.PositiveFiniteLaw.fiberKernel μ.weight (SameOutside v) s x := by
        apply sum_subtype_zero (SameOutside v s)
          (fun x => TorusLimit.PositiveFiniteLaw.fiberKernel μ.weight (SameOutside v) s x)
        intro x hx
        unfold TorusLimit.PositiveFiniteLaw.fiberKernel
        unfold TorusLimit.PositiveFiniteLaw.fiberWeight
        simp [hx]
      _ = 1 := TorusLimit.SupportedFiniteLaw.sum_fiberKernel_of_support
        μ (SameOutside.refl v) s hs
  have hqSum : ∑ x : B, q x = 1 := by
    calc
      (∑ x : B, q x) = ∑ x : CrossProfiles C C',
          TorusLimit.PositiveFiniteLaw.fiberKernel ν.weight (SameOutside v) t x := by
        apply sum_subtype_zero (SameOutside v t)
          (fun x => TorusLimit.PositiveFiniteLaw.fiberKernel ν.weight (SameOutside v) t x)
        intro x hx
        unfold TorusLimit.PositiveFiniteLaw.fiberKernel
        unfold TorusLimit.PositiveFiniteLaw.fiberWeight
        simp [hx]
      _ = 1 := TorusLimit.SupportedFiniteLaw.sum_fiberKernel_of_support
        ν (SameOutside.refl v) t ht
  have hcdf : ∀ z, valueCdf b q z ≤ valueCdf a p z := by
    intro z
    exact local_cdf_le C C' hCC' v s t hs ht hst z
  have hex := exists_integer_quantile_coupling a b ha hb p q hp hq hpSum hqSum hcdf
  let c : A × B → ℝ := Classical.choose hex
  have hc : (∀ z, 0 ≤ c z) ∧ (∑ z, c z = 1) ∧
      (∀ i, ∑ j, c (i, j) = p i) ∧ (∀ j, ∑ i, c (i, j) = q j) ∧
      (∀ i j, c (i, j) ≠ 0 → a i ≤ b j) := Classical.choose_spec hex
  have hc0 := hc.1
  have hcsum := hc.2.1
  have hcfst := hc.2.2.1
  have hcsnd := hc.2.2.2.1
  have hcord := hc.2.2.2.2
  let lift : CrossProfiles C C' × CrossProfiles C C' → ℝ := fun z =>
    if hx : SameOutside v s z.1 then
      if hy : SameOutside v t z.2 then c (⟨z.1, hx⟩, ⟨z.2, hy⟩) else 0 else 0
  have hordered {x : A} {y : B} (hxy : a x ≤ b y) : x.1 ≤ y.1 := by
    intro w
    by_cases hw : w = v
    · subst w
      exact hxy
    · rw [← x.2 w hw, ← y.2 w hw]
      exact hst w
  have hfst (x : CrossProfiles C C') :
      (∑ y, lift (x, y)) =
        TorusLimit.PositiveFiniteLaw.fiberKernel μ.weight (SameOutside v) s x := by
    by_cases hx : SameOutside v s x
    · let xA : A := ⟨x, hx⟩
      have hsum : (∑ b : B, lift (x, b.1)) = ∑ y, lift (x, y) := by
        apply sum_subtype_zero (SameOutside v t) (fun y => lift (x, y))
        intro y hy
        simp [lift, hy]
      calc
        (∑ y, lift (x, y)) = ∑ b : B, lift (x, b.1) := hsum.symm
        _ = ∑ b : B, c (xA, b) := by
          apply Finset.sum_congr rfl
          intro b _
          simp [lift, hx, b.2, xA]
        _ = p xA := hcfst xA
        _ = _ := rfl
    · simp [lift, hx, TorusLimit.PositiveFiniteLaw.fiberKernel,
        TorusLimit.PositiveFiniteLaw.fiberWeight]
  have hsnd (y : CrossProfiles C C') :
      (∑ x, lift (x, y)) =
        TorusLimit.PositiveFiniteLaw.fiberKernel ν.weight (SameOutside v) t y := by
    by_cases hy : SameOutside v t y
    · let yB : B := ⟨y, hy⟩
      have hsum : (∑ a : A, lift (a.1, y)) = ∑ x, lift (x, y) := by
        apply sum_subtype_zero (SameOutside v s) (fun x => lift (x, y))
        intro x hx
        simp [lift, hx]
      calc
        (∑ x, lift (x, y)) = ∑ a : A, lift (a.1, y) := hsum.symm
        _ = ∑ a : A, c (a, yB) := by
          apply Finset.sum_congr rfl
          intro a _
          simp [lift, hy, a.2, yB]
        _ = q yB := hcsnd yB
        _ = _ := rfl
    · simp [lift, hy, TorusLimit.PositiveFiniteLaw.fiberKernel,
        TorusLimit.PositiveFiniteLaw.fiberWeight]
  exact {
    weight := lift
    nonneg := by
      intro z
      by_cases hx : SameOutside v s z.1 <;> by_cases hy : SameOutside v t z.2
      <;> simp [lift, hx, hy, hc0]
    sum_weight := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ x : CrossProfiles C C',
            TorusLimit.PositiveFiniteLaw.fiberKernel μ.weight (SameOutside v) s x := by
          apply Finset.sum_congr rfl
          intro x _
          exact hfst x
        _ = 1 := TorusLimit.SupportedFiniteLaw.sum_fiberKernel_of_support
          μ (SameOutside.refl v) s hs
    fst_margin := hfst
    snd_margin := hsnd
    source_ordered := hst
    ordered := by
      intro z hz
      by_cases hx : SameOutside v s z.1
      · by_cases hy : SameOutside v t z.2
        · exact hordered (x := (⟨z.1, hx⟩ : A)) (y := (⟨z.2, hy⟩ : B))
            (hcord ⟨z.1, hx⟩ ⟨z.2, hy⟩ (by simpa [lift, hx, hy] using hz))
        · simp [lift, hy] at hz
      · simp [lift, hx] at hz
  }

/-- Equality outside one vertex on an underlying planar profile. -/
def ProfileSameOutside {D : Set Lattice} (v : D) (x y : PlanarProfile D) : Prop :=
  ∀ w : D, w ≠ v → x.1 w = y.1 w

lemma ProfileSameOutside.refl {D : Set Lattice} (v : D) (x : PlanarProfile D) :
    ProfileSameOutside v x x := fun _ _ => rfl

lemma ProfileSameOutside.symm {D : Set Lattice} {v : D} {x y : PlanarProfile D}
    (h : ProfileSameOutside v x y) : ProfileSameOutside v y x :=
  fun w hw => (h w hw).symm

/-- A one-coordinate replacement with certified unit jumps to all neighbours. -/
def setPlanarCentre {D : Set Lattice} (x : PlanarProfile D) (v : D) (zval : ℤ) (hz : ∀ w : D, (planarGraph D).Adj w v → |zval - x.1 w| = 1)
    (hznonneg : 0 ≤ zval) (hzeven : EvenVertex v.1 → Even zval) : PlanarProfile D where
  val := fun u => if u = v then zval else x.1 u
  property := by
    refine ⟨?_, ?_⟩
    · constructor
      · intro u w huw
        dsimp only
        by_cases hu : u = v
        · subst u
          by_cases hw : w = v
          · subst w
            have hh := x.2.1.1 huw
            simp at hh
          · rw [if_pos rfl, if_neg hw]
            exact hz w (SimpleGraph.Adj.symm huw)
        · by_cases hw : w = v
          · subst w
            rw [if_neg hu, if_pos rfl]
            rw [abs_sub_comm]
            exact hz u huw
          · rw [if_neg hu, if_neg hw]
            exact x.2.1.1 huw
      · intro u hu
        dsimp only
        by_cases hu' : u = v
        · subst u
          rw [if_pos rfl]
          exact hzeven hu
        · rw [if_neg hu']
          exact x.2.1.2 u hu
    · intro u
      dsimp only
      by_cases hu : u = v
      · subst u
        rw [if_pos rfl]
        exact hznonneg
      · rw [if_neg hu]
        exact x.2.2 u

@[simp] lemma setPlanarCentre_self {D : Set Lattice} (x : PlanarProfile D) (v : D) (zval : ℤ) (hz : ∀ w : D, (planarGraph D).Adj w v → |zval - x.1 w| = 1)
    (hznonneg : 0 ≤ zval) (hzeven : EvenVertex v.1 → Even zval) :
    (setPlanarCentre x v zval hz hznonneg hzeven).1 v = zval := by simp [setPlanarCentre]

lemma setPlanarCentre_off {D : Set Lattice} (x : PlanarProfile D) (v : D) (zval : ℤ) (hz : ∀ w : D, (planarGraph D).Adj w v → |zval - x.1 w| = 1)
    (hznonneg : 0 ≤ zval) (hzeven : EvenVertex v.1 → Even zval)
    {u : D} (hu : u ≠ v) :
    (setPlanarCentre x v zval hz hznonneg hzeven).1 u = x.1 u := by
  simp [setPlanarCentre, hu]

/-- Interval boundary conditions are inherited by any profile between two
compatible profiles. -/
lemma absoluteCondition_of_between {D : Set Lattice} (C : PlanarBoundaryData D)
    {lower upper mid : PlanarProfile D}
    (hl : AbsoluteCondition C lower) (hu : AbsoluteCondition C upper)
    (hlm : ∀ v, lower.1 v ≤ mid.1 v) (hmu : ∀ v, mid.1 v ≤ upper.1 v) :
    AbsoluteCondition C mid := by
  intro v hv
  have a := hl v hv
  have b := hu v hv
  change C.lower v ≤ (mid.1 v : EInt) ∧ (mid.1 v : EInt) ≤ C.upper v
  change C.lower v ≤ (lower.1 v : EInt) ∧ (lower.1 v : EInt) ≤ C.upper v at a
  change C.lower v ≤ (upper.1 v : EInt) ∧ (upper.1 v : EInt) ≤ C.upper v at b
  exact ⟨a.1.trans (WithBotTop.coe_le_coe.mpr (hlm v)),
    (WithBotTop.coe_le_coe.mpr (hmu v)).trans b.2⟩

/-- Total integer excess of one nonnegative profile over another. -/
def planarProfileGap {D : Set Lattice} [Fintype D]
    (x y : PlanarProfile D) : ℕ := ∑ v : D, (x.1 v - y.1 v).toNat

lemma absoluteHom_ext_of_values {D : Set Lattice} {C : PlanarBoundaryData D}
    {x y : AbsoluteHom C} (h : ∀ v, x.1.1 v = y.1.1 v) : x = y := by
  apply Subtype.ext
  apply Subtype.ext
  funext v
  exact h v

lemma absolute_updatePath_reverse {D : Set Lattice} {C : PlanarBoundaryData D}
    {x y : AbsoluteHom C}
    (h : Relation.ReflTransGen (TorusLimit.PositiveFiniteLaw.UpdateEdge
      (fun v (a b : AbsoluteHom C) => ProfileSameOutside v a.1 b.1)) x y) :
    Relation.ReflTransGen (TorusLimit.PositiveFiniteLaw.UpdateEdge
      (fun v (a b : AbsoluteHom C) => ProfileSameOutside v a.1 b.1)) y x := by
  induction h with
  | refl => exact .refl
  | @tail a b hxa hab ih =>
    rcases hab with ⟨v, hv⟩
    exact Relation.ReflTransGen.head ⟨v, ProfileSameOutside.symm hv⟩ ih

/-- Every ordered pair of actual adapted planar profiles is joined by legal
single-coordinate updates. -/
theorem absoluteHom_updatePath_to_lower {D : Set Lattice} [Fintype D]
    {C : PlanarBoundaryData D} (x y : AbsoluteHom C)
    (hle : ∀ v, y.1.1 v ≤ x.1.1 v) :
    Relation.ReflTransGen (TorusLimit.PositiveFiniteLaw.UpdateEdge
      (fun v (a b : AbsoluteHom C) => ProfileSameOutside v a.1 b.1)) x y := by
  by_cases heq : x = y
  · subst y
    exact .refl
  · have hex : ∃ v : D, y.1.1 v < x.1.1 v := by
      by_contra hn
      push Not at hn
      exact heq (absoluteHom_ext_of_values (fun v => le_antisymm (hn v) (hle v)))
    let S : Finset D := Finset.univ.filter (fun v => y.1.1 v < x.1.1 v)
    have hS : S.Nonempty := by
      rcases hex with ⟨v, hv⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S (fun w => x.1.1 w) hS
    have hvlt : y.1.1 v < x.1.1 v := (Finset.mem_filter.mp hvS).2
    have hnbr : ∀ w : D, (planarGraph D).Adj w v → x.1.1 w = x.1.1 v - 1 := by
      intro w hwv
      have habsx : |x.1.1 v - x.1.1 w| = 1 :=
        (abs_sub_comm _ _).trans (x.1.2.1.1 hwv)
      rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp habsx with hw | hw
      · omega
      · exfalso
        by_cases hwlt : y.1.1 w < x.1.1 w
        · have hwle := hvmax w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwlt⟩)
          omega
        · have hweq : x.1.1 w = y.1.1 w :=
            le_antisymm (le_of_not_gt hwlt) (hle w)
          have habsy : |y.1.1 v - y.1.1 w| = 1 :=
            (abs_sub_comm _ _).trans (y.1.2.1.1 hwv)
          rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp habsy with hy | hy <;> omega
    by_cases hiso : ∀ w : D, ¬ (planarGraph D).Adj w v
    · let z : ℤ := y.1.1 v
      have hzn : 0 ≤ z := y.1.2.2 v
      have hz : ∀ w : D, (planarGraph D).Adj w v → |z - x.1.1 w| = 1 := by
        intro w hw
        exact False.elim (hiso w hw)
      have hze : EvenVertex v.1 → Even z := by
        intro hv
        exact y.1.2.1.2 v hv
      let mid : PlanarProfile D := setPlanarCentre x.1 v z hz hzn hze
      have hmself : mid.1 v = z := by simp [mid]
      have hmoff : ∀ u : D, u ≠ v → mid.1 u = x.1.1 u := by
        intro u hu
        exact setPlanarCentre_off x.1 v z hz hzn hze hu
      have hym : ∀ u, y.1.1 u ≤ mid.1 u := by
        intro u
        by_cases hu : u = v
        · subst u
          rw [hmself]
        · rw [hmoff u hu]
          exact hle u
      have hmx : ∀ u, mid.1 u ≤ x.1.1 u := by
        intro u
        by_cases hu : u = v
        · subst u
          rw [hmself]
          exact le_of_lt hvlt
        · rw [hmoff u hu]
      let η : AbsoluteHom C := ⟨mid, absoluteCondition_of_between C y.2 x.2 hym hmx⟩
      have hout : ProfileSameOutside v x.1 η.1 := by
        intro u hu
        exact (hmoff u hu).symm
      have hpath : Relation.ReflTransGen (TorusLimit.PositiveFiniteLaw.UpdateEdge
          (fun v (a b : AbsoluteHom C) => ProfileSameOutside v a.1 b.1)) η y :=
        absoluteHom_updatePath_to_lower η y hym
      exact Relation.ReflTransGen.head ⟨v, hout⟩ hpath
    · push Not at hiso
      obtain ⟨w, hw⟩ := hiso
      have hpar : x.1.1 v ≡ y.1.1 v [ZMOD 2] :=
        (planarHeight_modEq_two_of_adj x.1.2.1 y.1.2.1 hw).2
      have hvge2 : x.1.1 v - 2 ≥ y.1.1 v := by
        change x.1.1 v % 2 = y.1.1 v % 2 at hpar
        omega
      have hv2 : 2 ≤ x.1.1 v := by
        have hn : 0 ≤ y.1.1 v := y.1.2.2 v
        omega
      let z : ℤ := x.1.1 v - 2
      have hzn : 0 ≤ z := by dsimp [z]; omega
      have hz : ∀ u : D, (planarGraph D).Adj u v → |z - x.1.1 u| = 1 := by
        intro u hu
        rw [hnbr u hu]
        norm_num [z]
      have hze : EvenVertex v.1 → Even z := by
        intro hv
        rcases x.1.2.1.2 v hv with ⟨a, ha⟩
        exact ⟨a - 1, by dsimp [z]; rw [ha]; ring⟩
      let mid : PlanarProfile D := setPlanarCentre x.1 v z hz hzn hze
      have hmself : mid.1 v = z := by simp [mid]
      have hmoff : ∀ u : D, u ≠ v → mid.1 u = x.1.1 u := by
        intro u hu
        exact setPlanarCentre_off x.1 v z hz hzn hze hu
      have hym : ∀ u, y.1.1 u ≤ mid.1 u := by
        intro u
        by_cases hu : u = v
        · subst u
          rw [hmself]
          exact hvge2
        · rw [hmoff u hu]
          exact hle u
      have hmx : ∀ u, mid.1 u ≤ x.1.1 u := by
        intro u
        by_cases hu : u = v
        · subst u
          rw [hmself]
          dsimp [z]
          omega
        · rw [hmoff u hu]
      let η : AbsoluteHom C := ⟨mid, absoluteCondition_of_between C y.2 x.2 hym hmx⟩
      have hout : ProfileSameOutside v x.1 η.1 := by
        intro u hu
        exact (hmoff u hu).symm
      have hpath : Relation.ReflTransGen (TorusLimit.PositiveFiniteLaw.UpdateEdge
          (fun v (a b : AbsoluteHom C) => ProfileSameOutside v a.1 b.1)) η y :=
        absoluteHom_updatePath_to_lower η y hym
      exact Relation.ReflTransGen.head ⟨v, hout⟩ hpath
termination_by planarProfileGap x.1 y.1
decreasing_by
  all_goals
    apply Finset.sum_lt_sum
    · intro u _
      apply Int.toNat_le_toNat
      · exact sub_le_sub_right (hmx u) _
    · refine ⟨v, Finset.mem_univ _, ?_⟩
      apply (Int.toNat_lt_toNat (show 0 < x.1.1 v - y.1.1 v by omega)).2
      rw [hmself]
      dsimp [mid, z] <;> omega

/-- The actual supported one-coordinate update graph is connected through the
pointwise minimum of two compatible profiles. -/
theorem absoluteHom_updateConnected {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) :
    TorusLimit.PositiveFiniteLaw.UpdateConnected
      (fun v (a b : AbsoluteHom C) => ProfileSameOutside v a.1 b.1) := by
  intro x y
  let m : AbsoluteHom C := x ⊓ y
  have hmx : ∀ v, m.1.1 v ≤ x.1.1 v := fun v => min_le_left _ _
  have hmy : ∀ v, m.1.1 v ≤ y.1.1 v := fun v => min_le_right _ _
  exact (absoluteHom_updatePath_to_lower x m hmx).trans
    (absolute_updatePath_reverse (absoluteHom_updatePath_to_lower y m hmy))

/-- Embed an actual compatible profile in the first cross-law support. -/
def absoluteHomToCrossLeft {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Finite (AbsoluteHom C)] [Finite (AbsoluteHom C')]
    (x : AbsoluteHom C) : TorusLimit.SupportedFiniteLaw.State (crossLeftLaw C C') :=
  ⟨⟨x.1, Or.inl x.2⟩, x.2⟩

/-- Embed an actual compatible profile in the second cross-law support. -/
def absoluteHomToCrossRight {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Finite (AbsoluteHom C)] [Finite (AbsoluteHom C')]
    (x : AbsoluteHom C') : TorusLimit.SupportedFiniteLaw.State (crossRightLaw C C') :=
  ⟨⟨x.1, Or.inr x.2⟩, x.2⟩

lemma absoluteHom_updatePath_map_left {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Finite (AbsoluteHom C)] [Finite (AbsoluteHom C')]
    {x y : AbsoluteHom C}
    (h : Relation.ReflTransGen (TorusLimit.PositiveFiniteLaw.UpdateEdge
      (fun v (a b : AbsoluteHom C) => ProfileSameOutside v a.1 b.1)) x y) :
    Relation.ReflTransGen (TorusLimit.PositiveFiniteLaw.UpdateEdge
      (fun v (a b : TorusLimit.SupportedFiniteLaw.State (crossLeftLaw C C')) =>
        SameOutside v a.1 b.1))
      (absoluteHomToCrossLeft C C' x) (absoluteHomToCrossLeft C C' y) := by
  induction h with
  | refl => exact .refl
  | @tail a b hxa hab ih =>
    apply Relation.ReflTransGen.tail ih
    rcases hab with ⟨v, hv⟩
    exact ⟨v, hv⟩

lemma absoluteHom_updatePath_map_right {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Finite (AbsoluteHom C)] [Finite (AbsoluteHom C')]
    {x y : AbsoluteHom C'}
    (h : Relation.ReflTransGen (TorusLimit.PositiveFiniteLaw.UpdateEdge
      (fun v (a b : AbsoluteHom C') => ProfileSameOutside v a.1 b.1)) x y) :
    Relation.ReflTransGen (TorusLimit.PositiveFiniteLaw.UpdateEdge
      (fun v (a b : TorusLimit.SupportedFiniteLaw.State (crossRightLaw C C')) =>
        SameOutside v a.1 b.1))
      (absoluteHomToCrossRight C C' x) (absoluteHomToCrossRight C C' y) := by
  induction h with
  | refl => exact .refl
  | @tail a b hxa hab ih =>
    apply Relation.ReflTransGen.tail ih
    rcases hab with ⟨v, hv⟩
    exact ⟨v, hv⟩

/-- Static update connectivity on actual supported states of a cross-law. -/
theorem crossLeft_updateConnected {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Finite (AbsoluteHom C)] [Finite (AbsoluteHom C')] :
    TorusLimit.PositiveFiniteLaw.UpdateConnected
      (fun v (a b : TorusLimit.SupportedFiniteLaw.State (crossLeftLaw C C')) =>
        SameOutside v a.1 b.1) := by
  intro x y
  let xA : AbsoluteHom C := ⟨x.1.1, x.2⟩
  let yA : AbsoluteHom C := ⟨y.1.1, y.2⟩
  have h := absoluteHom_updatePath_map_left C C' (absoluteHom_updateConnected C xA yA)
  exact h

/-- Static update connectivity on actual supported states of the second law. -/
theorem crossRight_updateConnected {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Finite (AbsoluteHom C)] [Finite (AbsoluteHom C')] :
    TorusLimit.PositiveFiniteLaw.UpdateConnected
      (fun v (a b : TorusLimit.SupportedFiniteLaw.State (crossRightLaw C C')) =>
        SameOutside v a.1 b.1) := by
  intro x y
  let xA : AbsoluteHom C' := ⟨x.1.1, x.2⟩
  let yA : AbsoluteHom C' := ⟨y.1.1, y.2⟩
  have h := absoluteHom_updatePath_map_right C C' (absoluteHom_updateConnected C' xA yA)
  exact h

/-- Componentwise minimum of an actual nonempty adapted support. -/
noncomputable def absoluteHomMinimum {D : Set Lattice} [Fintype D] (C : PlanarBoundaryData D)
    [Admissible C] : AbsoluteHom C := by
  letI : Nonempty (AbsoluteHom C) := absoluteNonemptyOfAdmissible C
  exact Finset.inf' Finset.univ Finset.univ_nonempty id

/-- Componentwise maximum of an actual nonempty adapted support. -/
noncomputable def absoluteHomMaximum {D : Set Lattice} [Fintype D] (C : PlanarBoundaryData D)
    [Admissible C] : AbsoluteHom C := by
  letI : Nonempty (AbsoluteHom C) := absoluteNonemptyOfAdmissible C
  exact Finset.sup' Finset.univ Finset.univ_nonempty id

lemma absoluteHomMinimum_le {D : Set Lattice} [Fintype D] (C : PlanarBoundaryData D)
    [Admissible C] (x : AbsoluteHom C) : absoluteHomMinimum C ≤ x := by
  exact Finset.inf'_le id (Finset.mem_univ x)

lemma absoluteHom_le_maximum {D : Set Lattice} [Fintype D] (C : PlanarBoundaryData D)
    [Admissible C] (x : AbsoluteHom C) : x ≤ absoluteHomMaximum C := by
  exact Finset.le_sup' id (Finset.mem_univ x)

/-- The source minimum lies below the target maximum. -/
theorem absoluteHomMinimum_le_maximum {D : Set Lattice} [Fintype D]
    {C C' : PlanarBoundaryData D} [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') :
    (absoluteHomMinimum C).1 ≤ (absoluteHomMaximum C').1 := by
  have hjoin : AbsoluteCondition C'
      ((absoluteHomMinimum C).1 ⊔ (absoluteHomMaximum C').1) :=
    (absolute_condition_inf_sup hCC' (absoluteHomMinimum C).2
      (absoluteHomMaximum C').2).2
  let z : AbsoluteHom C' := ⟨(absoluteHomMinimum C).1 ⊔ (absoluteHomMaximum C').1, hjoin⟩
  calc
    (absoluteHomMinimum C).1 ≤ (absoluteHomMinimum C).1 ⊔ (absoluteHomMaximum C').1 :=
      le_sup_left
    _ = z.1 := rfl
    _ ≤ (absoluteHomMaximum C').1 := absoluteHom_le_maximum C' z

/-- Pointwise convergence of the actual supported first marginal under the
periodic round-robin schedule. -/
theorem crossLeft_pointMass_tendsto {D : Set Lattice} [Fintype D] [Nonempty D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (x : TorusLimit.SupportedFiniteLaw.State (crossLeftLaw C C'))
    (z : CrossProfiles C C') :
    Filter.Tendsto (fun n => TorusLimit.PositiveFiniteLaw.iterateUpdates
      (crossLeftLaw C C').weight (fun v => SameOutside v)
      (TorusLimit.PositiveFiniteLaw.finiteRoundRobin D)
      (TorusLimit.PositiveFiniteLaw.pointMass x.1) n z)
      Filter.atTop (𝓝 ((crossLeftLaw C C').weight z /
        ∑ w, (crossLeftLaw C C').weight w)) := by
  letI : Nonempty (TorusLimit.SupportedFiniteLaw.State (crossLeftLaw C C')) := ⟨x⟩
  letI : Finite (AbsoluteHom C) := absoluteFiniteOfAdmissible C
  letI : Finite (AbsoluteHom C') := absoluteFiniteOfAdmissible C'
  letI : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  letI : Fintype (AbsoluteHom C') := Fintype.ofFinite _
  letI : Finite (CrossProfiles C C') := crossProfilesFinite C C'
  letI : Fintype (CrossProfiles C C') := Fintype.ofFinite _
  let μ := crossLeftLaw C C'
  have h := TorusLimit.SupportedFiniteLaw.tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_updateConnected
    μ (fun v => SameOutside v) (SameOutside.refl)
    (fun _ {_ _} h => SameOutside.symm h) (fun _ {_ _ _} h₁ h₂ => SameOutside.trans h₁ h₂)
    (TorusLimit.PositiveFiniteLaw.finiteRoundRobin_card_pos D)
    (TorusLimit.PositiveFiniteLaw.finiteRoundRobin_period)
    (TorusLimit.PositiveFiniteLaw.finiteRoundRobin_cofinal)
    (crossLeft_updateConnected C C') x (fun w => if z = w then (1 : ℝ) else 0)
  simpa using h

/-- Pointwise convergence of the actual supported second marginal. -/
theorem crossRight_pointMass_tendsto {D : Set Lattice} [Fintype D] [Nonempty D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (x : TorusLimit.SupportedFiniteLaw.State (crossRightLaw C C'))
    (z : CrossProfiles C C') :
    Filter.Tendsto (fun n => TorusLimit.PositiveFiniteLaw.iterateUpdates
      (crossRightLaw C C').weight (fun v => SameOutside v)
      (TorusLimit.PositiveFiniteLaw.finiteRoundRobin D)
      (TorusLimit.PositiveFiniteLaw.pointMass x.1) n z)
      Filter.atTop (𝓝 ((crossRightLaw C C').weight z /
        ∑ w, (crossRightLaw C C').weight w)) := by
  letI : Nonempty (TorusLimit.SupportedFiniteLaw.State (crossRightLaw C C')) := ⟨x⟩
  letI : Finite (AbsoluteHom C) := absoluteFiniteOfAdmissible C
  letI : Finite (AbsoluteHom C') := absoluteFiniteOfAdmissible C'
  letI : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  letI : Fintype (AbsoluteHom C') := Fintype.ofFinite _
  letI : Finite (CrossProfiles C C') := crossProfilesFinite C C'
  letI : Fintype (CrossProfiles C C') := Fintype.ofFinite _
  let ν := crossRightLaw C C'
  have h := TorusLimit.SupportedFiniteLaw.tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_updateConnected
    ν (fun v => SameOutside v) (SameOutside.refl)
    (fun _ {_ _} h => SameOutside.symm h) (fun _ {_ _ _} h₁ h₂ => SameOutside.trans h₁ h₂)
    (TorusLimit.PositiveFiniteLaw.finiteRoundRobin_card_pos D)
    (TorusLimit.PositiveFiniteLaw.finiteRoundRobin_period)
    (TorusLimit.PositiveFiniteLaw.finiteRoundRobin_cofinal)
    (crossRight_updateConnected C C') x (fun w => if z = w then (1 : ℝ) else 0)
  simpa using h

noncomputable instance crossLeftNonempty {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C'] :
    Nonempty (TorusLimit.SupportedFiniteLaw.State (crossLeftLaw C C')) :=
  ⟨absoluteHomToCrossLeft C C' (absoluteHomMinimum C)⟩

noncomputable instance crossRightNonempty {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C'] :
    Nonempty (TorusLimit.SupportedFiniteLaw.State (crossRightLaw C C')) :=
  ⟨absoluteHomToCrossRight C C' (absoluteHomMaximum C')⟩


/-- Existence of a genuine normalized ordered coupling of the two actual
absolute profile laws on a nonempty finite planar domain. -/
theorem nonempty_planarAbsoluteNormalizedOrderedCoupling {D : Set Lattice}
    [Fintype D] [Nonempty D] (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (hCC' : BoundaryOrder C C') :
    Nonempty (TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling
      (crossLeftLaw C C') (crossRightLaw C C')) := by
  letI : Finite (AbsoluteHom C) := absoluteFiniteOfAdmissible C
  letI : Finite (AbsoluteHom C') := absoluteFiniteOfAdmissible C'
  letI : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  letI : Fintype (AbsoluteHom C') := Fintype.ofFinite _
  letI : Finite (CrossProfiles C C') := crossProfilesFinite C C'
  letI : Fintype (CrossProfiles C C') := Fintype.ofFinite _
  let μ := crossLeftLaw C C'
  let ν := crossRightLaw C C'
  let x : TorusLimit.SupportedFiniteLaw.State μ :=
    absoluteHomToCrossLeft C C' (absoluteHomMinimum C)
  let y : TorusLimit.SupportedFiniteLaw.State ν :=
    absoluteHomToCrossRight C C' (absoluteHomMaximum C')
  letI : Nonempty (TorusLimit.SupportedFiniteLaw.State μ) := ⟨x⟩
  letI : Nonempty (TorusLimit.SupportedFiniteLaw.State ν) := ⟨y⟩
  have hxy : x.1 ≤ y.1 := absoluteHomMinimum_le_maximum hCC'
  have hlocal : ∀ v : D, ∀ p : CrossProfiles C C' × CrossProfiles C C',
      TorusLimit.SupportedFiniteLaw.SupportedPair μ ν p → p.1 ≤ p.2 →
      TorusLimit.LocalOrderedFiberCoupling μ.weight ν.weight
        (SameOutside v) (SameOutside v) p.1 p.2 := by
    intro v p hp hst
    exact planarAbsoluteLocalOrderedCoupling C C' hCC' v p.1 p.2 hp.1 hp.2 hst
  exact TorusLimit.RaySpinkaM2.exists_normalizedOrderedCoupling_of_coupledRun
    μ ν (fun v => SameOutside v) (SameOutside.refl) hlocal
    (TorusLimit.PositiveFiniteLaw.finiteRoundRobin D) x y hxy
    (crossLeft_pointMass_tendsto C C' x)
    (crossRight_pointMass_tendsto C C' y)

/-- A chosen normalized ordered PMF with the two exact raw margins and
ordered support on a nonempty finite planar domain. -/
noncomputable def planarAbsoluteNormalizedOrderedCoupling {D : Set Lattice}
    [Fintype D] [Nonempty D] (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (hCC' : BoundaryOrder C C') :
    TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling
      (crossLeftLaw C C') (crossRightLaw C C') :=
  Classical.choice (nonempty_planarAbsoluteNormalizedOrderedCoupling C C' hCC')

/-- The corresponding product probability mass function. -/
noncomputable def planarAbsoluteNormalizedOrderedPMF {D : Set Lattice}
    [Fintype D] [Nonempty D] (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (hCC' : BoundaryOrder C C') : PMF
      (CrossProfiles C C' × CrossProfiles C C') :=
  (planarAbsoluteNormalizedOrderedCoupling C C' hCC').toPMF

/-- First raw marginal of the chosen product PMF. -/
theorem planarAbsoluteNormalizedOrderedPMF_map_fst {D : Set Lattice}
    [Fintype D] [Nonempty D] (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (hCC' : BoundaryOrder C C') :
    (planarAbsoluteNormalizedOrderedPMF C C' hCC').map Prod.fst =
      TorusLimit.RaySpinkaM2.normalizedSupportedPMF (crossLeftLaw C C') := by
  let μ := crossLeftLaw C C'
  let x : TorusLimit.SupportedFiniteLaw.State μ :=
    absoluteHomToCrossLeft C C' (absoluteHomMinimum C)
  letI : Nonempty (TorusLimit.SupportedFiniteLaw.State μ) := ⟨x⟩
  exact (planarAbsoluteNormalizedOrderedCoupling C C' hCC').map_fst

/-- Second raw marginal of the chosen product PMF. -/
theorem planarAbsoluteNormalizedOrderedPMF_map_snd {D : Set Lattice}
    [Fintype D] [Nonempty D] (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (hCC' : BoundaryOrder C C') :
    (planarAbsoluteNormalizedOrderedPMF C C' hCC').map Prod.snd =
      TorusLimit.RaySpinkaM2.normalizedSupportedPMF (crossRightLaw C C') := by
  let ν := crossRightLaw C C'
  let y : TorusLimit.SupportedFiniteLaw.State ν :=
    absoluteHomToCrossRight C C' (absoluteHomMaximum C')
  letI : Nonempty (TorusLimit.SupportedFiniteLaw.State ν) := ⟨y⟩
  exact (planarAbsoluteNormalizedOrderedCoupling C C' hCC').map_snd

/-- Every positive-mass pair is ordered. -/
theorem planarAbsoluteNormalizedOrderedPMF_ordered {D : Set Lattice}
    [Fintype D] [Nonempty D] (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] (hCC' : BoundaryOrder C C')
    {p : CrossProfiles C C' × CrossProfiles C C'}
    (hp : p ∈ (planarAbsoluteNormalizedOrderedPMF C C' hCC').support) :
    p.1 ≤ p.2 :=
  (planarAbsoluteNormalizedOrderedCoupling C C' hCC').ordered_of_mem_support hp


private lemma supported_normalized_subsingleton {Ω : Type*} [Fintype Ω]
    [Subsingleton Ω] (μ : TorusLimit.SupportedFiniteLaw Ω)
    (x : TorusLimit.SupportedFiniteLaw.State μ) (z : Ω) :
    μ.weight z / ∑ w, μ.weight w = if z = x.1 then 1 else 0 := by
  letI : Unique Ω := uniqueOfSubsingleton x.1
  have hpos : 0 < μ.weight x.1 := μ.weight_pos x.1 x.2
  have hsum : (∑ w, μ.weight w) = μ.weight x.1 := by
    rw [Fintype.sum_unique]
    rfl
  have hz : z = x.1 := Subsingleton.elim _ _
  rw [hz, hsum]
  simp [div_self (ne_of_gt hpos)]

/-- Genuine normalized ordered coupling on an empty planar vertex set. -/
noncomputable def empty_planarAbsoluteNormalizedOrderedCoupling {D : Set Lattice}
    [Fintype D] [IsEmpty D] (C C' : PlanarBoundaryData D)
    [Admissible C] [Admissible C'] :
    TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling
      (crossLeftLaw C C') (crossRightLaw C C') := by
  letI : Finite (AbsoluteHom C) := absoluteFiniteOfAdmissible C
  letI : Finite (AbsoluteHom C') := absoluteFiniteOfAdmissible C'
  letI : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  letI : Fintype (AbsoluteHom C') := Fintype.ofFinite _
  letI : Finite (CrossProfiles C C') := crossProfilesFinite C C'
  letI : Fintype (CrossProfiles C C') := Fintype.ofFinite _
  letI : Subsingleton (CrossProfiles C C') := ⟨fun x y => by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    exact (IsEmpty.false v).elim⟩
  let μ := crossLeftLaw C C'
  let ν := crossRightLaw C C'
  let x : TorusLimit.SupportedFiniteLaw.State μ :=
    absoluteHomToCrossLeft C C' (absoluteHomMinimum C)
  let y : TorusLimit.SupportedFiniteLaw.State ν :=
    absoluteHomToCrossRight C C' (absoluteHomMaximum C')
  let δ : CrossProfiles C C' → CrossProfiles C C' → ℝ :=
    fun a z => if z = a then 1 else 0
  letI : Unique (CrossProfiles C C') := uniqueOfSubsingleton x.1
  letI : Unique (CrossProfiles C C' × CrossProfiles C C') :=
    uniqueOfSubsingleton (x.1, y.1)
  exact {
    weight := fun p => δ x.1 p.1 * δ y.1 p.2
    nonneg := by
      intro p
      dsimp [δ]
      split_ifs <;> norm_num
    sum_weight := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ a : CrossProfiles C C', δ x.1 a := by
          apply Finset.sum_congr rfl
          intro a _
          calc
            _ = δ x.1 a * ∑ b : CrossProfiles C C', δ y.1 b := by
              rw [Finset.mul_sum]
            _ = δ x.1 a * δ y.1 (default : CrossProfiles C C') :=
              congrArg (fun r : ℝ => δ x.1 a * r)
                (Fintype.sum_unique (fun b : CrossProfiles C C' => δ y.1 b))
            _ = δ x.1 a := by
              rw [show (default : CrossProfiles C C') = y.1 from Subsingleton.elim _ _]
              simp [δ]
        _ = 1 := by
          rw [Fintype.sum_unique]
          rw [show (default : CrossProfiles C C') = x.1 from Subsingleton.elim _ _]
          norm_num [δ]
    fst_margin := by
      intro a
      calc
        _ = δ x.1 a * ∑ b : CrossProfiles C C', δ y.1 b := by
          rw [Finset.mul_sum]
        _ = δ x.1 a := by
          calc
            _ = δ x.1 a * δ y.1 (default : CrossProfiles C C') :=
              congrArg (fun r : ℝ => δ x.1 a * r) (Fintype.sum_unique (fun b : CrossProfiles C C' => δ y.1 b))
            _ = δ x.1 a := by
              have hy : (default : CrossProfiles C C') = y.1 := Subsingleton.elim _ _
              rw [hy]
              simp [δ]
        _ = _ := by
          change (if a = x.1 then 1 else 0) = _
          convert (supported_normalized_subsingleton μ x a).symm using 1 <;> congr
    snd_margin := by
      intro b
      calc
        _ = (∑ a : CrossProfiles C C', δ x.1 a) * δ y.1 b := by
          rw [Finset.sum_mul]
        _ = δ y.1 b := by
          calc
            _ = δ x.1 (default : CrossProfiles C C') * δ y.1 b :=
              congrArg (fun r : ℝ => r * δ y.1 b) (Fintype.sum_unique (fun a : CrossProfiles C C' => δ x.1 a))
            _ = δ y.1 b := by
              have hx : (default : CrossProfiles C C') = x.1 := Subsingleton.elim _ _
              rw [hx]
              simp [δ]
        _ = _ := by
          change (if b = y.1 then 1 else 0) = _
          convert (supported_normalized_subsingleton ν y b).symm using 1 <;> congr
    ordered := by
      intro p hp
      rw [Subsingleton.elim p.1 p.2]
  }

/-- A genuine ordered coupling for both nonempty and empty finite planar
vertex sets. -/
noncomputable def planarAbsoluteOrderedCoupling {D : Set Lattice}
    [Fintype D] (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') :
    TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling
      (crossLeftLaw C C') (crossRightLaw C C') := by
  classical
  by_cases hD : Nonempty D
  · letI : Nonempty D := hD
    exact planarAbsoluteNormalizedOrderedCoupling C C' hCC'
  · letI : IsEmpty D := not_nonempty_iff.mp hD
    exact empty_planarAbsoluteNormalizedOrderedCoupling C C'

/-- The normalized ordered product PMF for arbitrary finite planar `D`. -/
noncomputable def planarAbsoluteOrderedPMF {D : Set Lattice}
    [Fintype D] (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') : PMF (CrossProfiles C C' × CrossProfiles C C') :=
  (planarAbsoluteOrderedCoupling C C' hCC').toPMF

/-- Exact first raw marginal without a nonemptiness assumption on `D`. -/
theorem planarAbsoluteOrderedPMF_map_fst {D : Set Lattice}
    [Fintype D] (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') :
    (planarAbsoluteOrderedPMF C C' hCC').map Prod.fst =
      TorusLimit.RaySpinkaM2.normalizedSupportedPMF (crossLeftLaw C C') := by
  exact (planarAbsoluteOrderedCoupling C C' hCC').map_fst

/-- Exact second raw marginal without a nonemptiness assumption on `D`. -/
theorem planarAbsoluteOrderedPMF_map_snd {D : Set Lattice}
    [Fintype D] (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') :
    (planarAbsoluteOrderedPMF C C' hCC').map Prod.snd =
      TorusLimit.RaySpinkaM2.normalizedSupportedPMF (crossRightLaw C C') := by
  exact (planarAbsoluteOrderedCoupling C C' hCC').map_snd

/-- Ordered support without a nonemptiness assumption on `D`. -/
theorem planarAbsoluteOrderedPMF_ordered {D : Set Lattice}
    [Fintype D] (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') {p : CrossProfiles C C' × CrossProfiles C C'}
    (hp : p ∈ (planarAbsoluteOrderedPMF C C' hCC').support) : p.1 ≤ p.2 := by
  exact (planarAbsoluteOrderedCoupling C C' hCC').ordered_of_mem_support hp

end
end
end
end SquareIce.RaySpinkaPlanarFKG
