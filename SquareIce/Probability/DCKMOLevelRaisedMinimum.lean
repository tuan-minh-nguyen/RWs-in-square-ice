import SquareIce.Probability.DCKMOBoundaryPushing

set_option warningAsError true

/-!
# The level-raised least extension in DCKMO Proposition 2.6

For an exact nonnegative boundary `ξ ≥ m`, the source's least height bounded
below by `m - 1` is constructed as the join of the ordinary least extension
and the parity-correct height taking the two values `m - 1` and `m`.  This
module proves that formula on the actual finite planar square-ice fibre,
including admissibility, the lower bound, exact boundary values and unique
leastness.

No probability estimate, spatial Markov property, or restricted absolute
fibre identity is asserted here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.RaySpinka.SignedCrossingSign

noncomputable section

local instance levelRaisedPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Above a positive absolute level, a sufficiently small height step cannot
change the sign of a face. -/
lemma positive_iff_positive_of_step {V : Type*} {h : V → ℤ} {m : ℤ}
    {u v : V} (_hm : 0 < m) (hu : m ≤ |h u|) (hv : m ≤ |h v|)
    (hstep : |h u - h v| < 2 * m) :
    (m ≤ h u ↔ m ≤ h v) := by
  have hstep' := abs_lt.mp hstep
  rcases abs_cases (h u) with ⟨hu', hu0⟩ | ⟨hu', hu0⟩ <;>
    rcases abs_cases (h v) with ⟨hv', hv0⟩ | ⟨hv', hv0⟩ <;>
    rw [hu'] at hu <;> rw [hv'] at hv <;>
    constructor <;> intro h <;> omega

/-- Positivity propagates from the head along an entire absolute-level path.
The quantified target vertex allows the same equivalence to propagate from an
arbitrary contact later in the path. -/
lemma positive_head_iff_of_isChain {V : Type*} {r : V → V → Prop}
    {h : V → ℤ} {m : ℤ} (hm : 0 < m)
    (hstep : ∀ {u v}, r u v → |h u - h v| < 2 * m) :
    ∀ {a : V} {l : List V}, (a :: l).IsChain r →
      (∀ z ∈ a :: l, m ≤ |h z|) →
      ∀ z ∈ a :: l, (m ≤ h a ↔ m ≤ h z) := by
  intro a l
  induction l generalizing a with
  | nil =>
      intro _ _ z hz
      simp only [List.mem_singleton] at hz
      subst z
      exact Iff.rfl
  | cons b l ih =>
      intro hchain habs z hz
      have hab : r a b := (List.isChain_cons_cons.mp hchain).1
      have hhead : (m ≤ h a ↔ m ≤ h b) :=
        positive_iff_positive_of_step hm (habs a (by simp)) (habs b (by simp))
          (hstep hab)
      have htail := ih (List.isChain_cons_cons.mp hchain).2
        (fun w hw => habs w (by simp [hw]))
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Iff.rfl
      · exact hhead.trans (htail z (by simp [hz]))

/-- An absolute-level path with one positive vertex is a positive path. -/
lemma isCrossingPath_pos_of_abs_of_mem {V : Type*}
    {S A B : Set V} {r : V → V → Prop} {h : V → ℤ} {m : ℤ} {γ : List V}
    (hm : 0 < m) (hstep : ∀ {u v}, r u v → |h u - h v| < 2 * m)
    (hγ : IsCrossingPath S A B r (fun z => m ≤ |h z|) γ)
    (b : V) (hb : b ∈ γ) (hbpos : m ≤ h b) :
    IsCrossingPath S A B r (fun z => m ≤ h z) γ := by
  obtain ⟨hne, hhead, hlast, hmem, hchain⟩ := hγ
  cases γ with
  | nil => exact (hne rfl).elim
  | cons a l =>
      have habs : ∀ z ∈ a :: l, m ≤ |h z| := fun z hz => (hmem z hz).2
      have hiff : ∀ z ∈ a :: l, (m ≤ h a ↔ m ≤ h z) :=
        positive_head_iff_of_isChain (r := r) (h := h) (a := a) (l := l)
          hm hstep hchain habs
      have hapos : m ≤ h a := (hiff b hb).mpr hbpos
      refine ⟨hne, hhead, hlast, fun z hz => ⟨(hmem z hz).1, ?_⟩, hchain⟩
      exact (hiff z hz).mp hapos

/-- The least integer at least `a` having the parity required at a face:
`a` if the face parity agrees with `a`, and `a + 1` otherwise. -/
def levelFloorValue {D : Set Lattice} (a : ℤ) (v : D) : ℤ :=
  if EvenVertex v.1 then
    if Even a then a else a + 1
  else
    if Even a then a + 1 else a

lemma levelFloorValue_mem {D : Set Lattice} (a : ℤ) (v : D) :
    levelFloorValue a v = a ∨ levelFloorValue a v = a + 1 := by
  by_cases hv : EvenVertex v.1 <;> by_cases ha : Even a <;>
    simp [levelFloorValue, hv, ha]

lemma le_levelFloorValue {D : Set Lattice} (a : ℤ) (v : D) :
    a ≤ levelFloorValue a v := by
  rcases levelFloorValue_mem a v with h | h <;> omega

lemma levelFloorValue_le_add_one {D : Set Lattice} (a : ℤ) (v : D) :
    levelFloorValue a v ≤ a + 1 := by
  rcases levelFloorValue_mem a v with h | h <;> omega

lemma even_levelFloorValue {D : Set Lattice} (a : ℤ) (v : D)
    (hv : EvenVertex v.1) : Even (levelFloorValue a v) := by
  by_cases ha : Even a
  · simp [levelFloorValue, hv, ha]
  · simpa [levelFloorValue, hv, ha] using (Int.even_add_one.mpr ha)

lemma levelFloorValue_mono {D : Set Lattice} {a b : ℤ} (hab : a ≤ b) (v : D) :
    levelFloorValue a v ≤ levelFloorValue b v := by
  by_cases heq : a = b
  · subst b
    exact le_rfl
  · have hab' : a + 1 ≤ b := by omega
    exact (levelFloorValue_le_add_one a v).trans
      (hab'.trans (le_levelFloorValue b v))

/-- DCKMO's two-valued height `h_a`, taking values `a` and `a + 1` with the
parity dictated by the square-lattice face colouring. -/
def levelFloor {D : Set Lattice} (a : ℤ) : PlanarHeight D where
  val := levelFloorValue a
  property := by
    constructor
    · intro u v huv
      have hpar : EvenVertex u.1 ↔ ¬ EvenVertex v.1 :=
        evenVertex_iff_not_of_adjacent huv
      by_cases hu : EvenVertex u.1
      · have hv : ¬ EvenVertex v.1 := hpar.mp hu
        by_cases ha : Even a <;>
          simp [levelFloorValue, hu, hv, ha]
      · have hv : EvenVertex v.1 := by
          by_contra hv
          exact hu (hpar.mpr hv)
        by_cases ha : Even a <;>
          simp [levelFloorValue, hu, hv, ha]
    · intro v hv
      exact even_levelFloorValue a v hv

@[simp] lemma levelFloor_apply {D : Set Lattice} (a : ℤ) (v : D) :
    (levelFloor a).1 v = levelFloorValue a v := rfl

lemma le_levelFloor {D : Set Lattice} (a : ℤ) (v : D) :
    a ≤ (levelFloor (D := D) a).1 v :=
  le_levelFloorValue a v

lemma levelFloor_le_add_one {D : Set Lattice} (a : ℤ) (v : D) :
    (levelFloor (D := D) a).1 v ≤ a + 1 :=
  levelFloorValue_le_add_one a v

lemma levelFloor_mono {D : Set Lattice} {a b : ℤ} (hab : a ≤ b) :
    levelFloor (D := D) a ≤ levelFloor b := by
  intro v
  exact levelFloorValue_mono hab v

/-- On the source domains, the two-valued floor is below every source height
satisfying the corresponding numerical lower bound.  Odd-face parity is
essential here; without it the assertion fails on an isolated odd face. -/
lemma levelFloor_le_of_lower {D : Set Lattice}
    (hD : OddParityPropagating D) (h : PlanarHeight D) (a : ℤ)
    (ha : ∀ v, a ≤ h.1 v) : levelFloor (D := D) a ≤ h := by
  intro v
  change levelFloorValue a v ≤ h.1 v
  by_cases hv : EvenVertex v.1
  · have hz : Even (h.1 v) := h.2.2 v hv
    by_cases ha' : Even a
    · simpa only [levelFloorValue, if_pos hv, if_pos ha'] using ha v
    · have hne : h.1 v ≠ a := by
        intro heq
        exact ha' (heq ▸ hz)
      simp only [levelFloorValue, if_pos hv, if_neg ha']
      have hle := ha v
      omega
  · have hz : Odd (h.1 v) := odd_height_value_of_oddParityPropagating hD h v hv
    by_cases ha' : Even a
    · have hne : h.1 v ≠ a := by
        intro heq
        exact (Int.not_odd_iff_even.mpr ha') (heq ▸ hz)
      simp only [levelFloorValue, if_neg hv, if_pos ha']
      have hle := ha v
      omega
    · simpa only [levelFloorValue, if_neg hv, if_neg ha'] using ha v

namespace NonnegativeExactBoundary

variable {D : Set Lattice} (X : NonnegativeExactBoundary D)

/-- The source's least signed extension raised above `m - 1`, explicitly
`underline h ∨ h_(m-1)`.  The boundary headroom `ξ ≥ m` ensures that the join
does not alter any prescribed value. -/
noncomputable def levelRaisedMinimum [Fintype D] [Admissible X.data]
    (m : ℤ) (hm : ∀ v ∈ X.B, m ≤ X.ξ v) : SignedHom X.data where
  val := (signedHomMinimum X.data).1 ⊔ levelFloor (m - 1)
  property := by
    apply (X.signedCondition_data_iff _).mpr
    intro v hv
    change max ((signedHomMinimum X.data).1.1 v) (levelFloorValue (m - 1) v) = X.ξ v
    rw [signedHomMinimum_exact_boundary X v hv]
    apply max_eq_left
    exact (levelFloorValue_le_add_one (m - 1) v).trans (by
      have := hm v hv
      omega)

@[simp] lemma levelRaisedMinimum_apply [Fintype D] [Admissible X.data]
    (m : ℤ) (hm : ∀ v ∈ X.B, m ≤ X.ξ v) (v : D) :
    (levelRaisedMinimum X m hm).1.1 v =
      max ((signedHomMinimum X.data).1.1 v) (levelFloorValue (m - 1) v) := rfl

lemma levelRaisedMinimum_lower [Fintype D] [Admissible X.data]
    (m : ℤ) (hm : ∀ v ∈ X.B, m ≤ X.ξ v) (v : D) :
    m - 1 ≤ (levelRaisedMinimum X m hm).1.1 v := by
  rw [levelRaisedMinimum_apply]
  exact (le_levelFloorValue (m - 1) v).trans (le_max_right _ _)

@[simp] lemma levelRaisedMinimum_exact_boundary [Fintype D] [Admissible X.data]
    (m : ℤ) (hm : ∀ v ∈ X.B, m ≤ X.ξ v) (v : D) (hv : v ∈ X.B) :
    (levelRaisedMinimum X m hm).1.1 v = X.ξ v :=
  X.signedCondition_data_iff _ |>.mp (levelRaisedMinimum X m hm).2 v hv

/-- The explicit join is below every exact signed extension satisfying the
same global lower bound. -/
lemma levelRaisedMinimum_le [Fintype D] [Admissible X.data]
    (m : ℤ) (hm : ∀ v ∈ X.B, m ≤ X.ξ v)
    (hD : OddParityPropagating D)
    (h : SignedHom X.data) (hh : ∀ v, m - 1 ≤ h.1.1 v) :
    levelRaisedMinimum X m hm ≤ h := by
  intro v
  rw [levelRaisedMinimum_apply]
  exact max_le (signedHomMinimum_apply_le X.data h v)
    (levelFloor_le_of_lower hD h.1 (m - 1) hh v)

/-- Unique-leastness, including the lower-bound obligation that distinguishes
this object from the unraised minimum. -/
theorem eq_levelRaisedMinimum_iff [Fintype D] [Admissible X.data]
    (m : ℤ) (hm : ∀ v ∈ X.B, m ≤ X.ξ v)
    (hD : OddParityPropagating D) (h : SignedHom X.data) :
    h = levelRaisedMinimum X m hm ↔
      (∀ v, m - 1 ≤ h.1.1 v) ∧
        ∀ k : SignedHom X.data, (∀ v, m - 1 ≤ k.1.1 v) → h ≤ k := by
  constructor
  · rintro rfl
    exact ⟨levelRaisedMinimum_lower X m hm, fun k hk =>
      levelRaisedMinimum_le X m hm hD k hk⟩
  · rintro ⟨hh, hleast⟩
    exact le_antisymm
      (hleast (levelRaisedMinimum X m hm) (levelRaisedMinimum_lower X m hm))
      (levelRaisedMinimum_le X m hm hD h hh)

/-- The full level-raised fibre, still on the original exact boundary law. -/
def levelRaisedSublattice (m : ℤ) : Sublattice (SignedHom X.data) where
  carrier := {h | ∀ v, m - 1 ≤ h.1.1 v}
  infClosed' := by
    intro h hh k hk v
    exact le_min (hh v) (hk v)
  supClosed' := by
    intro h hh k hk v
    exact (hh v).trans (le_max_left _ _)

/-- Actual exact-boundary heights bounded below by `m - 1`. -/
abbrev LevelRaisedHom (m : ℤ) := ↥(levelRaisedSublattice X m)

noncomputable instance levelRaisedHomDistribLattice (m : ℤ) :
    DistribLattice (LevelRaisedHom X m) :=
  inferInstanceAs (DistribLattice ↥(levelRaisedSublattice X m))

noncomputable instance levelRaisedHomFinite [Admissible X.data] (m : ℤ) :
    Finite (LevelRaisedHom X m) :=
  Finite.of_injective (fun h : LevelRaisedHom X m => h.1) (by
    intro h k hhk
    exact Subtype.ext hhk)

noncomputable instance levelRaisedHomFintype [Admissible X.data] (m : ℤ) :
    Fintype (LevelRaisedHom X m) := Fintype.ofFinite _

@[simp] lemma levelRaisedHom_sup_apply (m : ℤ)
    (h k : LevelRaisedHom X m) (v : D) :
    (h ⊔ k).1.1.1 v = max (h.1.1.1 v) (k.1.1.1 v) := rfl

@[simp] lemma levelRaisedHom_inf_apply (m : ℤ)
    (h k : LevelRaisedHom X m) (v : D) :
    (h ⊓ k).1.1.1 v = min (h.1.1.1 v) (k.1.1.1 v) := rfl

/-- The explicit minimum as an element of the raised fibre. -/
noncomputable def raisedMinimumHom [Fintype D] [Admissible X.data]
    (m : ℤ) (hm : ∀ v ∈ X.B, m ≤ X.ξ v) : LevelRaisedHom X m :=
  ⟨levelRaisedMinimum X m hm, levelRaisedMinimum_lower X m hm⟩

lemma raisedMinimumHom_le [Fintype D] [Admissible X.data]
    (m : ℤ) (hm : ∀ v ∈ X.B, m ≤ X.ξ v)
    (hD : OddParityPropagating D) (h : LevelRaisedHom X m) :
    raisedMinimumHom X m hm ≤ h := by
  intro v
  exact levelRaisedMinimum_le X m hm hD h.1 h.2 v

/-- Consequently the raised fibre is nonempty and its finite meet is exactly
the explicit join, not merely an abstractly chosen least element. -/
theorem raisedMinimumHom_eq_finite_meet [Fintype D] [Admissible X.data]
    (m : ℤ) (hm : ∀ v ∈ X.B, m ≤ X.ξ v)
    (hD : OddParityPropagating D) :
    let _ : Nonempty (LevelRaisedHom X m) := ⟨raisedMinimumHom X m hm⟩
    raisedMinimumHom X m hm =
      Finset.inf' Finset.univ Finset.univ_nonempty id := by
  let _ : Nonempty (LevelRaisedHom X m) := ⟨raisedMinimumHom X m hm⟩
  apply le_antisymm
  · exact Finset.le_inf' Finset.univ_nonempty id (fun h _ =>
      raisedMinimumHom_le X m hm hD h)
  · exact Finset.inf'_le id (Finset.mem_univ (raisedMinimumHom X m hm))

/-- In particular, every configuration in the actual level-raised fibre
pointwise dominates the constructed source minimum. -/
lemma raisedMinimumHom_apply_le [Fintype D] [Admissible X.data]
    (m : ℤ) (hm : ∀ v ∈ X.B, m ≤ X.ξ v)
    (hD : OddParityPropagating D) (h : LevelRaisedHom X m) (v : D) :
    (levelRaisedMinimum X m hm).1.1 v ≤ h.1.1.1 v :=
  raisedMinimumHom_le X m hm hD h v

/-- If every admissible path in the crossing domain touches the exact
nonnegative boundary, an absolute crossing is necessarily positive.  This is
the event-level content of the final case of DCKMO Proposition 2.6: the factor
two is not needed. -/
lemma absCrossingEvent_eq_pos_of_boundary_contact
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) (hm : 0 < m)
    (hstep : ∀ (h : SignedHom X.data) {u v}, r u v →
      |h.1.1 u - h.1.1 v| < 2 * m)
    (hcontact : ∀ γ : List D, γ ≠ [] → γ.IsChain r → (∀ z ∈ γ, z ∈ S) →
      ∃ b ∈ γ, b ∈ X.B) :
    absCrossingEvent S A B r (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m =
      posCrossingEvent S A B r (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m := by
  ext h
  simp only [absCrossingEvent, posCrossingEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
    obtain ⟨b, hbγ, hbB⟩ := hcontact γ hne hchain (fun z hz => (hmem z hz).1)
    have hbabs := (hmem b hbγ).2
    have hbval := (X.signedCondition_data_iff h.1).mp h.2 b hbB
    have hbnonneg := X.nonneg b hbB
    have hbpos : m ≤ h.1.1 b := by
      change m ≤ |h.1.1 b| at hbabs
      rw [hbval, abs_of_nonneg hbnonneg] at hbabs
      simpa only [hbval] using hbabs
    exact ⟨γ, isCrossingPath_pos_of_abs_of_mem hm (hstep h)
      ⟨hne, hhead, hlast, hmem, hchain⟩ b hbγ hbpos⟩
  · rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
    refine ⟨γ, hne, hhead, hlast, fun z hz => ⟨(hmem z hz).1, ?_⟩, hchain⟩
    exact (hmem z hz).2.trans (le_abs_self _)

/-- Probability form of boundary-contact sign selection on the actual uniform
signed law.  Equality, rather than merely a bound by twice the positive
probability, is exact. -/
theorem signedAbsCrossing_measureReal_eq_pos_of_boundary_contact
    [Fintype D] [Admissible X.data]
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) (hm : 0 < m)
    (hstep : ∀ (h : SignedHom X.data) {u v}, r u v →
      |h.1.1 u - h.1.1 v| < 2 * m)
    (hcontact : ∀ γ : List D, γ ≠ [] → γ.IsChain r → (∀ z ∈ γ, z ∈ S) →
      ∃ b ∈ γ, b ∈ X.B) :
    (planarSignedUniformMeasure X.data).real
        (absCrossingEvent S A B r (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m) =
      (planarSignedUniformMeasure X.data).real
        (posCrossingEvent S A B r (fun (h : SignedHom X.data) (v : D) => h.1.1 v) m) := by
  rw [absCrossingEvent_eq_pos_of_boundary_contact X S A B r m hm hstep hcontact]

end NonnegativeExactBoundary

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
