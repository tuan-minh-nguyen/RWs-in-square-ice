import SquareIce.Components.FiniteEnergy.GeneralNLocalFiniteEnergy

/-!
# The exact frozen residual in a square-ice plus-cylinder

The accepted local insertion theorem pairs configurations when an orbit has a
common neighbour height supplied externally as `a`. This file packages all
legal insertion centres at once and partitions an actual plus-cylinder into
legal plus/minus and frozen plus/minus configurations. The exact cardinal
identity identifies `frozenMinus.card ≤ frozenPlus.card` as the precise
missing input for the ratio-two extension inequality. No FKG or branching
theorem is asserted.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy

noncomputable section

local instance frozenResidualPropDecidable1 (p : Prop) : Decidable p := Classical.propDecidable p

/-- The neighbour height which must be the common value at every legal
insertion centre. It is defined at every centre, legal or not. -/
def centreAnchor {n : ℕ} (h : TorusHeight n) (z : Lattice) : ℤ :=
  h.1.1 (z + (1, 0))

/-- Every legal non-origin orbit insertion, without an externally supplied
common-neighbour height. -/
def LegalCenter (n : ℕ) (h : TorusHeight n) (z : Lattice) : Prop :=
  vertexMod n z ≠ vertexMod n 0 ∧
    OrbitUniformNeighbours n h z (centreAnchor h z)

lemma legalCenter_iff_exists {n : ℕ} (h : TorusHeight n) (z : Lattice) :
    LegalCenter n h z ↔ ∃ a : ℤ, OrbitFlippableAt n h z a := by
  constructor
  · intro hc
    exact ⟨centreAnchor _ _, hc⟩
  · rintro ⟨a, ha⟩
    have hstep : Adjacent z (z + (1, 0)) := Or.inl rfl
    have hval : centreAnchor h z = a := ha.2 z (z + (1, 0)) hstep rfl
    exact ⟨ha.1, hval ▸ ha.2⟩

lemma centreAnchor_ne_orbit {n : ℕ} (h : TorusHeight n) (z : Lattice) :
    vertexMod n (z + (1, 0)) ≠ vertexMod n z := by
  intro heq
  exact adjacent_not_same_orbit h (Or.inl rfl) rfl heq

lemma centreAnchor_orbitFlip {n : ℕ} (h : TorusHeight n) (z : Lattice)
    (hf : OrbitFlippableAt n h z (centreAnchor h z)) :
    centreAnchor (orbitFlip h z (centreAnchor h z)) z = centreAnchor h z := by
  unfold centreAnchor
  exact orbitFlip_apply_of_not_mem h hf (centreAnchor_ne_orbit h z)

/-- The total insertion map on the actual legal-centre carrier. Outside its
legal locus the underlying `orbitFlip` is the identity. -/
def legalFlip {n : ℕ} (h : TorusHeight n) (z : Lattice) : TorusHeight n :=
  orbitFlip h z (centreAnchor h z)

lemma legalCenter_legalFlip {n : ℕ} (h : TorusHeight n) {z : Lattice}
    (hf : LegalCenter n h z) : LegalCenter n (legalFlip h z) z := by
  have hfold : OrbitFlippableAt n h z (centreAnchor h z) := hf
  have hnew := orbitFlippableAt_orbitFlip h hfold
  have hanchor := centreAnchor_orbitFlip h z hfold
  exact ⟨hnew.1, hanchor ▸ hnew.2⟩

lemma legalFlip_legalFlip {n : ℕ} (h : TorusHeight n) {z : Lattice}
    (hf : LegalCenter n h z) : legalFlip (legalFlip h z) z = h := by
  have hfold : OrbitFlippableAt n h z (centreAnchor h z) := hf
  have hanchor := centreAnchor_orbitFlip h z hfold
  change orbitFlip (orbitFlip h z (centreAnchor h z)) z
    (centreAnchor (orbitFlip h z (centreAnchor h z)) z) = h
  rw [hanchor]
  exact orbitFlip_orbitFlip h hfold

lemma evenSpin_legalFlip {n : ℕ} (h : TorusHeight n) {z : Lattice}
    (hf : LegalCenter n h z) :
    evenSpin (legalFlip h z).1.1 z = -evenSpin h.1.1 z :=
  evenSpin_orbitFlip h hf

lemma selectedPlus_legalFlip {n : ℕ} {ι : Type*} {u : ι → Lattice}
    {s : Finset ι} {i : ι} (h : TorusHeight n)
    (hf : LegalCenter n h (u i)) (hsep : OrbitSeparated n u s i)
    {j : ι} (hj : j ∈ s) (hh : SelectedPlus u h j) :
    SelectedPlus u (legalFlip h (u i)) j :=
  selectedPlus_orbitFlip h hf hsep hj hh

lemma mem_plusSet_legalFlip {n : ℕ} [NeZero n] {ι : Type*} {u : ι → Lattice}
    {s : Finset ι} {i : ι} (h : TorusHeight n)
    (hf : LegalCenter n h (u i)) (hsep : OrbitSeparated n u s i)
    (hh : h ∈ plusSet (SelectedPlus (n := n) u) s) :
    legalFlip h (u i) ∈ plusSet (SelectedPlus (n := n) u) s := by
  apply mem_plusSet.mpr
  intro j hj
  exact selectedPlus_legalFlip h hf hsep hj (mem_plusSet.mp hh j hj)

/-- The legal and frozen parts of an actual plus-cylinder. -/
def legalCylinder {n : ℕ} [NeZero n] {ι : Type*} (u : ι → Lattice)
    (s : Finset ι) (i : ι) : Finset (TorusHeight n) :=
  (plusSet (SelectedPlus (n := n) u) s).filter (fun h => LegalCenter n h (u i))

def frozenCylinder {n : ℕ} [NeZero n] {ι : Type*} (u : ι → Lattice)
    (s : Finset ι) (i : ι) : Finset (TorusHeight n) :=
  (plusSet (SelectedPlus (n := n) u) s).filter (fun h => ¬ LegalCenter n h (u i))

/-- Further splitting by the target spin, including non-even faces. -/
def legalPlus {n : ℕ} [NeZero n] {ι : Type*} (u : ι → Lattice)
    (s : Finset ι) (i : ι) : Finset (TorusHeight n) :=
  (legalCylinder u s i).filter (fun h => evenSpin h.1.1 (u i) = 1)

def legalMinus {n : ℕ} [NeZero n] {ι : Type*} (u : ι → Lattice)
    (s : Finset ι) (i : ι) : Finset (TorusHeight n) :=
  (legalCylinder u s i).filter (fun h => evenSpin h.1.1 (u i) = -1)

def frozenPlus {n : ℕ} [NeZero n] {ι : Type*} (u : ι → Lattice)
    (s : Finset ι) (i : ι) : Finset (TorusHeight n) :=
  (frozenCylinder u s i).filter (fun h => evenSpin h.1.1 (u i) = 1)

def frozenMinus {n : ℕ} [NeZero n] {ι : Type*} (u : ι → Lattice)
    (s : Finset ι) (i : ι) : Finset (TorusHeight n) :=
  (frozenCylinder u s i).filter (fun h => evenSpin h.1.1 (u i) = -1)

@[simp] lemma mem_legalCylinder {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {h : TorusHeight n} :
    h ∈ legalCylinder u s i ↔
      h ∈ plusSet (SelectedPlus (n := n) u) s ∧ LegalCenter n h (u i) := by
  simp [legalCylinder]

@[simp] lemma mem_frozenCylinder {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {h : TorusHeight n} :
    h ∈ frozenCylinder u s i ↔
      h ∈ plusSet (SelectedPlus (n := n) u) s ∧ ¬ LegalCenter n h (u i) := by
  simp [frozenCylinder]

@[simp] lemma mem_legalPlus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {h : TorusHeight n} :
    h ∈ legalPlus u s i ↔
      h ∈ legalCylinder u s i ∧ evenSpin h.1.1 (u i) = 1 := by
  simp [legalPlus]

@[simp] lemma mem_legalMinus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {h : TorusHeight n} :
    h ∈ legalMinus u s i ↔
      h ∈ legalCylinder u s i ∧ evenSpin h.1.1 (u i) = -1 := by
  simp [legalMinus]

@[simp] lemma mem_frozenPlus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {h : TorusHeight n} :
    h ∈ frozenPlus u s i ↔
      h ∈ frozenCylinder u s i ∧ evenSpin h.1.1 (u i) = 1 := by
  simp [frozenPlus]

@[simp] lemma mem_frozenMinus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {h : TorusHeight n} :
    h ∈ frozenMinus u s i ↔
      h ∈ frozenCylinder u s i ∧ evenSpin h.1.1 (u i) = -1 := by
  simp [frozenMinus]

lemma legalFlip_mem_legalCylinder {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} (h : TorusHeight n)
    (hh : h ∈ legalCylinder u s i) (hsep : OrbitSeparated n u s i) :
    legalFlip h (u i) ∈ legalCylinder u s i := by
  have hm := mem_legalCylinder.mp hh
  exact mem_legalCylinder.mpr
    ⟨mem_plusSet_legalFlip h hm.2 hsep hm.1, legalCenter_legalFlip h hm.2⟩

lemma legalFlip_mem_legalPlus_of_legalMinus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} (h : TorusHeight n)
    (hh : h ∈ legalMinus u s i) (hsep : OrbitSeparated n u s i) :
    legalFlip h (u i) ∈ legalPlus u s i := by
  have hm := mem_legalMinus.mp hh
  apply mem_legalPlus.mpr
  refine ⟨legalFlip_mem_legalCylinder h hm.1 hsep, ?_⟩
  rw [evenSpin_legalFlip h (mem_legalCylinder.mp hm.1).2, hm.2]
  norm_num

lemma legalFlip_mem_legalMinus_of_legalPlus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} (h : TorusHeight n)
    (hh : h ∈ legalPlus u s i) (hsep : OrbitSeparated n u s i) :
    legalFlip h (u i) ∈ legalMinus u s i := by
  have hm := mem_legalPlus.mp hh
  apply mem_legalMinus.mpr
  refine ⟨legalFlip_mem_legalCylinder h hm.1 hsep, ?_⟩
  rw [evenSpin_legalFlip h (mem_legalCylinder.mp hm.1).2, hm.2]

/-- Exact pairing of the full legal part, with no fixed common-neighbour
parameter left outside the theorem. -/
theorem card_legalMinus_eq_legalPlus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι}
    (hsep : OrbitSeparated n u s i) :
    (legalMinus (n := n) u s i).card = (legalPlus (n := n) u s i).card := by
  classical
  apply Finset.card_bij (fun h _hh => legalFlip h (u i))
  · intro h hh
    exact legalFlip_mem_legalPlus_of_legalMinus h hh hsep
  · intro b hb c hc heq
    have hfb := (mem_legalCylinder.mp (mem_legalMinus.mp hb).1).2
    have hfc := (mem_legalCylinder.mp (mem_legalMinus.mp hc).1).2
    calc
      b = legalFlip (legalFlip b (u i)) (u i) := (legalFlip_legalFlip b hfb).symm
      _ = legalFlip (legalFlip c (u i)) (u i) := by rw [heq]
      _ = c := legalFlip_legalFlip c hfc
  · intro b hb
    refine ⟨legalFlip b (u i), legalFlip_mem_legalMinus_of_legalPlus b hb hsep, ?_⟩
    have hfb := (mem_legalCylinder.mp (mem_legalPlus.mp hb).1).2
    exact legalFlip_legalFlip b hfb

/-- A two-way spin partition of an arbitrary finite set of heights. -/
lemma card_spin_split {n : ℕ} [NeZero n] (t : Finset (TorusHeight n)) (z : Lattice) :
    (t.filter (fun h => evenSpin h.1.1 z = 1)).card +
      (t.filter (fun h => evenSpin h.1.1 z = -1)).card = t.card := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not
    (s := t) (fun h : TorusHeight n => evenSpin h.1.1 z = 1)
  have hnot : t.filter (fun h : TorusHeight n => ¬ evenSpin h.1.1 z = 1) =
      t.filter (fun h : TorusHeight n => evenSpin h.1.1 z = -1) := by
    ext h
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hh, hn⟩
      refine ⟨hh, ?_⟩
      rcases evenSpin_eq_or h.1.1 z with hp | hm
      · exact (hn hp).elim
      · exact hm
    · rintro ⟨hh, hm⟩
      refine ⟨hh, ?_⟩
      rw [hm]
      norm_num
  rwa [hnot] at hsum

lemma card_legalPlus_add_legalMinus {n : ℕ} [NeZero n] {ι : Type*}
    (u : ι → Lattice) (s : Finset ι) (i : ι) :
    (legalPlus (n := n) u s i).card + (legalMinus (n := n) u s i).card =
      (legalCylinder (n := n) u s i).card :=
  card_spin_split (n := n) (legalCylinder u s i) (u i)

lemma card_frozenPlus_add_frozenMinus {n : ℕ} [NeZero n] {ι : Type*}
    (u : ι → Lattice) (s : Finset ι) (i : ι) :
    (frozenPlus (n := n) u s i).card + (frozenMinus (n := n) u s i).card =
      (frozenCylinder (n := n) u s i).card :=
  card_spin_split (n := n) (frozenCylinder u s i) (u i)

lemma card_legal_add_frozen {n : ℕ} [NeZero n] {ι : Type*}
    (u : ι → Lattice) (s : Finset ι) (i : ι) :
    (legalCylinder (n := n) u s i).card + (frozenCylinder (n := n) u s i).card =
      (plusSet (SelectedPlus (n := n) u) s).card := by
  unfold legalCylinder frozenCylinder
  exact Finset.card_filter_add_card_filter_not _

lemma legalPlus_union_frozenPlus {n : ℕ} [NeZero n] {ι : Type*}
    (u : ι → Lattice) (s : Finset ι) (i : ι) :
    legalPlus (n := n) u s i ∪ frozenPlus (n := n) u s i =
      (plusSet (SelectedPlus (n := n) u) s).filter (fun h => evenSpin h.1.1 (u i) = 1) := by
  ext h
  simp only [Finset.mem_union, mem_legalPlus, mem_frozenPlus,
    mem_legalCylinder, mem_frozenCylinder, Finset.mem_filter]
  constructor
  · rintro (⟨⟨hh, _⟩, hp⟩ | ⟨⟨hh, _⟩, hp⟩) <;> exact ⟨hh, hp⟩
  · rintro ⟨hh, hp⟩
    by_cases hl : LegalCenter n h (u i)
    · exact Or.inl ⟨⟨hh, hl⟩, hp⟩
    · exact Or.inr ⟨⟨hh, hl⟩, hp⟩

lemma disjoint_legalPlus_frozenPlus {n : ℕ} [NeZero n] {ι : Type*}
    (u : ι → Lattice) (s : Finset ι) (i : ι) :
    Disjoint (legalPlus (n := n) u s i) (frozenPlus u s i) := by
  apply Finset.disjoint_left.mpr
  intro h hl hf
  exact (mem_frozenCylinder.mp (mem_frozenPlus.mp hf).1).2
    (mem_legalCylinder.mp (mem_legalPlus.mp hl).1).2

lemma card_legalPlus_add_frozenPlus {n : ℕ} [NeZero n] {ι : Type*}
    (u : ι → Lattice) (s : Finset ι) (i : ι) :
    (legalPlus (n := n) u s i).card + (frozenPlus (n := n) u s i).card =
      ((plusSet (SelectedPlus (n := n) u) s).filter
        (fun h => evenSpin h.1.1 (u i) = 1)).card := by
  rw [← legalPlus_union_frozenPlus (n := n)]
  exact (Finset.card_union_of_disjoint (disjoint_legalPlus_frozenPlus (n := n) u s i)).symm

/-- The literal extension finset in `HasPlusBranching`. -/
def plusExtension {n : ℕ} [NeZero n] {ι : Type*} (u : ι → Lattice)
    (s : Finset ι) (i : ι) : Finset (TorusHeight n) :=
  Finset.univ.filter (fun h => (∀ j ∈ s, SelectedPlus u h j) ∧ SelectedPlus u h i)

lemma plusExtension_eq_filter {n : ℕ} [NeZero n] {ι : Type*}
    (u : ι → Lattice) (s : Finset ι) (i : ι) (he : EvenFace (u i)) :
    plusExtension (n := n) u s i = (plusSet (SelectedPlus (n := n) u) s).filter
      (fun h => evenSpin h.1.1 (u i) = 1) := by
  ext h
  simp only [plusExtension, mem_plusSet, Finset.mem_filter, Finset.mem_univ,
    true_and, SelectedPlus, he, forall_true_left]

/-- **Exact frozen-residual identity.** -/
theorem card_cylinder_add_frozenPlus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι}
    (hsep : OrbitSeparated n u s i) (he : EvenFace (u i)) :
    (plusSet (SelectedPlus (n := n) u) s).card + (frozenPlus (n := n) u s i).card =
      2 * (plusExtension (n := n) u s i).card + (frozenMinus (n := n) u s i).card := by
  have hpair := card_legalMinus_eq_legalPlus (n := n) (u := u) (s := s) (i := i) hsep
  have hlegal := card_legalPlus_add_legalMinus (n := n) u s i
  have hfrozen := card_frozenPlus_add_frozenMinus (n := n) u s i
  have hparts := card_legal_add_frozen (n := n) u s i
  have hplus := card_legalPlus_add_frozenPlus (n := n) u s i
  rw [plusExtension_eq_filter (n := n) u s i he]
  omega

/-- The ratio-two extension inequality is exactly a comparison of the two
frozen signs. No estimate of either frozen cardinality is hidden here. -/
theorem card_le_two_mul_extension_iff {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι}
    (hsep : OrbitSeparated n u s i) (he : EvenFace (u i)) :
    (plusSet (SelectedPlus (n := n) u) s).card ≤ 2 * (plusExtension (n := n) u s i).card ↔
      (frozenMinus (n := n) u s i).card ≤ (frozenPlus (n := n) u s i).card := by
  have h := card_cylinder_add_frozenPlus (n := n) (u := u) (s := s) (i := i) hsep he
  omega

/-- A residual-explicit bound valid for every orbit-separated plus-cylinder
at an even target. -/
theorem card_le_two_mul_extension_add_frozenMinus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι}
    (hsep : OrbitSeparated n u s i) (he : EvenFace (u i)) :
    (plusSet (SelectedPlus (n := n) u) s).card ≤
      2 * (plusExtension (n := n) u s i).card + (frozenMinus (n := n) u s i).card := by
  have h := card_cylinder_add_frozenPlus (n := n) (u := u) (s := s) (i := i) hsep he
  omega

end
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
