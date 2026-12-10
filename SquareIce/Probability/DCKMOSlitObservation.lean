import SquareIce.Probability.DCKMOStripJointObservation

/-!
# The crossing witnesses in the slit conditioning event

The high crossings on the two sides separate the outer low crossings
from the region between the selected low paths. We use this separation
to identify the simultaneous witness event from the exterior and
boundary values, as required in DCKMO Lemma 3.5 (DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology
open SquareIce Environment InfiniteVolume SimpleGraph
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOQuadParity SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- A simple bottom-to-top crossing whose only visits to the two
boundary rows are its endpoints. -/
structure ClippedStripCrossing (n : ℕ) where
  start : Lattice
  finish : Lattice
  walk : latticeGraph.Walk start finish
  start_row : start.2 = 0
  finish_row : finish.2 = n
  isPath : walk.IsPath
  rows : ∀ x ∈ walk.support, 0 ≤ x.2 ∧ x.2 ≤ (n : ℤ)
  bottom : ∀ x ∈ walk.support, x.2 = 0 → x = start
  top : ∀ x ∈ walk.support, x.2 = n → x = finish

instance (n : ℕ) : Countable (ClippedStripCrossing n) := by
  let _ : ∀ a b : Lattice, Countable (latticeGraph.Walk a b) := fun a b =>
    (Walk.edges_injective (G := latticeGraph) (u := a) (v := b)).countable
  let f (p : ClippedStripCrossing n) : Σ a b : Lattice, latticeGraph.Walk a b :=
    ⟨p.start, p.finish, p.walk⟩
  have hf : Function.Injective f := by
    rintro ⟨a, b, p, _, _, _, _, _, _⟩ ⟨a', b', p', _, _, _, _, _, _⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h)
    cases eq_of_heq h
    rfl
  exact hf.countable

namespace ClippedStripCrossing

variable {n : ℕ}

/-- The height test along a prescribed crossing. -/
def heightsIn (p : ClippedStripCrossing n) (h : Lattice → ℤ) (S : Set ℤ) : Prop :=
  ∀ x ∈ p.walk.support, h x ∈ S

theorem measurableSet_heightsIn {Ω : Type*} [MeasurableSpace Ω] (p : ClippedStripCrossing n)
    {H : Ω → Lattice → ℤ} (hH : ∀ x, Measurable (fun ω => H ω x)) {S : Set ℤ}
    (hS : MeasurableSet S) : MeasurableSet {ω | p.heightsIn (H ω) S} := by
  have hm := MeasurableSet.iInter (fun x : {x : Lattice // x ∈ p.walk.support} => hH x.1 hS)
  convert hm using 1
  ext ω
  simp only [heightsIn, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Set.mem_preimage]

theorem measurableSet_exists_heightsIn {Ω : Type*} [MeasurableSpace Ω]
    (A : Set (ClippedStripCrossing n)) {H : Ω → Lattice → ℤ}
    (hH : ∀ x, Measurable (fun ω => H ω x)) {S : Set ℤ} (hS : MeasurableSet S) :
    MeasurableSet {ω | ∃ p ∈ A, p.heightsIn (H ω) S} := by
  have hm := MeasurableSet.iUnion (fun p : A => p.1.measurableSet_heightsIn hH hS)
  convert hm using 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
  exact ⟨fun ⟨p, hp, hh⟩ => ⟨p, hp, hh⟩, fun ⟨p, hp, hh⟩ => ⟨p, hp, hh⟩⟩

/-- Crossing paths in two disjoint height ranges have disjoint supports. -/
theorem support_disjoint_of_heightsIn {p q : ClippedStripCrossing n} {h : Lattice → ℤ}
    {S T : Set ℤ} (hp : p.heightsIn h S) (hq : q.heightsIn h T) (hst : Disjoint S T) :
    p.walk.support.Disjoint q.walk.support :=
  List.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp hst (hp x hx) (hq x hy))

theorem start_ne_of_support_disjoint {p q : ClippedStripCrossing n}
    (h : p.walk.support.Disjoint q.walk.support) : p.start ≠ q.start := by
  intro hEq
  exact List.disjoint_left.mp h p.walk.start_mem_support (hEq.symm ▸ q.walk.start_mem_support)

theorem start_lt_of_le_of_support_disjoint {p q : ClippedStripCrossing n}
    (h : p.start.1 ≤ q.start.1) (hd : p.walk.support.Disjoint q.walk.support) :
    p.start.1 < q.start.1 :=
  lt_of_le_of_ne h (fun he => start_ne_of_support_disjoint hd (Prod.ext he (p.start_row.trans q.start_row.symm)))

/-- An intermediate crossing separates two walks whose starting faces
are ordered on its two sides and whose supports avoid it. -/
theorem disjoint_of_separated {p q w : ClippedStripCrossing n} (hn : 0 < n)
    (hq : q.start.1 ≤ p.start.1) (hw : p.start.1 < w.start.1)
    (hqp : q.walk.support.Disjoint p.walk.support)
    (hwp : w.walk.support.Disjoint p.walk.support) :
    q.walk.support.Disjoint w.walk.support := by
  have hp : p.start.2 < p.finish.2 := by rw [p.start_row, p.finish_row]; exact_mod_cast hn
  exact stripCrossings_disjoint_of_between p.walk p.isPath hp
    (fun x hx => p.start_row.symm ▸ (p.rows x hx).1)
    (fun x hx hy => p.bottom x hx (hy.trans p.start_row))
    q.walk (q.start_row.trans p.start_row.symm) hq
    (fun x hx => ⟨p.start_row.symm ▸ (q.rows x hx).1, p.finish_row.symm ▸ (q.rows x hx).2⟩)
    (fun _ h => List.disjoint_left.mp hqp h)
    w.walk (w.start_row.trans p.start_row.symm) hw
    (fun x hx => ⟨p.start_row.symm ▸ (w.rows x hx).1, p.finish_row.symm ▸ (w.rows x hx).2⟩)
    (fun _ h => List.disjoint_left.mp hwp h)

/-- The cycle bounding the region between two ordered crossings. -/
def betweenCycle (p q : ClippedStripCrossing n)
    (h₀ : p.start.1 ≤ q.start.1) (h₁ : p.finish.1 ≤ q.finish.1) :
    latticeGraph.Walk p.start p.start :=
  stripBetweenCycle p.walk q.walk h₀ h₁ (p.start_row.trans q.start_row.symm)
    (p.finish_row.trans q.finish_row.symm)

theorem observed_of_avoids_between {p q w : ClippedStripCrossing n} (hn : 0 < n)
    (h₀ : p.start.1 ≤ q.start.1) (h₁ : p.finish.1 ≤ q.finish.1)
    (horder : w.start.1 ≤ p.start.1 ∧ w.start.1 ≤ q.start.1 ∨
      p.start.1 < w.start.1 ∧ q.start.1 < w.start.1)
    (hwp : w.walk.support.Disjoint p.walk.support)
    (hwq : w.walk.support.Disjoint q.walk.support) {x : Lattice} (hx : x ∈ w.walk.support) :
    ¬ faceCorners x ⊆ latticeCycleInterior (p.betweenCycle q h₀ h₁) := by
  have hp : p.start.2 < p.finish.2 := by rw [p.start_row, p.finish_row]; exact_mod_cast hn
  exact not_faceCorners_subset_stripBetweenCycleInterior_of_avoiding p.walk q.walk h₀ h₁
    (p.start_row.trans q.start_row.symm) (p.finish_row.trans q.finish_row.symm)
    hp p.isPath q.isPath
    (fun z hz => p.start_row.symm ▸ (p.rows z hz).1)
    (fun z hz => q.start_row.symm ▸ (q.rows z hz).1)
    (fun z hz he => p.bottom z hz (he.trans p.start_row))
    (fun z hz he => q.bottom z hz (he.trans q.start_row))
    w.walk (w.start_row.trans p.start_row.symm) horder
    (fun z hz => ⟨p.start_row.symm ▸ (w.rows z hz).1, p.finish_row.symm ▸ (w.rows z hz).2⟩)
    (fun _ h => List.disjoint_left.mp hwp h) (fun _ h => List.disjoint_left.mp hwq h) hx


theorem betweenCycle_isCycle {p q : ClippedStripCrossing n} (hn : 0 < n)
    (h₀ : p.start.1 < q.start.1) (h₁ : p.finish.1 ≤ q.finish.1)
    (hd : p.walk.support.Disjoint q.walk.support) :
    (p.betweenCycle q h₀.le h₁).IsCycle := by
  have hp : p.start.2 < p.finish.2 := by rw [p.start_row, p.finish_row]; exact_mod_cast hn
  exact stripBetweenCycle_isCycle p.walk q.walk p.isPath q.isPath h₀ h₁
    (p.start_row.trans q.start_row.symm) (p.finish_row.trans q.finish_row.symm) hp
    (fun x hx hy => p.bottom x hx (hy.trans p.start_row))
    (fun x hx hy => p.top x hx (hy.trans p.finish_row))
    (fun x hx hy => q.bottom x hx (hy.trans q.start_row))
    (fun x hx hy => q.top x hx (hy.trans q.finish_row))
    (fun x hp hq => (List.disjoint_left.mp hd hp hq).elim)

/-- Both prescribed paths are observed from the region they enclose. -/
theorem observed_between_paths {p q : ClippedStripCrossing n}
    (h₀ : p.start.1 ≤ q.start.1) (h₁ : p.finish.1 ≤ q.finish.1)
    (hγ : (p.betweenCycle q h₀ h₁).IsCycle) {x : Lattice}
    (hx : x ∈ p.walk.support ∨ x ∈ q.walk.support) :
    ¬ faceCorners x ⊆ latticeCycleInterior (p.betweenCycle q h₀ h₁) := by
  classical
  let γ := p.betweenCycle q h₀ h₁
  let _ := (latticeCycleInterior_finite γ).fintype
  have hmem : x ∈ γ.support := by
    change x ∈ ((p.walk.append _).append (q.walk.reverse.append _)).support
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.mem_support_append_iff,
      Walk.support_reverse, List.mem_reverse]
    exact hx.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
  obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hγ.not_nil).mp hmem
  apply not_faceCorners_subset_of_ambient_boundary (e := e) _ hxe
  rw [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hγ.isTrail]
  exact List.mem_toFinset.mpr he

end ClippedStripCrossing

/-- The four families of candidate paths for the two outer low and
two intervening high crossings. The families can specify both slit
intervals and any required excursions. -/
structure SlitCrossingFamilies {n : ℕ} (p q : ClippedStripCrossing n) where
  outerLeft : Set (ClippedStripCrossing n)
  highLeft : Set (ClippedStripCrossing n)
  highRight : Set (ClippedStripCrossing n)
  outerRight : Set (ClippedStripCrossing n)
  outerLeft_le_highLeft : ∀ a ∈ outerLeft, ∀ u ∈ highLeft, a.start.1 ≤ u.start.1
  highLeft_le_start : ∀ u ∈ highLeft, u.start.1 ≤ p.start.1
  start_le_highRight : ∀ v ∈ highRight, q.start.1 ≤ v.start.1
  highRight_le_outerRight : ∀ v ∈ highRight, ∀ b ∈ outerRight, v.start.1 ≤ b.start.1

namespace SlitCrossingFamilies

variable {n : ℕ} {p q : ClippedStripCrossing n}

/-- The four path events, with no excursion constraint on the two
prescribed inner low paths. -/
def occurs (A : SlitCrossingFamilies p q) (lo hi : ℤ) (h : Lattice → ℤ) : Prop :=
  (∃ a ∈ A.outerLeft, a.heightsIn h (Set.Iic lo)) ∧
  (∃ u ∈ A.highLeft, u.heightsIn h (Set.Ici hi)) ∧
  (∃ v ∈ A.highRight, v.heightsIn h (Set.Ici hi)) ∧
  (∃ b ∈ A.outerRight, b.heightsIn h (Set.Iic lo))

theorem measurableSet_occurs {Ω : Type*} [MeasurableSpace Ω] (A : SlitCrossingFamilies p q)
    (lo hi : ℤ) {H : Ω → Lattice → ℤ} (hH : ∀ x, Measurable (fun ω => H ω x)) :
    MeasurableSet {ω | A.occurs lo hi (H ω)} := by
  rw [show {ω | A.occurs lo hi (H ω)} =
      {ω | ∃ a ∈ A.outerLeft, a.heightsIn (H ω) (Set.Iic lo)} ∩
      ({ω | ∃ u ∈ A.highLeft, u.heightsIn (H ω) (Set.Ici hi)} ∩
      ({ω | ∃ v ∈ A.highRight, v.heightsIn (H ω) (Set.Ici hi)} ∩
       {ω | ∃ b ∈ A.outerRight, b.heightsIn (H ω) (Set.Iic lo)})) from rfl]
  exact (ClippedStripCrossing.measurableSet_exists_heightsIn _ hH measurableSet_Iic).inter
    ((ClippedStripCrossing.measurableSet_exists_heightsIn _ hH measurableSet_Ici).inter
    ((ClippedStripCrossing.measurableSet_exists_heightsIn _ hH measurableSet_Ici).inter
      (ClippedStripCrossing.measurableSet_exists_heightsIn _ hH measurableSet_Iic)))

private theorem low_high_disjoint {lo hi : ℤ} (hlt : lo < hi) :
    Disjoint (Set.Iic lo) (Set.Ici hi) :=
  Set.disjoint_left.mpr (fun _ hle hge => (not_le_of_gt hlt) (hge.trans hle))

private theorem observed_left_witnesses (hn : 0 < n) {h : Lattice → ℤ} {lo hi : ℤ}
    (hlt : lo < hi) (h₀ : p.start.1 ≤ q.start.1) (h₁ : p.finish.1 ≤ q.finish.1)
    (hp : p.heightsIn h (Set.Iic lo)) (hq : q.heightsIn h (Set.Iic lo))
    {a u : ClippedStripCrossing n} (hau : a.start.1 ≤ u.start.1) (hup : u.start.1 ≤ p.start.1)
    (ha : a.heightsIn h (Set.Iic lo)) (hu : u.heightsIn h (Set.Ici hi)) :
    (∀ x ∈ a.walk.support, ¬ faceCorners x ⊆ latticeCycleInterior (p.betweenCycle q h₀ h₁)) ∧
    (∀ x ∈ u.walk.support, ¬ faceCorners x ⊆ latticeCycleInterior (p.betweenCycle q h₀ h₁)) := by
  have hpu := ClippedStripCrossing.support_disjoint_of_heightsIn hp hu (low_high_disjoint hlt)
  have hqu := ClippedStripCrossing.support_disjoint_of_heightsIn hq hu (low_high_disjoint hlt)
  have hau' := ClippedStripCrossing.support_disjoint_of_heightsIn ha hu (low_high_disjoint hlt)
  have hup' := ClippedStripCrossing.start_lt_of_le_of_support_disjoint hup hpu.symm
  have huq := hup'.trans_le h₀
  have hap := ClippedStripCrossing.disjoint_of_separated hn hau hup' hau' hpu
  have haq := ClippedStripCrossing.disjoint_of_separated hn hau huq hau' hqu
  exact ⟨fun _ hx => ClippedStripCrossing.observed_of_avoids_between hn h₀ h₁
      (Or.inl ⟨hau.trans hup, (hau.trans hup).trans h₀⟩) hap haq hx,
    fun _ hx => ClippedStripCrossing.observed_of_avoids_between hn h₀ h₁
      (Or.inl ⟨hup, hup.trans h₀⟩) hpu.symm hqu.symm hx⟩

private theorem observed_right_witnesses (hn : 0 < n) {h : Lattice → ℤ} {lo hi : ℤ}
    (hlt : lo < hi) (h₀ : p.start.1 ≤ q.start.1) (h₁ : p.finish.1 ≤ q.finish.1)
    (hp : p.heightsIn h (Set.Iic lo)) (hq : q.heightsIn h (Set.Iic lo))
    {v b : ClippedStripCrossing n} (hqv : q.start.1 ≤ v.start.1) (hvb : v.start.1 ≤ b.start.1)
    (hv : v.heightsIn h (Set.Ici hi)) (hb : b.heightsIn h (Set.Iic lo)) :
    (∀ x ∈ v.walk.support, ¬ faceCorners x ⊆ latticeCycleInterior (p.betweenCycle q h₀ h₁)) ∧
    (∀ x ∈ b.walk.support, ¬ faceCorners x ⊆ latticeCycleInterior (p.betweenCycle q h₀ h₁)) := by
  have hpv := ClippedStripCrossing.support_disjoint_of_heightsIn hp hv (low_high_disjoint hlt)
  have hqv' := ClippedStripCrossing.support_disjoint_of_heightsIn hq hv (low_high_disjoint hlt)
  have hbv := ClippedStripCrossing.support_disjoint_of_heightsIn hb hv (low_high_disjoint hlt)
  have hqvlt := ClippedStripCrossing.start_lt_of_le_of_support_disjoint hqv hqv'
  have hvb' := ClippedStripCrossing.start_lt_of_le_of_support_disjoint hvb hbv.symm
  have hpb := ClippedStripCrossing.disjoint_of_separated hn (h₀.trans hqv) hvb' hpv hbv
  have hqb := ClippedStripCrossing.disjoint_of_separated hn hqv hvb' hqv' hbv
  exact ⟨fun _ hx => ClippedStripCrossing.observed_of_avoids_between hn h₀ h₁
      (Or.inr ⟨h₀.trans_lt hqvlt, hqvlt⟩) hpv.symm hqv'.symm hx,
    fun _ hx => ClippedStripCrossing.observed_of_avoids_between hn h₀ h₁
      (Or.inr ⟨h₀.trans_lt (hqvlt.trans_le hvb), hqvlt.trans_le hvb⟩) hpb.symm hqb.symm hx⟩

/-- The event containing both prescribed low paths and the four
witnesses is invariant under changes to the unobserved faces. -/
theorem congr_of_agree (A : SlitCrossingFamilies p q) (hn : 0 < n) {lo hi : ℤ}
    (hlt : lo < hi) (h₀ : p.start.1 ≤ q.start.1) (h₁ : p.finish.1 ≤ q.finish.1)
    (hγ : (p.betweenCycle q h₀ h₁).IsCycle) {f g : Lattice → ℤ}
    (hfg : ∀ x, ¬ faceCorners x ⊆ latticeCycleInterior (p.betweenCycle q h₀ h₁) → f x = g x) :
    p.heightsIn f (Set.Iic lo) ∧ q.heightsIn f (Set.Iic lo) ∧ A.occurs lo hi f ↔
      p.heightsIn g (Set.Iic lo) ∧ q.heightsIn g (Set.Iic lo) ∧ A.occurs lo hi g := by
  suffices h : ∀ {f g : Lattice → ℤ},
      (∀ x, ¬ faceCorners x ⊆ latticeCycleInterior (p.betweenCycle q h₀ h₁) → f x = g x) →
      p.heightsIn f (Set.Iic lo) ∧ q.heightsIn f (Set.Iic lo) ∧ A.occurs lo hi f →
      p.heightsIn g (Set.Iic lo) ∧ q.heightsIn g (Set.Iic lo) ∧ A.occurs lo hi g by
    exact ⟨h hfg, h (fun x hx => (hfg x hx).symm)⟩
  intro f g hfg h
  obtain ⟨hp, hq, ⟨a, ha, haH⟩, ⟨u, hu, huH⟩, ⟨v, hv, hvH⟩, ⟨b, hb, hbH⟩⟩ := h
  have hleft := observed_left_witnesses hn hlt h₀ h₁ hp hq (A.outerLeft_le_highLeft a ha u hu)
    (A.highLeft_le_start u hu) haH huH
  have hright := observed_right_witnesses hn hlt h₀ h₁ hp hq (A.start_le_highRight v hv)
    (A.highRight_le_outerRight v hv b hb) hvH hbH
  have transport {w : ClippedStripCrossing n} {S : Set ℤ} (hw : w.heightsIn f S)
      (hobs : ∀ x ∈ w.walk.support, ¬ faceCorners x ⊆ latticeCycleInterior (p.betweenCycle q h₀ h₁)) :
      w.heightsIn g S := fun x hx => hfg x (hobs x hx) ▸ hw x hx
  exact ⟨transport hp (fun _ hx => ClippedStripCrossing.observed_between_paths h₀ h₁ hγ (.inl hx)),
    transport hq (fun _ hx => ClippedStripCrossing.observed_between_paths h₀ h₁ hγ (.inr hx)),
    ⟨a, ha, transport haH hleft.1⟩, ⟨u, hu, transport huH hleft.2⟩,
    ⟨v, hv, transport hvH hright.1⟩, ⟨b, hb, transport hbH hright.2⟩⟩

/-- On the region between the two prescribed low crossings, the four
witnesses are measurable from the exterior and the boundary trace. -/
theorem exists_measurable_exterior (A : SlitCrossingFamilies p q) (hn : 0 < n) {lo hi : ℤ}
    (hlt : lo < hi) (h₀ : p.start.1 ≤ q.start.1) (h₁ : p.finish.1 ≤ q.finish.1)
    (hγ : (p.betweenCycle q h₀ h₁).IsCycle)
    (hDS : generatedFaceDomain (latticeCycleInterior (p.betweenCycle q h₀ h₁)) ⊆ stripFaces n) :
    let V := latticeCycleInterior (p.betweenCycle q h₀ h₁)
    let X := heightTraceExterior hDS (generatedFaceBoundary V)
    ∃ F : Set (X → ℤ), MeasurableSet F ∧ ∀ h : stripFaces n → ℤ,
      (p.heightsIn (stripHeightExtension h) (Set.Iic lo) ∧
        q.heightsIn (stripHeightExtension h) (Set.Iic lo) ∧ A.occurs lo hi (stripHeightExtension h)) ↔
      X.domRestrict h ∈ F := by
  apply exists_measurable_observedStripPredicate hDS
    (fun h => p.heightsIn h (Set.Iic lo) ∧ q.heightsIn h (Set.Iic lo) ∧ A.occurs lo hi h)
  · exact fun _ _ => A.congr_of_agree hn hlt h₀ h₁ hγ
  · intro H hH
    exact (p.measurableSet_heightsIn hH measurableSet_Iic).inter
      ((q.measurableSet_heightsIn hH measurableSet_Iic).inter (A.measurableSet_occurs lo hi hH))


theorem measurable_stripHeightExtension_eval {n : ℕ} {ref : stripFaces n → ℤ} (x : Lattice) :
    Measurable (fun g : StripHeights ref => stripHeightExtension g.1 x) := by
  classical
  by_cases hx : x ∈ stripFaces n
  · have heval : Measurable (fun g : StripHeights ref => g.1 ⟨x, hx⟩) :=
      (measurable_pi_apply (⟨x, hx⟩ : stripFaces n)).comp measurable_subtype_coe
    simpa only [stripHeightExtension, dif_pos hx] using heval
  · simp only [stripHeightExtension, dif_neg hx]
    exact measurable_const

/-- The event specifying both extremal paths, their two low portions and
the four other crossing witnesses. -/
def selectedObservation {ref : stripFaces n → ℤ}
    (A : SlitCrossingFamilies p q) {l r lo hi : ℤ} (I J I' J' : Set ℤ)
    (L : latticeGraph.Walk (r, 0) (r, (n : ℤ))) (R : latticeGraph.Walk (-l, 0) (-l, (n : ℤ))) :
    Set (StripHeights ref) :=
  {g | (IsLeftmostStripCrossing l r n I J (stripHeightExtension g.1) lo L ∧
      IsRightmostStripCrossing l r n I' J' (stripHeightExtension g.1) lo R) ∧
      (p.heightsIn (stripHeightExtension g.1) (Set.Iic lo) ∧
       q.heightsIn (stripHeightExtension g.1) (Set.Iic lo) ∧ A.occurs lo hi (stripHeightExtension g.1))}

theorem measurableSet_selectedObservation {ref : stripFaces n → ℤ}
    (A : SlitCrossingFamilies p q) {l r lo hi : ℤ} (I J I' J' : Set ℤ)
    (L : latticeGraph.Walk (r, 0) (r, (n : ℤ))) (R : latticeGraph.Walk (-l, 0) (-l, (n : ℤ))) :
    MeasurableSet (A.selectedObservation (lo := lo) (hi := hi) I J I' J' L R : Set (StripHeights ref)) := by
  let H (g : StripHeights ref) := stripHeightExtension g.1
  have hH (x : Lattice) : Measurable (fun g => H g x) := measurable_stripHeightExtension_eval x
  exact ((measurableSet_isLeftmostStripCrossing (I := I) (J := J) (k := lo) H hH L).inter
      (measurableSet_isLeftmostStripCrossing (I := (fun x : ℤ => -x) ⁻¹' I')
        (J := (fun x : ℤ => -x) ⁻¹' J') (k := lo) (fun g => H g ∘ verticalFaceReflection 0)
        (fun x => hH (verticalFaceReflection 0 x)) R)).inter
    ((p.measurableSet_heightsIn hH measurableSet_Iic).inter
      ((q.measurableSet_heightsIn hH measurableSet_Iic).inter (A.measurableSet_occurs lo hi hH)))

/-- The observed event with the prescribed boundary trace, the two
extremal paths, the two low sides and the four crossing witnesses. -/
def traceObservation {ref : stripFaces n → ℤ}
    (A : SlitCrossingFamilies p q) {l r lo hi : ℤ} (I J I' J' : Set ℤ)
    (L : latticeGraph.Walk (r, 0) (r, (n : ℤ))) (R : latticeGraph.Walk (-l, 0) (-l, (n : ℤ)))
    {V : Set Lattice} (hDS : generatedFaceDomain V ⊆ stripFaces n)
    (ξ : generatedFaceDomain V → ℤ) : Set (StripHeights ref) :=
  {g | (∀ x ∈ generatedFaceBoundary V, restrictToSubset hDS g.1 x = ξ x) ∧
    g ∈ A.selectedObservation (lo := lo) (hi := hi) I J I' J' L R}

/-- Prescribing the trace and the selected crossings gives a
measurable event for the countable decomposition by realised traces. -/
theorem measurableSet_traceObservation {ref : stripFaces n → ℤ}
    (A : SlitCrossingFamilies p q) {l r lo hi : ℤ} (I J I' J' : Set ℤ)
    (L : latticeGraph.Walk (r, 0) (r, (n : ℤ))) (R : latticeGraph.Walk (-l, 0) (-l, (n : ℤ)))
    {V : Set Lattice} (hDS : generatedFaceDomain V ⊆ stripFaces n)
    (ξ : generatedFaceDomain V → ℤ) :
    MeasurableSet (A.traceObservation (lo := lo) (hi := hi) I J I' J' L R hDS ξ : Set (StripHeights ref)) := by
  classical
  have hEval (x : stripFaces n) : Measurable (fun g : StripHeights ref => g.1 x) :=
    (measurable_pi_apply x).comp measurable_subtype_coe
  have hξ : MeasurableSet {g : StripHeights ref | ∀ x ∈ generatedFaceBoundary V,
      restrictToSubset hDS g.1 x = ξ x} := by
    rw [show {g : StripHeights ref | ∀ x ∈ generatedFaceBoundary V, restrictToSubset hDS g.1 x = ξ x} =
      ⋂ x : generatedFaceBoundary V, {g : StripHeights ref | restrictToSubset hDS g.1 x.1 = ξ x.1} by
        ext g
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]]
    exact MeasurableSet.iInter fun x => (measurableSet_singleton (ξ x.1)).preimage (hEval (Set.inclusion hDS x.1))
  exact hξ.inter (A.measurableSet_selectedObservation I J I' J' L R)

/-- Fixing the two extremal paths, their trace and the four witnesses
leaves the exact uniform height law between the clipped paths. -/
theorem spatialMarkov_with_extrema {M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (A : SlitCrossingFamilies p q) {l r lo hi : ℤ} (hlr : l < r) (hn : 1 < n) (hlt : lo < hi)
    (I J I' J' : Set ℤ) (L : latticeGraph.Walk (r, 0) (r, (n : ℤ)))
    (R : latticeGraph.Walk (-l, 0) (-l, (n : ℤ)))
    (h₀ : p.start.1 ≤ q.start.1) (h₁ : p.finish.1 ≤ q.finish.1)
    (hγ : (p.betweenCycle q h₀ h₁).IsCycle)
    {V : Set Lattice} (hV : V = latticeCycleInterior (p.betweenCycle q h₀ h₁))
    (hL : V ⊆ latticeCycleInterior (L.append (stripRightClosingArc r n)))
    (hR : verticalPrimalReflection 0 ⁻¹' V ⊆ latticeCycleInterior (R.append (stripRightClosingArc (-l) n)))
    {u v : ℤ} (hD : generatedFaceDomain V ⊆ stripRectangle u v n)
    (f : StripHeights ref) (P : (generatedFaceDomain V → ℤ) → Prop) :
    let hDS := hD.trans (stripRectangle_subset_stripFaces u v n)
    let ξ := restrictToSubset hDS f.1
    let C := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ
    let _ : Finite C := (finite_nonempty_generatedFaceTrace_of_stripHeight hbound hD f).1
    let _ : Nonempty C := (finite_nonempty_generatedFaceTrace_of_stripHeight hbound hD f).2
    let μ : Measure (StripHeights ref) := ν
    let Obs := A.traceObservation (ref := ref) (lo := lo) (hi := hi) I J I' J' L R hDS ξ
    μ.real (Obs ∩ {g | P (restrictToSubset hDS g.1)}) =
      finiteUniformMass (fun g : C => P g.1) * μ.real Obs := by
  subst V
  intro hDS ξ C _ _ μ Obs
  let X := heightTraceExterior hDS (generatedFaceBoundary (latticeCycleInterior (p.betweenCycle q h₀ h₁)))
  obtain ⟨F, hF, hselect⟩ :=
    exists_measurable_strip_extrema_exterior hlr hn I J I' J' lo L R hDS hL hR
  obtain ⟨G, hG, hwitness⟩ := A.exists_measurable_exterior (by omega) hlt h₀ h₁ hγ hDS
  have hObs : Obs = {g : StripHeights ref |
      (∀ x ∈ generatedFaceBoundary (latticeCycleInterior (p.betweenCycle q h₀ h₁)),
         restrictToSubset hDS g.1 x = ξ x) ∧ X.domRestrict g.1 ∈ F ∩ G} := by
    ext g
    exact and_congr_right (fun _ => and_congr (hselect g.1) (hwitness g.1))
  rw [hObs]
  exact generatedFace_referenceStripProbability_limit_spatialMarkov href hpar hbound hφ hν hD ξ
    (fun _ _ h _ => f.2.1 h) P (F ∩ G) (hF.inter hG)

end SlitCrossingFamilies
end SquareIce.RaySpinka.DCKMOBoundaryPushing
