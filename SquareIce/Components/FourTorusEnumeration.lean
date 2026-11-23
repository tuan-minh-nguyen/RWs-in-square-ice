import SquareIce.Components.FrozenResidual

/-!
# A complete executable enumeration of the four-torus heights

Odd torus values are chosen first.  Once they are fixed, the admissible value
at each even site is exactly the intersection of the four `±1` neighbourhoods.
Thus every configuration can be enumerated without traversing the raw arrow
space.  The enumeration is constructive; no kernel evaluation bypass is used.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The sixteen representative values, in a fixed order. -/
@[ext] structure FourData where
  o10 : ℤ
  o30 : ℤ
  o01 : ℤ
  o21 : ℤ
  o03 : ℤ
  o23 : ℤ
  o12 : ℤ
  o32 : ℤ
  e00 : ℤ
  e20 : ℤ
  e02 : ℤ
  e22 : ℤ
  e11 : ℤ
  e31 : ℤ
  e13 : ℤ
  e33 : ℤ
  deriving DecidableEq

namespace FourData

/-- Read a representative value at a torus vertex. -/
def value (d : FourData) (v : Vertex 4) : ℤ :=
  if v = (0, 0) then d.e00 else if v = (1, 0) then d.o10 else
  if v = (2, 0) then d.e20 else if v = (3, 0) then d.o30 else
  if v = (0, 1) then d.o01 else if v = (1, 1) then d.e11 else
  if v = (2, 1) then d.o21 else if v = (3, 1) then d.e31 else
  if v = (0, 2) then d.e02 else if v = (1, 2) then d.o12 else
  if v = (2, 2) then d.e22 else if v = (3, 2) then d.o32 else
  if v = (0, 3) then d.o03 else if v = (1, 3) then d.e13 else
  if v = (2, 3) then d.o23 else d.e33

/-- A periodic normalized height assembled from representative values. -/
def preHeight (d : FourData) (x : Lattice) : ℤ := d.value (vertexMod 4 x)

/-- The quotient adjacency relation, with all four orientations retained. -/
def DataAdj (v w : Vertex 4) : Prop :=
  w = v + (1, 0) ∨ v = w + (1, 0) ∨ w = v + (0, 1) ∨ v = w + (0, 1)

/-- The four unit-jump constraints around one even centre. -/
def centerValid (c a b e f : ℤ) : Prop :=
  |c-a| = 1 ∧ |c-b| = 1 ∧ |c-e| = 1 ∧ |c-f| = 1

/-- The same constraints grouped around the eight even centres. -/
def AllCentersValid (d : FourData) : Prop :=
  d.e00 = 0 ∧
  centerValid d.e00 d.o10 d.o30 d.o01 d.o03 ∧
  centerValid d.e20 d.o10 d.o30 d.o21 d.o23 ∧
  centerValid d.e02 d.o12 d.o32 d.o01 d.o03 ∧
  centerValid d.e22 d.o12 d.o32 d.o21 d.o23 ∧
  centerValid d.e11 d.o01 d.o21 d.o10 d.o12 ∧
  centerValid d.e31 d.o01 d.o21 d.o30 d.o32 ∧
  centerValid d.e13 d.o03 d.o23 d.o10 d.o12 ∧
  centerValid d.e33 d.o03 d.o23 d.o30 d.o32

/-- All torus-edge constraints and the origin normalization. -/
def Valid (d : FourData) : Prop := d.e00 = 0 ∧
  ∀ v w, DataAdj v w → |d.value v - d.value w| = 1

lemma abs_at_sub_of_valid (d : FourData) (hd : Valid d) {v w : Vertex 4}
    (hvw : DataAdj v w) : |d.value v - d.value w| = 1 := hd.2 v w hvw

lemma valid_of_allCenters (d : FourData) (hd : AllCentersValid d) : Valid d := by
  refine ⟨hd.1, ?_⟩
  intro v w hvw
  rcases hd with ⟨h0, h00, h20, h02, h22, h11, h31, h13, h33⟩
  rcases h00 with ⟨h00a, h00b, h00c, h00d⟩
  rcases h20 with ⟨h20a, h20b, h20c, h20d⟩
  rcases h02 with ⟨h02a, h02b, h02c, h02d⟩
  rcases h22 with ⟨h22a, h22b, h22c, h22d⟩
  rcases h11 with ⟨h11a, h11b, h11c, h11d⟩
  rcases h31 with ⟨h31a, h31b, h31c, h31d⟩
  rcases h13 with ⟨h13a, h13b, h13c, h13d⟩
  rcases h33 with ⟨h33a, h33b, h33c, h33d⟩
  rcases hvw with rfl | rfl | rfl | rfl
  · fin_cases v <;> simp_all +decide [value, abs_sub_comm]
  · fin_cases w <;> simp_all +decide [value, abs_sub_comm]
  · fin_cases v <;> simp_all +decide [value, abs_sub_comm]
  · fin_cases w <;> simp_all +decide [value, abs_sub_comm]

lemma preHeight_zero (d : FourData) (hd : Valid d) : preHeight d 0 = 0 := by
  norm_num [preHeight, value, vertexMod]
  exact hd.1

lemma preHeight_oneLipschitz (d : FourData) (hd : Valid d) :
    OneLipschitz (preHeight d) := by
  intro x y hxy
  apply abs_at_sub_of_valid d hd
  rcases hxy with hxy | hxy | hxy | hxy
  · left
    subst y
    rw [vertexMod_add]
    congr 2 <;> norm_num [vertexMod]
  · right; left
    subst x
    rw [vertexMod_add]
    congr 2 <;> norm_num [vertexMod]
  · right; right; left
    subst y
    rw [vertexMod_add]
    congr 2 <;> norm_num [vertexMod]
  · right; right; right
    subst x
    rw [vertexMod_add]
    congr 2 <;> norm_num [vertexMod]

/-- The actual square-ice height represented by valid finite data. -/
def height (d : FourData) (hd : Valid d) : TorusHeight 4 where
  val := ⟨preHeight d, preHeight_zero d hd, preHeight_oneLipschitz d hd⟩
  property x := by
    constructor
    · change d.value (vertexMod 4 (x + (((4 : ℕ) : ℤ), 0))) = d.value (vertexMod 4 x)
      rw [vertexMod_add]
      apply congrArg d.value
      apply Prod.ext <;> simp [vertexMod] <;> decide
    · change d.value (vertexMod 4 (x + (0, (((4 : ℕ) : ℤ))))) = d.value (vertexMod 4 x)
      rw [vertexMod_add]
      apply congrArg d.value
      apply Prod.ext <;> simp [vertexMod] <;> decide

@[simp] lemma height_apply (d : FourData) (hd : Valid d) (x : Lattice) :
    (height d hd).1.1 x = d.value (vertexMod 4 x) := rfl

end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy


namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy

namespace FourData

/-- Read off the canonical representatives of an actual torus height. -/
def dataOf (h : TorusHeight 4) : FourData where
  o10 := h.1.1 (1, 0)
  o30 := h.1.1 (3, 0)
  o01 := h.1.1 (0, 1)
  o21 := h.1.1 (2, 1)
  o03 := h.1.1 (0, 3)
  o23 := h.1.1 (2, 3)
  o12 := h.1.1 (1, 2)
  o32 := h.1.1 (3, 2)
  e00 := h.1.1 (0, 0)
  e20 := h.1.1 (2, 0)
  e02 := h.1.1 (0, 2)
  e22 := h.1.1 (2, 2)
  e11 := h.1.1 (1, 1)
  e31 := h.1.1 (3, 1)
  e13 := h.1.1 (1, 3)
  e33 := h.1.1 (3, 3)

lemma value_dataOf (h : TorusHeight 4) (v : Vertex 4) :
    (dataOf h).value v = h.1.1 (planeRepresentative v) := by
  fin_cases v <;> simp +decide [value, dataOf, planeRepresentative,
    ZMod.val_zero, ZMod.val_one, ZMod.val_ofNat] <;>
    apply congrArg h.1.1 (by apply Prod.ext <;> decide)

lemma value_dataOf_eq_of_vertexMod (h : TorusHeight 4) (v : Vertex 4) (x : Lattice)
    (hx : vertexMod 4 x = v) : (dataOf h).value v = h.1.1 x := by
  rw [value_dataOf]
  exact torusHeight_apply_of_vertexMod_eq 4 (by rw [vertexMod_planeRepresentative, hx])

lemma dataOf_right (h : TorusHeight 4) (v : Vertex 4) :
    (dataOf h).value (v + (1, 0)) = h.1.1 (planeRepresentative v + (1, 0)) := by
  rw [value_dataOf]
  apply torusHeight_apply_of_vertexMod_eq 4
  rw [vertexMod_add, vertexMod_planeRepresentative, vertexMod_planeRepresentative]
  congr 1 <;> norm_num [vertexMod]

lemma dataOf_left (h : TorusHeight 4) (w : Vertex 4) :
    (dataOf h).value (w + (1, 0)) = h.1.1 (planeRepresentative w + (1, 0)) :=
  dataOf_right h w

lemma dataOf_up (h : TorusHeight 4) (v : Vertex 4) :
    (dataOf h).value (v + (0, 1)) = h.1.1 (planeRepresentative v + (0, 1)) := by
  rw [value_dataOf]
  apply torusHeight_apply_of_vertexMod_eq 4
  rw [vertexMod_add, vertexMod_planeRepresentative, vertexMod_planeRepresentative]
  congr 1 <;> norm_num [vertexMod]

lemma dataOf_down (h : TorusHeight 4) (w : Vertex 4) :
    (dataOf h).value (w + (0, 1)) = h.1.1 (planeRepresentative w + (0, 1)) :=
  dataOf_up h w

lemma valid_dataOf (h : TorusHeight 4) : Valid (dataOf h) := by
  refine ⟨?_, ?_⟩
  · change h.1.1 0 = 0
    exact h.1.2.1
  intro v w hvw
  rcases hvw with rfl | rfl | rfl | rfl
  · rw [value_dataOf, dataOf_right]
    apply h.1.2.2 (planeRepresentative v) (planeRepresentative v + (1, 0))
    simp only [Adjacent, true_or, or_true]
  · rw [dataOf_left, value_dataOf]
    apply h.1.2.2 (planeRepresentative w + (1, 0)) (planeRepresentative w)
    simp only [Adjacent, true_or, or_true]
  · rw [value_dataOf, dataOf_up]
    apply h.1.2.2 (planeRepresentative v) (planeRepresentative v + (0, 1))
    simp only [Adjacent, true_or, or_true]
  · rw [dataOf_down, value_dataOf]
    apply h.1.2.2 (planeRepresentative w + (0, 1)) (planeRepresentative w)
    simp only [Adjacent, true_or, or_true]

/-- The actual representation theorem: valid data recovers the input height. -/
theorem height_dataOf (h : TorusHeight 4) :
    height (dataOf h) (valid_dataOf h) = h := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  rw [height_apply, value_dataOf]
  exact torusHeight_apply_of_vertexMod_eq 4 (vertexMod_planeRepresentative _)

lemma dataOf_height (d : FourData) (hd : Valid d) : dataOf (height d hd) = d := by
  ext <;> simp +decide [dataOf, height_apply, value, vertexMod, planeRepresentative]

lemma height_injective (d e : FourData) (hd : Valid d) (he : Valid e)
    (hde : height d hd = height e he) : d = e := by
  rw [← dataOf_height d hd, ← dataOf_height e he, hde]

end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy


namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
namespace FourData

/-- The possible values at an odd site (distance one or three from zero). -/
def oddValues : List ℤ := [-5, -3, -1, 1, 3, 5]

/-- A harmless finite search interval for even sites. -/
def candidateValues : List ℤ := [-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6]

/-- Candidates differing by exactly one from all four odd neighbours. -/
def choices (a b c d : ℤ) : List ℤ :=
  candidateValues.filter (fun x => |x-a| = 1 ∧ |x-b| = 1 ∧ |x-c| = 1 ∧ |x-d| = 1)

/-- All eight odd rows. -/
def cartesian {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap (fun a => (cartesian ls).map (fun t => a :: t))

lemma mem_cartesian {α : Type} (ls : List (List α)) (n : List α) :
    n ∈ cartesian ls ↔ List.Forall₂ (fun b a => b ∈ a) n ls := by
  induction ls generalizing n with
  | nil => cases n <;> simp [cartesian]
  | cons l ls ih =>
    cases n with
    | nil => simp [cartesian]
    | cons b n => simp [cartesian, ih]

/-- All eight odd rows. -/
def oddRows : List (List ℤ) := cartesian (List.replicate 8 oddValues)

/-- The eight independent even domains determined by an odd row. -/
def evenDomains (o : List ℤ) : List (List ℤ) :=
  match o with
  | [o0, o1, o2, o3, o4, o5, o6, o7] =>
    [(choices o0 o1 o2 o4).filter (· = 0),
      choices o0 o1 o3 o5, choices o6 o7 o2 o4, choices o6 o7 o3 o5,
      choices o2 o3 o0 o6, choices o2 o3 o1 o7,
      choices o4 o5 o0 o6, choices o4 o5 o1 o7]
  | _ => []

/-- All even rows compatible with the given odd row. -/
def evenRows (o : List ℤ) : List (List ℤ) := cartesian (evenDomains o)

def blank : FourData :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Assemble an odd and an even row in the stated fixed order. -/
def mkData (o e : List ℤ) : FourData :=
  match o, e with
  | [o0, o1, o2, o3, o4, o5, o6, o7], [e0, e1, e2, e3, e4, e5, e6, e7] =>
    { o10 := o0
      o30 := o1
      o01 := o2
      o21 := o3
      o03 := o4
      o23 := o5
      o12 := o6
      o32 := o7
      e00 := e0
      e20 := e1
      e02 := e2
      e22 := e3
      e11 := e4
      e31 := e5
      e13 := e6
      e33 := e7 }
  | _, _ => blank

/-- The complete constructive configuration search tree. -/
def allData : List FourData :=
  oddRows.flatMap (fun o => (evenRows o).map (mkData o))

#eval allData.length

end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy


namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
namespace FourData

lemma oddRow_spec {o : List ℤ} (ho : o ∈ oddRows) :
    List.Forall₂ (fun b a => b ∈ a) o (List.replicate 8 oddValues) := by
  exact (mem_cartesian _ _).mp (by simpa [oddRows] using ho)

lemma evenDomains_length {o : List ℤ} (ho : o.length = 8) :
    (evenDomains o).length = 8 := by
  match o, ho with
  | [_, _, _, _, _, _, _, _], _ => rfl

lemma evenRow_spec {o e : List ℤ} (ho : o.length = 8) (he : e ∈ evenRows o) :
    List.Forall₂ (fun b a => b ∈ a) e (evenDomains o) := by
  exact (mem_cartesian _ _).mp (by simpa [evenRows] using he)

lemma allCenters_of_mem_allData {d : FourData} (hd : d ∈ allData) :
    AllCentersValid d := by
  rcases List.mem_flatMap.mp hd with ⟨o, ho, hd⟩
  rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
  have hos := oddRow_spec ho
  have holen : o.length = 8 := by simpa using hos.length_eq
  have hes := evenRow_spec holen he
  have helen : e.length = 8 := hes.length_eq.trans (evenDomains_length holen)
  match o, holen with
  | [o0, o1, o2, o3, o4, o5, o6, o7], _ =>
    match e, helen with
    | [e0, e1, e2, e3, e4, e5, e6, e7], _ =>
      simp [evenDomains, choices] at hes
      rcases hes with
        ⟨⟨_, h0, h000, h001, h002, h003⟩,
          ⟨_, h010, h011, h012, h013⟩,
          ⟨_, h020, h021, h022, h023⟩,
          ⟨_, h030, h031, h032, h033⟩,
          ⟨_, h040, h041, h042, h043⟩,
          ⟨_, h050, h051, h052, h053⟩,
          ⟨_, h060, h061, h062, h063⟩,
          ⟨_, h070, h071, h072, h073⟩⟩
      exact ⟨h0, ⟨h000, h001, h002, h003⟩, ⟨h010, h011, h012, h013⟩,
        ⟨h020, h021, h022, h023⟩, ⟨h030, h031, h032, h033⟩,
        ⟨h040, h041, h042, h043⟩, ⟨h050, h051, h052, h053⟩,
        ⟨h060, h061, h062, h063⟩, ⟨h070, h071, h072, h073⟩⟩

/-- Search-tree soundness: every generated datum represents an actual height. -/
lemma valid_of_mem_allData {d : FourData} (hd : d ∈ allData) : Valid d :=
  valid_of_allCenters d (allCenters_of_mem_allData hd)

end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy


namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
namespace FourData

/-- Existence of a discrete unit-step path between two integer values. -/
def StepsFrom (a : ℤ) : ℤ → ℕ → Prop
  | b, 0 => a = b
  | b, n + 1 => ∃ c, |a - c| = 1 ∧ StepsFrom c b n

lemma abs_sub_le_steps (n : ℕ) : ∀ a b, StepsFrom a b n → |b-a| ≤ (n : ℤ) := by
  induction n with
  | zero =>
    intro a b h
    cases h
    simp
  | succ n ih =>
    intro a b h
    rcases h with ⟨c, hac, hcb⟩
    have hb := ih c b hcb
    calc
      |b-a| ≤ |b-c| + |c-a| := abs_sub_le _ _ _
      _ ≤ (n : ℤ) + 1 := by rw [abs_sub_comm] at hac; omega

lemma odd_mem_of_steps {n : ℕ} {a b : ℤ} (hs : StepsFrom a b n)
    (h0 : a = 0) (hn : n ≤ 5) (hp : b % 2 = 1) : b ∈ oddValues := by
  have hb := abs_sub_le_steps n a b hs
  subst a
  rw [sub_zero] at hb
  have hbound : |b| ≤ 5 := hb.trans (by exact_mod_cast hn)
  have hb' := abs_le.mp hbound
  simp only [oddValues, List.mem_cons]
  omega

lemma candidate_mem_of_steps {n : ℕ} {a b : ℤ} (hs : StepsFrom a b n)
    (h0 : a = 0) (hn : n ≤ 6) : b ∈ candidateValues := by
  have hb := abs_sub_le_steps n a b hs
  subst a
  rw [sub_zero] at hb
  have hbound : |b| ≤ 6 := hb.trans (by exact_mod_cast hn)
  have hb' := abs_le.mp hbound
  simp only [candidateValues, List.mem_cons]
  omega

lemma steps_stop (a : ℤ) : StepsFrom a a 0 := by
  exact rfl

lemma steps_cons (h : TorusHeight 4) (p q : Lattice) (hpq : Adjacent p q)
    {n : ℕ} {r : Lattice} (tail : StepsFrom (h.1.1 q) (h.1.1 r) n) :
    StepsFrom (h.1.1 p) (h.1.1 r) (n + 1) := by
  refine ⟨h.1.1 q, h.1.2.2 p q hpq, ?_⟩
  exact tail

lemma steps_east (h : TorusHeight 4) (p : Lattice) :
    StepsFrom (h.1.1 p) (h.1.1 (p + (1, 0))) 1 := by
  exact steps_cons h p (p + (1, 0)) (Or.inl rfl) (steps_stop (h.1.1 (p + (1, 0))))

lemma steps_north (h : TorusHeight 4) (p : Lattice) :
    StepsFrom (h.1.1 p) (h.1.1 (p + (0, 1))) 1 := by
  exact steps_cons h p (p + (0, 1)) (Or.inr (Or.inr (Or.inl rfl)))
    (steps_stop (h.1.1 (p + (0, 1))))

lemma steps_trans {n m : ℕ} {a b c : ℤ} (hab : StepsFrom a b n) (hbc : StepsFrom b c m) :
    StepsFrom a c (n + m) := by
  induction n generalizing a with
  | zero => cases hab; simpa using hbc
  | succ n ih =>
    rcases hab with ⟨d, had, hdb⟩
    rw [show n + 1 + m = (n + m) + 1 by omega]
    change ∃ d, |a-d| = 1 ∧ StepsFrom d c (n + m)
    exact ⟨d, had, ih hdb⟩

lemma steps_east_of_steps {n : ℕ} (h : TorusHeight 4) (p q : Lattice)
    (hs : StepsFrom (h.1.1 q) (h.1.1 p) n) :
    StepsFrom (h.1.1 q) (h.1.1 (p + (1, 0))) (n + 1) :=
  steps_trans hs (steps_east h p)

lemma steps_north_of_steps {n : ℕ} (h : TorusHeight 4) (p q : Lattice)
    (hs : StepsFrom (h.1.1 q) (h.1.1 p) n) :
    StepsFrom (h.1.1 q) (h.1.1 (p + (0, 1))) (n + 1) :=
  steps_trans hs (steps_north h p)

end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy


namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
namespace FourData

lemma steps_o10 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (1, 0)) 1 := by
  have s0 := steps_east_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  simpa [Prod.zero_eq_mk] using s0

lemma steps_o30 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (3, 0)) 3 := by
  have s0 := steps_east_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  have s1 := steps_east_of_steps h (1, 0) (0, 0) (s0)
  have s2 := steps_east_of_steps h (2, 0) (0, 0) (s1)
  simpa [Prod.zero_eq_mk] using s2

lemma steps_o01 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (0, 1)) 1 := by
  have s0 := steps_north_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  simpa [Prod.zero_eq_mk] using s0

lemma steps_o21 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (2, 1)) 3 := by
  have s0 := steps_east_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  have s1 := steps_east_of_steps h (1, 0) (0, 0) (s0)
  have s2 := steps_north_of_steps h (2, 0) (0, 0) (s1)
  simpa [Prod.zero_eq_mk] using s2

lemma steps_o03 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (0, 3)) 3 := by
  have s0 := steps_north_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  have s1 := steps_north_of_steps h (0, 1) (0, 0) (s0)
  have s2 := steps_north_of_steps h (0, 2) (0, 0) (s1)
  simpa [Prod.zero_eq_mk] using s2

lemma steps_o23 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (2, 3)) 5 := by
  have s0 := steps_east_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  have s1 := steps_east_of_steps h (1, 0) (0, 0) (s0)
  have s2 := steps_north_of_steps h (2, 0) (0, 0) (s1)
  have s3 := steps_north_of_steps h (2, 1) (0, 0) (s2)
  have s4 := steps_north_of_steps h (2, 2) (0, 0) (s3)
  simpa [Prod.zero_eq_mk] using s4

lemma steps_o12 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (1, 2)) 3 := by
  have s0 := steps_east_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  have s1 := steps_north_of_steps h (1, 0) (0, 0) (s0)
  have s2 := steps_north_of_steps h (1, 1) (0, 0) (s1)
  simpa [Prod.zero_eq_mk] using s2

lemma steps_o32 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (3, 2)) 5 := by
  have s0 := steps_east_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  have s1 := steps_east_of_steps h (1, 0) (0, 0) (s0)
  have s2 := steps_east_of_steps h (2, 0) (0, 0) (s1)
  have s3 := steps_north_of_steps h (3, 0) (0, 0) (s2)
  have s4 := steps_north_of_steps h (3, 1) (0, 0) (s3)
  simpa [Prod.zero_eq_mk] using s4

lemma steps_e20 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (2, 0)) 2 := by
  have s0 := steps_east_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  have s1 := steps_east_of_steps h (1, 0) (0, 0) (s0)
  simpa [Prod.zero_eq_mk] using s1

lemma steps_e02 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (0, 2)) 2 := by
  have s0 := steps_north_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  have s1 := steps_north_of_steps h (0, 1) (0, 0) (s0)
  simpa [Prod.zero_eq_mk] using s1

lemma steps_e22 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (2, 2)) 4 := by
  have s0 := steps_east_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  have s1 := steps_east_of_steps h (1, 0) (0, 0) (s0)
  have s2 := steps_north_of_steps h (2, 0) (0, 0) (s1)
  have s3 := steps_north_of_steps h (2, 1) (0, 0) (s2)
  simpa [Prod.zero_eq_mk] using s3

lemma steps_e11 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (1, 1)) 2 := by
  have s0 := steps_east_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  have s1 := steps_north_of_steps h (1, 0) (0, 0) (s0)
  simpa [Prod.zero_eq_mk] using s1

lemma steps_e31 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (3, 1)) 4 := by
  have s0 := steps_east_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  have s1 := steps_east_of_steps h (1, 0) (0, 0) (s0)
  have s2 := steps_east_of_steps h (2, 0) (0, 0) (s1)
  have s3 := steps_north_of_steps h (3, 0) (0, 0) (s2)
  simpa [Prod.zero_eq_mk] using s3

lemma steps_e13 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (1, 3)) 4 := by
  have s0 := steps_east_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  have s1 := steps_north_of_steps h (1, 0) (0, 0) (s0)
  have s2 := steps_north_of_steps h (1, 1) (0, 0) (s1)
  have s3 := steps_north_of_steps h (1, 2) (0, 0) (s2)
  simpa [Prod.zero_eq_mk] using s3

lemma steps_e33 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (3, 3)) 6 := by
  have s0 := steps_east_of_steps h (0, 0) (0, 0) (steps_stop (h.1.1 0))
  have s1 := steps_east_of_steps h (1, 0) (0, 0) (s0)
  have s2 := steps_east_of_steps h (2, 0) (0, 0) (s1)
  have s3 := steps_north_of_steps h (3, 0) (0, 0) (s2)
  have s4 := steps_north_of_steps h (3, 1) (0, 0) (s3)
  have s5 := steps_north_of_steps h (3, 2) (0, 0) (s4)
  simpa [Prod.zero_eq_mk] using s5

lemma odd_o10 (h : TorusHeight 4) : h.1.1 (1, 0) ∈ oddValues := by
  apply odd_mem_of_steps (steps_o10 h) h.1.2.1 (by decide)
  have hm := height_modEq_two h.1.2.1 h.1.2.2 ((1, 0) : Lattice)
  change h.1.1 (1, 0) % 2 = ((1 : ℤ) + (0 : ℤ)) % 2 at hm
  norm_num at hm ⊢
  exact hm

lemma odd_o30 (h : TorusHeight 4) : h.1.1 (3, 0) ∈ oddValues := by
  apply odd_mem_of_steps (steps_o30 h) h.1.2.1 (by decide)
  have hm := height_modEq_two h.1.2.1 h.1.2.2 ((3, 0) : Lattice)
  change h.1.1 (3, 0) % 2 = ((3 : ℤ) + (0 : ℤ)) % 2 at hm
  norm_num at hm ⊢
  exact hm

lemma odd_o01 (h : TorusHeight 4) : h.1.1 (0, 1) ∈ oddValues := by
  apply odd_mem_of_steps (steps_o01 h) h.1.2.1 (by decide)
  have hm := height_modEq_two h.1.2.1 h.1.2.2 ((0, 1) : Lattice)
  change h.1.1 (0, 1) % 2 = ((0 : ℤ) + (1 : ℤ)) % 2 at hm
  norm_num at hm ⊢
  exact hm

lemma odd_o21 (h : TorusHeight 4) : h.1.1 (2, 1) ∈ oddValues := by
  apply odd_mem_of_steps (steps_o21 h) h.1.2.1 (by decide)
  have hm := height_modEq_two h.1.2.1 h.1.2.2 ((2, 1) : Lattice)
  change h.1.1 (2, 1) % 2 = ((2 : ℤ) + (1 : ℤ)) % 2 at hm
  norm_num at hm ⊢
  exact hm

lemma odd_o03 (h : TorusHeight 4) : h.1.1 (0, 3) ∈ oddValues := by
  apply odd_mem_of_steps (steps_o03 h) h.1.2.1 (by decide)
  have hm := height_modEq_two h.1.2.1 h.1.2.2 ((0, 3) : Lattice)
  change h.1.1 (0, 3) % 2 = ((0 : ℤ) + (3 : ℤ)) % 2 at hm
  norm_num at hm ⊢
  exact hm

lemma odd_o23 (h : TorusHeight 4) : h.1.1 (2, 3) ∈ oddValues := by
  apply odd_mem_of_steps (steps_o23 h) h.1.2.1 (by decide)
  have hm := height_modEq_two h.1.2.1 h.1.2.2 ((2, 3) : Lattice)
  change h.1.1 (2, 3) % 2 = ((2 : ℤ) + (3 : ℤ)) % 2 at hm
  norm_num at hm ⊢
  exact hm

lemma odd_o12 (h : TorusHeight 4) : h.1.1 (1, 2) ∈ oddValues := by
  apply odd_mem_of_steps (steps_o12 h) h.1.2.1 (by decide)
  have hm := height_modEq_two h.1.2.1 h.1.2.2 ((1, 2) : Lattice)
  change h.1.1 (1, 2) % 2 = ((1 : ℤ) + (2 : ℤ)) % 2 at hm
  norm_num at hm ⊢
  exact hm

lemma odd_o32 (h : TorusHeight 4) : h.1.1 (3, 2) ∈ oddValues := by
  apply odd_mem_of_steps (steps_o32 h) h.1.2.1 (by decide)
  have hm := height_modEq_two h.1.2.1 h.1.2.2 ((3, 2) : Lattice)
  change h.1.1 (3, 2) % 2 = ((3 : ℤ) + (2 : ℤ)) % 2 at hm
  norm_num at hm ⊢
  exact hm

end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy


namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
namespace FourData

lemma steps_e00 (h : TorusHeight 4) :
    StepsFrom (h.1.1 0) (h.1.1 (0, 0)) 0 := by
  exact steps_stop _

lemma choices_mem_of_steps {n : ℕ} {a b : ℤ} (hs : StepsFrom a b n)
    (h0 : a = 0) (hn : n ≤ 6) {c d e f : ℤ}
    (hc : |b-c| = 1) (hd : |b-d| = 1) (he : |b-e| = 1) (hf : |b-f| = 1) :
    b ∈ choices c d e f := by
  simp only [choices, List.mem_filter]
  refine ⟨candidate_mem_of_steps hs h0 hn, ?_⟩
  simp [hc, hd, he, hf]

lemma dataOf_edge (h : TorusHeight 4) {v w : Vertex 4} (hvw : DataAdj v w) :
    |(dataOf h).value v - (dataOf h).value w| = 1 :=
  (valid_dataOf h).2 v w hvw

/-- The odd and even rows read off an actual height. -/
def oddList (h : TorusHeight 4) : List ℤ :=
  [h.1.1 (1,0), h.1.1 (3,0), h.1.1 (0,1), h.1.1 (2,1),
    h.1.1 (0,3), h.1.1 (2,3), h.1.1 (1,2), h.1.1 (3,2)]

def evenList (h : TorusHeight 4) : List ℤ :=
  [h.1.1 (0,0), h.1.1 (2,0), h.1.1 (0,2), h.1.1 (2,2),
    h.1.1 (1,1), h.1.1 (3,1), h.1.1 (1,3), h.1.1 (3,3)]

lemma oddList_mem (h : TorusHeight 4) : oddList h ∈ oddRows := by
  apply (mem_cartesian _ _).mpr
  simp only [oddRows, oddList, List.replicate_succ, List.replicate_zero,
    List.forall₂_cons]
  exact ⟨odd_o10 h, odd_o30 h, odd_o01 h, odd_o21 h, odd_o03 h, odd_o23 h,
    odd_o12 h, odd_o32 h, by simp⟩

lemma mkData_odd_even (h : TorusHeight 4) :
    mkData (oddList h) (evenList h) = dataOf h := by
  ext <;> rfl

end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy


namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
namespace FourData

lemma choices_e20 (h : TorusHeight 4) :
    h.1.1 (2, 0) ∈ choices (h.1.1 (1, 0)) (h.1.1 (3, 0)) (h.1.1 (2, 1)) (h.1.1 (2, 3)) := by
  apply choices_mem_of_steps (steps_e20 h) h.1.2.1 (by decide)
  simpa +decide [value, dataOf] using dataOf_edge h (v := (2, 0)) (w := (1, 0)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (2, 0)) (w := (3, 0)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (2, 0)) (w := (2, 1)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (2, 0)) (w := (2, 3)) (by simp +decide [DataAdj])

lemma choices_e02 (h : TorusHeight 4) :
    h.1.1 (0, 2) ∈ choices (h.1.1 (1, 2)) (h.1.1 (3, 2)) (h.1.1 (0, 1)) (h.1.1 (0, 3)) := by
  apply choices_mem_of_steps (steps_e02 h) h.1.2.1 (by decide)
  simpa +decide [value, dataOf] using dataOf_edge h (v := (0, 2)) (w := (1, 2)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (0, 2)) (w := (3, 2)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (0, 2)) (w := (0, 1)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (0, 2)) (w := (0, 3)) (by simp +decide [DataAdj])

lemma choices_e22 (h : TorusHeight 4) :
    h.1.1 (2, 2) ∈ choices (h.1.1 (1, 2)) (h.1.1 (3, 2)) (h.1.1 (2, 1)) (h.1.1 (2, 3)) := by
  apply choices_mem_of_steps (steps_e22 h) h.1.2.1 (by decide)
  simpa +decide [value, dataOf] using dataOf_edge h (v := (2, 2)) (w := (1, 2)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (2, 2)) (w := (3, 2)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (2, 2)) (w := (2, 1)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (2, 2)) (w := (2, 3)) (by simp +decide [DataAdj])

lemma choices_e11 (h : TorusHeight 4) :
    h.1.1 (1, 1) ∈ choices (h.1.1 (0, 1)) (h.1.1 (2, 1)) (h.1.1 (1, 0)) (h.1.1 (1, 2)) := by
  apply choices_mem_of_steps (steps_e11 h) h.1.2.1 (by decide)
  simpa +decide [value, dataOf] using dataOf_edge h (v := (1, 1)) (w := (0, 1)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (1, 1)) (w := (2, 1)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (1, 1)) (w := (1, 0)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (1, 1)) (w := (1, 2)) (by simp +decide [DataAdj])

lemma choices_e31 (h : TorusHeight 4) :
    h.1.1 (3, 1) ∈ choices (h.1.1 (0, 1)) (h.1.1 (2, 1)) (h.1.1 (3, 0)) (h.1.1 (3, 2)) := by
  apply choices_mem_of_steps (steps_e31 h) h.1.2.1 (by decide)
  simpa +decide [value, dataOf] using dataOf_edge h (v := (3, 1)) (w := (0, 1)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (3, 1)) (w := (2, 1)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (3, 1)) (w := (3, 0)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (3, 1)) (w := (3, 2)) (by simp +decide [DataAdj])

lemma choices_e13 (h : TorusHeight 4) :
    h.1.1 (1, 3) ∈ choices (h.1.1 (0, 3)) (h.1.1 (2, 3)) (h.1.1 (1, 0)) (h.1.1 (1, 2)) := by
  apply choices_mem_of_steps (steps_e13 h) h.1.2.1 (by decide)
  simpa +decide [value, dataOf] using dataOf_edge h (v := (1, 3)) (w := (0, 3)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (1, 3)) (w := (2, 3)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (1, 3)) (w := (1, 0)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (1, 3)) (w := (1, 2)) (by simp +decide [DataAdj])

lemma choices_e33 (h : TorusHeight 4) :
    h.1.1 (3, 3) ∈ choices (h.1.1 (0, 3)) (h.1.1 (2, 3)) (h.1.1 (3, 0)) (h.1.1 (3, 2)) := by
  apply choices_mem_of_steps (steps_e33 h) h.1.2.1 (by decide)
  simpa +decide [value, dataOf] using dataOf_edge h (v := (3, 3)) (w := (0, 3)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (3, 3)) (w := (2, 3)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (3, 3)) (w := (3, 0)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (3, 3)) (w := (3, 2)) (by simp +decide [DataAdj])

lemma choices_e00 (h : TorusHeight 4) :
    h.1.1 (0, 0) ∈ choices (h.1.1 (1, 0)) (h.1.1 (3, 0)) (h.1.1 (0, 1)) (h.1.1 (0, 3)) := by
  apply choices_mem_of_steps (steps_e00 h) h.1.2.1 (by decide)
  simpa +decide [value, dataOf] using dataOf_edge h (v := (0, 0)) (w := (1, 0)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (0, 0)) (w := (3, 0)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (0, 0)) (w := (0, 1)) (by simp +decide [DataAdj])
  simpa +decide [value, dataOf] using dataOf_edge h (v := (0, 0)) (w := (0, 3)) (by simp +decide [DataAdj])

lemma origin_mem (h : TorusHeight 4) :
    h.1.1 (0, 0) ∈ (choices (h.1.1 (1, 0)) (h.1.1 (3, 0))
      (h.1.1 (0, 1)) (h.1.1 (0, 3))).filter (· = 0) := by
  simp only [List.mem_filter]
  exact ⟨choices_e00 h, by simpa [Prod.zero_eq_mk] using h.1.2.1⟩

end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy


namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
namespace FourData

/-- Every actual four-torus height occurs in the finite search tree. -/
lemma allData_complete (h : TorusHeight 4) : dataOf h ∈ allData := by
  apply List.mem_flatMap.mpr
  refine ⟨oddList h, oddList_mem h, ?_⟩
  apply List.mem_map.mpr
  refine ⟨evenList h, ?_, mkData_odd_even h⟩
  apply (mem_cartesian _ _).mpr
  simp only [evenDomains, oddList, evenList, List.forall₂_cons]
  exact ⟨origin_mem h, choices_e20 h, choices_e02 h, choices_e22 h,
    choices_e11 h, choices_e31 h, choices_e13 h, choices_e33 h, by simp⟩

end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
