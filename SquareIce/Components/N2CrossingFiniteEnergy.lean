import SquareIce.Components.CrossingFirstMoment

/-!
# Exact finite energy on the two-torus

This module classifies all six normalized periodic heights on the `2 × 2`
zero-winding square-ice torus.  Every selected-spin condition is either
vacuous or the single condition `center h = 0`, which has four realizations.
Consequently the literal `HasPlusBranching` inequality holds with `k = 2` for
arbitrary finite spin cylinders.  The result is transported along the existing
exact height/environment equivalence, not merely stated for a surrogate law.

The final theorems specialize the pre-existing first-pair estimate to the
actual uniform `ZeroWindingEnvironment 2` ensemble.  No general-modulus finite
energy, ordered exploration recursion, multi-pair decay, or DKKLM tail is
claimed here.

No third-party code is used.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators
namespace SquareIce.CrossingFirstMoment.TwoTorus
noncomputable section

def val (b c d : ℤ) (x : Lattice) : ℤ :=
  if vertexMod 2 x = (0, 0) then 0
  else if vertexMod 2 x = (1, 0) then b
  else if vertexMod 2 x = (0, 1) then c else d

lemma val_lip (b c d : ℤ)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (hdb : |d - b| = 1) (hdc : |d - c| = 1) :
    OneLipschitz (val b c d) := by
  intro x y hxy
  rcases hxy with hxy | hxy | hxy | hxy
  · subst y
    unfold val
    rw [vertexMod_add]
    generalize vertexMod 2 x = v
    fin_cases v <;> norm_num [vertexMod, Prod.ext_iff] at *
    all_goals rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all +decide
    all_goals first
      | (rw [show (1 : ℤ) - d = -(d - 1) by ring, abs_neg]; assumption)
      | (rw [show (-1 : ℤ) - d = -(d + 1) by ring, abs_neg]; assumption)
  · subst x
    unfold val
    rw [vertexMod_add]
    generalize vertexMod 2 y = v
    fin_cases v <;> norm_num [vertexMod, Prod.ext_iff] at *
    all_goals rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all +decide
    all_goals first
      | (rw [show (1 : ℤ) - d = -(d - 1) by ring, abs_neg]; assumption)
      | (rw [show (-1 : ℤ) - d = -(d + 1) by ring, abs_neg]; assumption)
  · subst y
    unfold val
    rw [vertexMod_add]
    generalize vertexMod 2 x = v
    fin_cases v <;> norm_num [vertexMod, Prod.ext_iff] at *
    all_goals rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all +decide
    all_goals first
      | (rw [show (1 : ℤ) - d = -(d - 1) by ring, abs_neg]; assumption)
      | (rw [show (-1 : ℤ) - d = -(d + 1) by ring, abs_neg]; assumption)
  · subst x
    unfold val
    rw [vertexMod_add]
    generalize vertexMod 2 y = v
    fin_cases v <;> norm_num [vertexMod, Prod.ext_iff] at *
    all_goals rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all +decide
    all_goals first
      | (rw [show (1 : ℤ) - d = -(d - 1) by ring, abs_neg]; assumption)
      | (rw [show (-1 : ℤ) - d = -(d + 1) by ring, abs_neg]; assumption)

lemma val_zero (b c d : ℤ) : val b c d 0 = 0 := by
  norm_num [val, vertexMod]

lemma val_mod (b c d : ℤ) (x z : Lattice) (hz : vertexMod 2 z = 0) :
    val b c d (x + z) = val b c d x := by
  unfold val
  rw [vertexMod_add, hz, add_zero]

/-- The periodic normalized height determined by three compatible values. -/
def genericHeight (b c d : ℤ)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (hdb : |d - b| = 1) (hdc : |d - c| = 1) : TorusHeight 2 where
  val :=
    { val := val b c d
      property := ⟨val_zero b c d, val_lip b c d hb hc hdb hdc⟩ }
  property x := by
    constructor
    · apply val_mod
      norm_num [vertexMod] <;> decide
    · apply val_mod
      norm_num [vertexMod] <;> decide

lemma genericHeight_apply (b c d : ℤ)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (hdb : |d - b| = 1) (hdc : |d - c| = 1) (x : Lattice) :
    (genericHeight b c d hb hc hdb hdc).1.1 x = val b c d x := rfl

/-- The six possible data triples. -/
inductive Pattern where
  | pp0 | pp2 | mm0 | mm2 | pm0 | mp0
  deriving DecidableEq

namespace Pattern

def b : Pattern → ℤ
  | pp0 | pp2 | pm0 => 1
  | mm0 | mm2 | mp0 => -1

def c : Pattern → ℤ
  | pp0 | pp2 | mp0 => 1
  | mm0 | mm2 | pm0 => -1

def d : Pattern → ℤ
  | pp0 | mm0 | pm0 | mp0 => 0
  | pp2 => 2
  | mm2 => -2

lemma b_pm (p : Pattern) : p.b = 1 ∨ p.b = -1 := by cases p <;> simp [b]
lemma c_pm (p : Pattern) : p.c = 1 ∨ p.c = -1 := by cases p <;> simp [c]
lemma db (p : Pattern) : |p.d - p.b| = 1 := by cases p <;> norm_num [b, d]
lemma dc (p : Pattern) : |p.d - p.c| = 1 := by cases p <;> norm_num [c, d]
end Pattern

/-- A computational enumeration of the six patterns. -/
def patternEquivFinSix : Pattern ≃ Fin 6 where
  toFun
    | .pp0 => 0 | .pp2 => 1 | .mm0 => 2 | .mm2 => 3 | .pm0 => 4 | .mp0 => 5
  invFun
    | 0 => .pp0 | 1 => .pp2 | 2 => .mm0 | 3 => .mm2 | 4 => .pm0 | 5 => .mp0
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

noncomputable instance patternFintype : Fintype Pattern :=
  Fintype.ofEquiv (Fin 6) patternEquivFinSix.symm

/-- All six normalized periodic heights. -/
noncomputable def patternHeight (p : Pattern) : TorusHeight 2 :=
  genericHeight p.b p.c p.d p.b_pm p.c_pm p.db p.dc

lemma patternHeight_b (p : Pattern) : patternHeight p |>.1.1 (1, 0) = p.b := by
  norm_num [patternHeight, genericHeight, val, vertexMod, Pattern.b]
lemma patternHeight_c (p : Pattern) : patternHeight p |>.1.1 (0, 1) = p.c := by
  norm_num [patternHeight, genericHeight, val, vertexMod, Pattern.c]
lemma patternHeight_d (p : Pattern) : patternHeight p |>.1.1 (1, 1) = p.d := by
  norm_num [patternHeight, genericHeight, val, vertexMod, Pattern.d]

lemma patternHeight_injective : Function.Injective patternHeight := by
  intro p q hpq
  have hb := congrArg (fun h : TorusHeight 2 => h.1.1 (1, 0)) hpq
  have hc := congrArg (fun h : TorusHeight 2 => h.1.1 (0, 1)) hpq
  have hd := congrArg (fun h : TorusHeight 2 => h.1.1 (1, 1)) hpq
  rw [patternHeight_b, patternHeight_b] at hb
  rw [patternHeight_c, patternHeight_c] at hc
  rw [patternHeight_d, patternHeight_d] at hd
  cases p <;> cases q <;> simp_all [Pattern.b, Pattern.c, Pattern.d]

lemma height_eq_generic (h : TorusHeight 2) :
    ∃ b c d hb hc hdb hdc, genericHeight b c d hb hc hdb hdc = h := by
  let b := h.1.1 (1, 0)
  let c := h.1.1 (0, 1)
  let d := h.1.1 (1, 1)
  have hb0 := h.1.2.2 0 (1, 0) (Or.inl rfl)
  have hc0 := h.1.2.2 0 (0, 1) (Or.inr (Or.inr (Or.inl rfl)))
  have hdb0 := h.1.2.2 (1, 0) (1, 1) (Or.inr (Or.inr (Or.inl rfl)))
  have hdc0 := h.1.2.2 (0, 1) (1, 1) (Or.inl rfl)
  rw [h.1.2.1, zero_sub, abs_neg] at hb0 hc0
  rw [abs_sub_comm] at hdb0 hdc0
  have hb : b = 1 ∨ b = -1 := (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hb0
  have hc : c = 1 ∨ c = -1 := (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hc0
  have hdb : |d - b| = 1 := hdb0
  have hdc : |d - c| = 1 := hdc0
  refine ⟨b, c, d, hb, hc, hdb, hdc, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change val b c d x = h.1.1 x
  calc
    val b c d x = val b c d (planeRepresentative (vertexMod 2 x)) := by
      unfold val
      rw [vertexMod_planeRepresentative]
    _ = h.1.1 (planeRepresentative (vertexMod 2 x)) := by
      generalize vertexMod 2 x = v
      unfold val
      rw [vertexMod_planeRepresentative]
      have h00 : planeRepresentative (0 : Vertex 2) = (0, 0) := by
        apply Prod.ext <;> decide
      have h01 : planeRepresentative ((0, 1) : Vertex 2) = (0, 1) := by
        apply Prod.ext <;> decide
      have h10 : planeRepresentative ((1, 0) : Vertex 2) = (1, 0) := by
        apply Prod.ext <;> decide
      have h11 : planeRepresentative ((1, 1) : Vertex 2) = (1, 1) := by
        apply Prod.ext <;> decide
      fin_cases v
      · change 0 = h.1.1 (planeRepresentative (0 : Vertex 2))
        rw [h00]
        simpa only [Prod.mk_zero_zero] using h.1.2.1.symm
      · change c = h.1.1 (planeRepresentative ((0, 1) : Vertex 2))
        rw [h01]
      · change b = h.1.1 (planeRepresentative ((1, 0) : Vertex 2))
        rw [h10]
      · change d = h.1.1 (planeRepresentative ((1, 1) : Vertex 2))
        rw [h11]
    _ = h.1.1 x := torusHeight_apply_of_vertexMod_eq 2
      (vertexMod_planeRepresentative (vertexMod 2 x))

lemma height_eq_pattern (h : TorusHeight 2) : ∃ p, patternHeight p = h := by
  obtain ⟨b, c, d, hb, hc, hdb, hdc, heq⟩ := height_eq_generic h
  rcases hb with rfl | rfl
  · rcases hc with rfl | rfl
    · have hb' : d - 1 = 1 ∨ d - 1 = -1 :=
        (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hdb
      have hc' : d - 1 = 1 ∨ d - 1 = -1 :=
        (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hdc
      have hd : d = 0 ∨ d = 2 := by omega
      rcases hd with rfl | rfl
      · exact ⟨.pp0, by simpa [patternHeight, Pattern.b, Pattern.c, Pattern.d] using heq⟩
      · exact ⟨.pp2, by simpa [patternHeight, Pattern.b, Pattern.c, Pattern.d] using heq⟩
    · have hb' : d - 1 = 1 ∨ d - 1 = -1 :=
        (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hdb
      have hc' : d - (-1) = 1 ∨ d - (-1) = -1 :=
        (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hdc
      have hd : d = 0 := by omega
      subst d
      exact ⟨.pm0, by simpa [patternHeight, Pattern.b, Pattern.c, Pattern.d] using heq⟩
  · rcases hc with rfl | rfl
    · have hb' : d - (-1) = 1 ∨ d - (-1) = -1 :=
        (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hdb
      have hc' : d - 1 = 1 ∨ d - 1 = -1 :=
        (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hdc
      have hd : d = 0 := by omega
      subst d
      exact ⟨.mp0, by simpa [patternHeight, Pattern.b, Pattern.c, Pattern.d] using heq⟩
    · have hb' : d - (-1) = 1 ∨ d - (-1) = -1 :=
        (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hdb
      have hc' : d - (-1) = 1 ∨ d - (-1) = -1 :=
        (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hdc
      have hd : d = 0 ∨ d = -2 := by omega
      rcases hd with rfl | rfl
      · exact ⟨.mm0, by simpa [patternHeight, Pattern.b, Pattern.c, Pattern.d] using heq⟩
      · exact ⟨.mm2, by simpa [patternHeight, Pattern.b, Pattern.c, Pattern.d] using heq⟩

noncomputable def torusHeightTwoEquiv : TorusHeight 2 ≃ Pattern :=
  Equiv.ofBijective patternHeight ⟨patternHeight_injective, height_eq_pattern⟩ |>.symm

lemma card_torusHeightTwo : Fintype.card (TorusHeight 2) = 6 := by
  rw [Fintype.card_congr torusHeightTwoEquiv]
  simpa using Fintype.card_congr patternEquivFinSix

open SquareIce.CrossingFirstMoment

/-- The unique nonconstant selected-spin condition on the two-torus. -/
def center (h : TorusHeight 2) : ℤ := h.1.1 (1, 1)

lemma two_dvd_of_intCast_eq_zero {a : ℤ} (ha : (a : ZMod 2) = 0) : 2 ∣ a :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha

lemma two_dvd_sub_one_of_intCast_eq_one {a : ℤ} (ha : (a : ZMod 2) = 1) :
    2 ∣ a - 1 := by
  apply two_dvd_of_intCast_eq_zero (a := a - 1)
  simp [ha]

lemma even_face_of_mod_eq {u : Lattice} {a b : ZMod 2}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hs : (a = b))
    (hu : vertexMod 2 u = (a, b)) : EvenFace u := by
  have hx : (u.1 : ZMod 2) = a := congrArg Prod.fst hu
  have hy : (u.2 : ZMod 2) = b := congrArg Prod.snd hu
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · have hx0 := two_dvd_of_intCast_eq_zero hx
    have hy0 := two_dvd_of_intCast_eq_zero hy
    rcases hx0 with ⟨a, ha⟩; rcases hy0 with ⟨b, hb⟩
    exact ⟨a + b, by simp [EvenFace] at *; omega⟩
  · simp at hs
  · simp at hs
  · have hx0 := two_dvd_sub_one_of_intCast_eq_one hx
    have hy0 := two_dvd_sub_one_of_intCast_eq_one hy
    rcases hx0 with ⟨a, ha⟩; rcases hy0 with ⟨b, hb⟩
    exact ⟨a + b + 1, by simp [EvenFace] at *; omega⟩

lemma odd_face_of_mod_ne {u : Lattice} {a b : ZMod 2}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hs : a ≠ b)
    (hu : vertexMod 2 u = (a, b)) : OddFace u := by
  have hx : (u.1 : ZMod 2) = a := congrArg Prod.fst hu
  have hy : (u.2 : ZMod 2) = b := congrArg Prod.snd hu
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hs rfl).elim
  · have hx0 := two_dvd_of_intCast_eq_zero hx
    have hy0 := two_dvd_sub_one_of_intCast_eq_one hy
    rcases hx0 with ⟨a, ha⟩; rcases hy0 with ⟨b, hb⟩
    exact ⟨a + b, by simp [OddFace] at *; omega⟩
  · have hx0 := two_dvd_sub_one_of_intCast_eq_one hx
    have hy0 := two_dvd_of_intCast_eq_zero hy
    rcases hx0 with ⟨a, ha⟩; rcases hy0 with ⟨b, hb⟩
    exact ⟨a + b, by simp [OddFace] at *; omega⟩
  · exact (hs rfl).elim

/-- Even spins on the two-torus are either identically plus or exactly the
condition that the `(1,1)` height vanishes. -/
lemma spin_dichotomy (u : Lattice) :
    (∀ h : TorusHeight 2, EvenFace u → evenSpin h.1.1 u = 1) ∨
    (∀ h : TorusHeight 2,
      (EvenFace u → evenSpin h.1.1 u = 1) ↔ center h = 0) := by
  generalize hvm : vertexMod 2 u = v
  fin_cases v
  · left
    intro h _he
    obtain ⟨p, rfl⟩ := height_eq_pattern h
    simp_all +decide [evenSpin, signPow, val, patternHeight, genericHeight, hvm]
  · left
    intro h he
    have hn : ¬ EvenFace u := not_evenFace_of_oddFace
      (odd_face_of_mod_ne (a := (0 : ZMod 2)) (b := 1)
        (by decide) (by decide) (by decide) hvm)
    exact (hn he).elim
  · left
    intro h he
    have hn : ¬ EvenFace u := not_evenFace_of_oddFace
      (odd_face_of_mod_ne (a := (1 : ZMod 2)) (b := 0)
        (by decide) (by decide) (by decide) hvm)
    exact (hn he).elim
  · right
    intro h
    obtain ⟨p, rfl⟩ := height_eq_pattern h
    have he : EvenFace u := even_face_of_mod_eq (a := (1 : ZMod 2)) (b := 1)
      (by decide) (by decide) rfl hvm
    cases p <;>
      simp_all +decide [center, evenSpin, signPow, val, patternHeight,
        genericHeight, Pattern.b, Pattern.c, Pattern.d, hvm, he]

lemma heightTwoEquiv_pattern (p : Pattern) :
    torusHeightTwoEquiv (patternHeight p) = p := by
  exact (Equiv.ofBijective patternHeight
    ⟨patternHeight_injective, height_eq_pattern⟩).symm_apply_apply p

lemma pattern_heightTwoEquiv (h : TorusHeight 2) :
    patternHeight (torusHeightTwoEquiv h) = h := by
  exact (Equiv.ofBijective patternHeight
    ⟨patternHeight_injective, height_eq_pattern⟩).apply_symm_apply h

/-- The four zero-center heights. -/
noncomputable def centerZeroEquiv : {h : TorusHeight 2 // center h = 0} ≃
    {p : Pattern // p.d = 0} :=
  torusHeightTwoEquiv.subtypeEquiv (fun h => by
    rw [← patternHeight_d (torusHeightTwoEquiv h), pattern_heightTwoEquiv]
    rfl)

lemma card_center_zero : Fintype.card {h : TorusHeight 2 // center h = 0} = 4 := by
  rw [Fintype.card_congr centerZeroEquiv]
  decide +kernel

lemma card_filter_center_zero :
    (Finset.univ.filter (fun h : TorusHeight 2 => center h = 0)).card = 4 := by
  simpa only [Fintype.card_subtype] using card_center_zero

/-- The nonvacuous actual spin-cylinder branching inequality on the two-torus. -/
lemma hasPlusBranching_two {ι : Type*} [Fintype ι] (u : ι → Lattice) :
    HasPlusBranching (fun (h : TorusHeight 2) (i : ι) =>
      EvenFace (u i) → evenSpin h.1.1 (u i) = 1) 2 := by
  classical
  intro s i _hi
  let p : TorusHeight 2 → ι → Prop := fun h j =>
    EvenFace (u j) → evenSpin h.1.1 (u j) = 1
  rw [← plusSet_insert]
  by_cases hforce : ∀ h : TorusHeight 2, (∀ j ∈ s, p h j) → p h i
  · have heq : plusSet p (insert i s) = plusSet p s := by
      ext h
      simp only [mem_plusSet, Finset.mem_insert]
      constructor
      · intro hh j hj; exact hh j (Or.inr hj)
      · intro hh j hj
        rcases hj with rfl | hj
        · exact hforce h (fun k hk => hh k hk)
        · exact hh j hj
    rw [heq]
    change (plusSet p s).card ≤ 2 * (plusSet p s).card
    omega
  · have hiCenter : ∀ h : TorusHeight 2, p h i ↔ center h = 0 := by
      rcases spin_dichotomy (u i) with htriv | hc
      · exact (hforce (fun h _ => htriv h)).elim
      · exact hc
    have hsnot : ¬ ∃ j ∈ s, ∀ h : TorusHeight 2, p h j ↔ center h = 0 := by
      rintro ⟨j, hj, hc⟩
      apply hforce
      intro h hh
      exact (hiCenter h).mpr ((hc h).mp (hh j hj))
    have hs_univ : plusSet p s = Finset.univ := by
      ext h
      simp only [mem_plusSet, Finset.mem_univ, iff_true]
      intro j hj
      rcases spin_dichotomy (u j) with htriv | hc
      · exact htriv h
      · exact (hsnot ⟨j, hj, hc⟩).elim
    have hi_set : plusSet p (insert i s) =
        Finset.univ.filter (fun h : TorusHeight 2 => center h = 0) := by
      ext h
      simp only [mem_plusSet, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hh
        rw [← hiCenter h]
        exact hh i (Or.inl rfl)
      · intro hc j hj
        rcases hj with rfl | hj
        · exact (hiCenter h).mpr hc
        · have hh : ∀ k ∈ s, p h k := by
            have hm : h ∈ plusSet p s := by rw [hs_univ]; exact Finset.mem_univ h
            exact (mem_plusSet.mp hm)
          exact hh j hj
    rw [hs_univ, hi_set, Finset.card_univ, card_torusHeightTwo,
      card_filter_center_zero]
    norm_num

/-- Transport of cardinal branching through an actual finite equivalence. -/
lemma hasPlusBranching_equiv {Ω Ω' ι : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (p : Ω' → ι → Prop) (hp : HasPlusBranching p 2) :
    HasPlusBranching (fun ω i => p (e ω) i) 2 := by
  classical
  intro s i hi
  have hcard (t : Finset ι) :
      (plusSet (fun ω j => p (e ω) j) t).card = (plusSet p t).card := by
    have heq : plusSet (fun ω j => p (e ω) j) t =
        (plusSet p t).map e.symm.toEmbedding := by
      ext ω
      simp only [mem_plusSet, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hh
        exact ⟨e ω, hh, e.symm_apply_apply ω⟩
      · rintro ⟨θ, hθ, rfl⟩ j hj
        simpa using hθ j hj
    rw [heq, Finset.card_map]
  have hb := hp s i hi
  rw [← plusSet_insert] at hb ⊢
  rw [hcard, hcard]
  exact hb

/-- Literal uniform zero-winding square ice on the `2 × 2` torus has constant
`k = 2` for every literal left-boundary plus-spin cylinder. -/
theorem zeroWinding_two_leftBoundaryPlusBranching (x : Lattice) (n : ℕ) :
    LeftBoundaryPlusBranching
      (fun ω : ZeroWindingEnvironment 2 => normalizedHeight (periodicLift ω.1))
      x n 2 := by
  change HasPlusBranching (fun
    (ω : ZeroWindingEnvironment 2)
    (i : {u // u ∈ eastLeftBoundary x n}) =>
      EvenFace i.1 →
        evenSpin ((zeroWindingHeightEquiv 2 ω).1.1) i.1 = 1) 2
  apply hasPlusBranching_equiv (zeroWindingHeightEquiv 2)
    (fun (h : TorusHeight 2) (i : {u // u ∈ eastLeftBoundary x n}) =>
      EvenFace i.1 → evenSpin h.1.1 i.1 = 1)
  exact hasPlusBranching_two (fun (i : {u // u ∈ eastLeftBoundary x n}) => i.1)

noncomputable instance zeroWinding_two_nonempty : Nonempty (ZeroWindingEnvironment 2) := by
  refine ⟨⟨checkerEnvironment 2, ?_⟩⟩
  simpa using (checker_zeroWinding (m := 1))

open Classical

/-- The actual finite-volume bound, uniformly in the number `m` of pairs. -/
theorem zeroWinding_two_expect_alternating_le_one_sub_inv_pow
    (x : Lattice) (n m : ℕ) (hm : 1 ≤ m) :
    (𝔼 ω : ZeroWindingEnvironment 2,
      if AlternatingEastCrossingCountAtLeast
        (normalizedHeight (periodicLift ω.1)) x n (2 * m)
      then (1 : ℝ) else 0) ≤ 1 - ((2 : ℝ) ^ (48 * n + 1))⁻¹ := by
  exact zeroWinding_expect_alternating_le_one_sub_inv_pow 2 x n m 2 hm
    (zeroWinding_two_leftBoundaryPlusBranching x n)

/-- In particular the first-pair probability is strictly smaller than one in
the actual `2 × 2` zero-winding square-ice ensemble. -/
theorem zeroWinding_two_expect_alternating_lt_one
    (x : Lattice) (n m : ℕ) (hm : 1 ≤ m) :
    (𝔼 ω : ZeroWindingEnvironment 2,
      if AlternatingEastCrossingCountAtLeast
        (normalizedHeight (periodicLift ω.1)) x n (2 * m)
      then (1 : ℝ) else 0) < 1 := by
  exact zeroWinding_expect_alternating_lt_one 2 x n m 2 hm (by omega)
    (zeroWinding_two_leftBoundaryPlusBranching x n)

end
end SquareIce.CrossingFirstMoment.TwoTorus
