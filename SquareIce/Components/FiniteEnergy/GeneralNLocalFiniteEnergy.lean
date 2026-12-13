import SquareIce.Components.Crossings.CrossingFirstMoment

/-!
# Local orbit insertion for general zero-winding square-ice tori

At an even face whose four neighbours have a common odd height `a`, the two
admissible heights at that face are `a - 1` and `a + 1`. Replacing the height
on the whole torus orbit of the face by `2 * a - h` interchanges these two
possibilities. This file constructs that operation on the actual
`TorusHeight n` carrier and proves that it reverses the selected even spin.

The operation is local on a torus orbit, leaves every other orbit unchanged,
and is an involution. It therefore pairs the plus and minus configurations in
any orbit-separated plus cylinder. Configurations whose four neighbours are
not equal are frozen and are deliberately not claimed to be paired. No
finite-energy inequality for the full torus ensemble, crossing tail, FKG
property, or independence assertion is included.

No third-party code is used.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy

noncomputable section

local instance generalOrbitPropDecidable1 (p : Prop) : Decidable p := Classical.propDecidable p

/-- All neighbours of the selected torus orbit have one common height. -/
def OrbitUniformNeighbours (n : ℕ) (h : TorusHeight n) (u : Lattice) (a : ℤ) : Prop :=
  ∀ x y : Lattice, Adjacent x y → vertexMod n x = vertexMod n u → h.1.1 y = a

/-- A non-origin torus orbit at which the one-face height insertion is legal. -/
def OrbitFlippableAt (n : ℕ) (h : TorusHeight n) (u : Lattice) (a : ℤ) : Prop :=
  vertexMod n u ≠ vertexMod n 0 ∧ OrbitUniformNeighbours n h u a

/-- Change the height by the local reflection `H ↦ 2a-H` on exactly one torus
orbit. The use of `vertexMod` makes this a periodic plane function by
construction. -/
def orbitFlipFunction (n : ℕ) (h : TorusHeight n) (u : Lattice) (a : ℤ) : Lattice → ℤ :=
  fun x => if vertexMod n x = vertexMod n u then 2 * a - h.1.1 x else h.1.1 x

lemma adjacent_not_same_orbit {n : ℕ} (h : TorusHeight n) {x y u : Lattice}
    (hxy : Adjacent x y)
    (hx : vertexMod n x = vertexMod n u) (hy : vertexMod n y = vertexMod n u) :
    False := by
  have hmod : vertexMod n x = vertexMod n y := hx.trans hy.symm
  have heq : h.1.1 x = h.1.1 y := torusHeight_apply_of_vertexMod_eq n hmod
  have hlip := h.1.2.2 x y hxy
  rw [heq, sub_self, abs_zero] at hlip
  norm_num at hlip

lemma orbitFlipFunction_apply_of_mem {n : ℕ} (h : TorusHeight n) {u : Lattice}
    (a : ℤ) {x : Lattice} (hx : vertexMod n x = vertexMod n u) :
    orbitFlipFunction n h u a x = 2 * a - h.1.1 x := by
  simp [orbitFlipFunction, hx]

lemma orbitFlipFunction_apply_of_not_mem {n : ℕ} (h : TorusHeight n) {u : Lattice}
    (a : ℤ) {x : Lattice} (hx : vertexMod n x ≠ vertexMod n u) :
    orbitFlipFunction n h u a x = h.1.1 x := by
  simp [orbitFlipFunction, hx]

lemma orbitFlipFunction_zero {n : ℕ} (h : TorusHeight n) {u : Lattice}
    (a : ℤ) (hu : vertexMod n u ≠ vertexMod n 0) :
    orbitFlipFunction n h u a 0 = 0 := by
  rw [orbitFlipFunction_apply_of_not_mem h a (Ne.symm hu)]
  exact h.1.2.1

lemma orbitFlipFunction_oneLipschitz {n : ℕ} (h : TorusHeight n) {u : Lattice}
    {a : ℤ} (ha : OrbitUniformNeighbours n h u a) :
    OneLipschitz (orbitFlipFunction n h u a) := by
  intro x y hxy
  by_cases hx : vertexMod n x = vertexMod n u
  · by_cases hy : vertexMod n y = vertexMod n u
    · exact (adjacent_not_same_orbit h hxy hx hy).elim
    · rw [orbitFlipFunction_apply_of_mem h a hx,
        orbitFlipFunction_apply_of_not_mem h a hy, ha x y hxy hx]
      have hlip := h.1.2.2 x y hxy
      rw [ha x y hxy hx] at hlip
      rw [show 2 * a - h.1.1 x - a = -(h.1.1 x - a) by ring, abs_neg]
      exact hlip
  · by_cases hy : vertexMod n y = vertexMod n u
    · rw [orbitFlipFunction_apply_of_not_mem h a hx,
        orbitFlipFunction_apply_of_mem h a hy, ha y x (adjacent_symm hxy) hy]
      have hlip := h.1.2.2 x y hxy
      rw [ha y x (adjacent_symm hxy) hy] at hlip
      rw [show a - (2 * a - h.1.1 y) = h.1.1 y - a by ring]
      rw [abs_sub_comm] at hlip
      exact hlip
    · rw [orbitFlipFunction_apply_of_not_mem h a hx,
        orbitFlipFunction_apply_of_not_mem h a hy]
      exact h.1.2.2 x y hxy

lemma vertexMod_horizontal_period {n : ℕ} (x u : Lattice) :
    vertexMod n (x + ((n : ℤ), 0)) = vertexMod n u ↔ vertexMod n x = vertexMod n u := by
  rw [vertexMod_add]
  have hn : vertexMod n (((n : ℤ), 0)) = 0 := by
    apply Prod.ext <;> simp [vertexMod]
  rw [hn, add_zero]

lemma vertexMod_vertical_period {n : ℕ} (x u : Lattice) :
    vertexMod n (x + (0, (n : ℤ))) = vertexMod n u ↔ vertexMod n x = vertexMod n u := by
  rw [vertexMod_add]
  have hn : vertexMod n ((0, (n : ℤ))) = 0 := by
    apply Prod.ext <;> simp [vertexMod]
  rw [hn, add_zero]

lemma orbitFlipFunction_periodic {n : ℕ} (h : TorusHeight n) {u : Lattice}
    (a : ℤ) (hu : vertexMod n u ≠ vertexMod n 0)
    (ha : OrbitUniformNeighbours n h u a) :
    PeriodicHeight n ⟨orbitFlipFunction n h u a,
      orbitFlipFunction_zero h a hu, orbitFlipFunction_oneLipschitz h ha⟩ := by
  intro x
  constructor
  · change orbitFlipFunction n h u a (x + ((n : ℤ), 0)) = orbitFlipFunction n h u a x
    by_cases hx : vertexMod n x = vertexMod n u
    · rw [orbitFlipFunction_apply_of_mem h a ((vertexMod_horizontal_period x u).2 hx),
        orbitFlipFunction_apply_of_mem h a hx, (h.2 x).1]
    · rw [orbitFlipFunction_apply_of_not_mem h a
          (fun hp => hx ((vertexMod_horizontal_period x u).1 hp)),
        orbitFlipFunction_apply_of_not_mem h a hx, (h.2 x).1]
  · change orbitFlipFunction n h u a (x + (0, (n : ℤ))) = orbitFlipFunction n h u a x
    by_cases hx : vertexMod n x = vertexMod n u
    · rw [orbitFlipFunction_apply_of_mem h a ((vertexMod_vertical_period x u).2 hx),
        orbitFlipFunction_apply_of_mem h a hx, (h.2 x).2]
    · rw [orbitFlipFunction_apply_of_not_mem h a
          (fun hp => hx ((vertexMod_vertical_period x u).1 hp)),
        orbitFlipFunction_apply_of_not_mem h a hx, (h.2 x).2]

/-- The insertion packaged as an actual periodic normalized torus height. -/
def orbitFlipOf {n : ℕ} (h : TorusHeight n) {u : Lattice} {a : ℤ}
    (hf : OrbitFlippableAt n h u a) : TorusHeight n where
  val :=
    { val := orbitFlipFunction n h u a
      property := ⟨orbitFlipFunction_zero h a hf.1,
        orbitFlipFunction_oneLipschitz h hf.2⟩ }
  property := orbitFlipFunction_periodic h a hf.1 hf.2

@[simp] lemma orbitFlipOf_apply {n : ℕ} (h : TorusHeight n) {u : Lattice} {a : ℤ}
    (hf : OrbitFlippableAt n h u a) (x : Lattice) :
    (orbitFlipOf h hf).1.1 x = orbitFlipFunction n h u a x := rfl

/-- A total version which is the identity away from the legal insertion locus. -/
noncomputable def orbitFlip {n : ℕ} (h : TorusHeight n) (u : Lattice) (a : ℤ) :
    TorusHeight n :=
  if hf : OrbitFlippableAt n h u a then orbitFlipOf h hf else h

lemma orbitFlip_of_flippable {n : ℕ} (h : TorusHeight n) {u : Lattice} {a : ℤ}
    (hf : OrbitFlippableAt n h u a) :
    orbitFlip h u a = orbitFlipOf h hf := by
  simp [orbitFlip, hf]

@[simp] lemma orbitFlip_apply_of_mem {n : ℕ} (h : TorusHeight n) {u : Lattice} {a : ℤ}
    (hf : OrbitFlippableAt n h u a) {x : Lattice}
    (hx : vertexMod n x = vertexMod n u) :
    (orbitFlip h u a).1.1 x = 2 * a - h.1.1 x := by
  rw [orbitFlip_of_flippable h hf, orbitFlipOf_apply,
    orbitFlipFunction_apply_of_mem h a hx]

@[simp] lemma orbitFlip_apply_of_not_mem {n : ℕ} (h : TorusHeight n) {u : Lattice}
    {a : ℤ} (hf : OrbitFlippableAt n h u a) {x : Lattice}
    (hx : vertexMod n x ≠ vertexMod n u) :
    (orbitFlip h u a).1.1 x = h.1.1 x := by
  rw [orbitFlip_of_flippable h hf, orbitFlipOf_apply,
    orbitFlipFunction_apply_of_not_mem h a hx]


lemma orbitFlippableAt_orbitFlip {n : ℕ} (h : TorusHeight n) {u : Lattice} {a : ℤ}
    (hf : OrbitFlippableAt n h u a) :
    OrbitFlippableAt n (orbitFlip h u a) u a := by
  refine ⟨hf.1, ?_⟩
  intro x y hxy hx
  by_cases hy : vertexMod n y = vertexMod n u
  · exact (adjacent_not_same_orbit h hxy hx hy).elim
  · rw [orbitFlip_apply_of_not_mem h hf hy]
    exact hf.2 x y hxy hx

lemma orbitFlip_orbitFlip {n : ℕ} (h : TorusHeight n) {u : Lattice} {a : ℤ}
    (hf : OrbitFlippableAt n h u a) :
    orbitFlip (orbitFlip h u a) u a = h := by
  have hf' := orbitFlippableAt_orbitFlip h hf
  apply Subtype.ext
  apply Subtype.ext
  funext x
  by_cases hx : vertexMod n x = vertexMod n u
  · rw [orbitFlip_apply_of_mem _ hf' hx, orbitFlip_apply_of_mem h hf hx]
    ring
  · rw [orbitFlip_apply_of_not_mem _ hf' hx, orbitFlip_apply_of_not_mem h hf hx]

/-- The insertion changes the centre height by two and hence reverses its spin. -/
lemma evenSpin_orbitFlip {n : ℕ} (h : TorusHeight n) {u : Lattice} {a : ℤ}
    (hf : OrbitFlippableAt n h u a) :
    evenSpin (orbitFlip h u a).1.1 u = -evenSpin h.1.1 u := by
  have huv : Adjacent u (u + (1, 0)) := Or.inl rfl
  have ha : h.1.1 (u + (1, 0)) = a := hf.2 u (u + (1, 0)) huv rfl
  have hs := height_step_pm h.1.2.2 huv
  rw [ha] at hs
  unfold evenSpin
  rw [orbitFlip_apply_of_mem h hf rfl]
  rcases hs with hs | hs
  · have hq : (2 * a - h.1.1 u) / 2 = h.1.1 u / 2 + 1 := by omega
    rw [hq, signPow_succ]
  · have hq : (2 * a - h.1.1 u) / 2 = h.1.1 u / 2 - 1 := by omega
    rw [hq, signPow_pred]

lemma evenSpin_orbitFlip_of_not_mem {n : ℕ} (h : TorusHeight n) {u z : Lattice}
    {a : ℤ} (hf : OrbitFlippableAt n h u a)
    (hz : vertexMod n z ≠ vertexMod n u) :
    evenSpin (orbitFlip h u a).1.1 z = evenSpin h.1.1 z := by
  rw [evenSpin, evenSpin, orbitFlip_apply_of_not_mem h hf hz]

/-- The literal selected-spin predicate used in `CrossingFirstMoment`. -/
def SelectedPlus {n : ℕ} {ι : Type*} (u : ι → Lattice) (h : TorusHeight n) (j : ι) : Prop :=
  EvenFace (u j) → evenSpin h.1.1 (u j) = 1

/-- No previously selected face lies in the orbit being changed. -/
def OrbitSeparated (n : ℕ) {ι : Type*} (u : ι → Lattice) (s : Finset ι) (i : ι) : Prop :=
  ∀ j ∈ s, vertexMod n (u j) ≠ vertexMod n (u i)

lemma selectedPlus_orbitFlip {n : ℕ} {ι : Type*} {u : ι → Lattice} {s : Finset ι}
    {i : ι} {a : ℤ} (h : TorusHeight n) (hf : OrbitFlippableAt n h (u i) a)
    (hsep : OrbitSeparated n u s i) {j : ι} (hj : j ∈ s)
    (hh : SelectedPlus u h j) : SelectedPlus u (orbitFlip h (u i) a) j := by
  intro he
  have hz := hsep j hj
  rw [show evenSpin (orbitFlip h (u i) a).1.1 (u j) = evenSpin h.1.1 (u j) from
    evenSpin_orbitFlip_of_not_mem h hf hz]
  exact hh he

lemma mem_plusSet_orbitFlip {n : ℕ} [NeZero n] {ι : Type*} {u : ι → Lattice} {s : Finset ι}
    {i : ι} {a : ℤ} (h : TorusHeight n) (hf : OrbitFlippableAt n h (u i) a)
    (hsep : OrbitSeparated n u s i)
    (hh : h ∈ plusSet (SelectedPlus u) s) :
    orbitFlip h (u i) a ∈ plusSet (SelectedPlus u) s := by
  apply mem_plusSet.mpr
  intro j hj
  exact selectedPlus_orbitFlip h hf hsep hj (mem_plusSet.mp hh j hj)

lemma mem_flippableCylinder_orbitFlip {n : ℕ} [NeZero n] {ι : Type*} {u : ι → Lattice}
    {s : Finset ι} {i : ι} {a : ℤ} (h : TorusHeight n)
    (hf : OrbitFlippableAt n h (u i) a) (hsep : OrbitSeparated n u s i)
    (hh : h ∈ plusSet (SelectedPlus u) s) :
    orbitFlip h (u i) a ∈ plusSet (SelectedPlus u) s ∧
      OrbitFlippableAt n (orbitFlip h (u i) a) (u i) a :=
  ⟨mem_plusSet_orbitFlip h hf hsep hh, orbitFlippableAt_orbitFlip h hf⟩


/-- Members of a plus-cylinder at which the insertion is legal. -/
def flippableCylinder {n : ℕ} [NeZero n] {ι : Type*} (u : ι → Lattice)
    (s : Finset ι) (i : ι) (a : ℤ) : Finset (TorusHeight n) :=
  (plusSet (SelectedPlus u) s).filter (fun h => OrbitFlippableAt n h (u i) a)

/-- The two equal-cardinality sides of the local insertion pairing. -/
def pairedPlus {n : ℕ} [NeZero n] {ι : Type*} (u : ι → Lattice)
    (s : Finset ι) (i : ι) (a : ℤ) : Finset (TorusHeight n) :=
  (flippableCylinder u s i a).filter (fun h => evenSpin h.1.1 (u i) = 1)

def pairedMinus {n : ℕ} [NeZero n] {ι : Type*} (u : ι → Lattice)
    (s : Finset ι) (i : ι) (a : ℤ) : Finset (TorusHeight n) :=
  (flippableCylinder u s i a).filter (fun h => evenSpin h.1.1 (u i) = -1)

@[simp] lemma mem_flippableCylinder {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {a : ℤ} {h : TorusHeight n} :
    h ∈ flippableCylinder u s i a ↔
      h ∈ plusSet (SelectedPlus u) s ∧ OrbitFlippableAt n h (u i) a := by
  simp [flippableCylinder]

@[simp] lemma mem_pairedPlus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {a : ℤ} {h : TorusHeight n} :
    h ∈ pairedPlus u s i a ↔
      h ∈ flippableCylinder u s i a ∧ evenSpin h.1.1 (u i) = 1 := by
  simp [pairedPlus]

@[simp] lemma mem_pairedMinus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {a : ℤ} {h : TorusHeight n} :
    h ∈ pairedMinus u s i a ↔
      h ∈ flippableCylinder u s i a ∧ evenSpin h.1.1 (u i) = -1 := by
  simp [pairedMinus]

lemma orbitFlip_mem_flippableCylinder {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {a : ℤ} (h : TorusHeight n)
    (hh : h ∈ flippableCylinder u s i a) (hsep : OrbitSeparated n u s i) :
    orbitFlip h (u i) a ∈ flippableCylinder u s i a := by
  have hm := mem_flippableCylinder.mp hh
  exact mem_flippableCylinder.mpr
    (mem_flippableCylinder_orbitFlip h hm.2 hsep hm.1)

lemma orbitFlip_mem_pairedPlus_of_pairedMinus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {a : ℤ} (h : TorusHeight n)
    (hh : h ∈ pairedMinus u s i a) (hsep : OrbitSeparated n u s i) :
    orbitFlip h (u i) a ∈ pairedPlus u s i a := by
  have hm := mem_pairedMinus.mp hh
  have hf := (mem_flippableCylinder.mp hm.1).2
  apply mem_pairedPlus.mpr
  refine ⟨orbitFlip_mem_flippableCylinder h hm.1 hsep, ?_⟩
  rw [evenSpin_orbitFlip h hf, hm.2]
  norm_num

lemma orbitFlip_mem_pairedMinus_of_pairedPlus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {a : ℤ} (h : TorusHeight n)
    (hh : h ∈ pairedPlus u s i a) (hsep : OrbitSeparated n u s i) :
    orbitFlip h (u i) a ∈ pairedMinus u s i a := by
  have hm := mem_pairedPlus.mp hh
  have hf := (mem_flippableCylinder.mp hm.1).2
  apply mem_pairedMinus.mpr
  refine ⟨orbitFlip_mem_flippableCylinder h hm.1 hsep, ?_⟩
  rw [evenSpin_orbitFlip h hf, hm.2]

/-- Exact insertion ratio on the legal (non-frozen) part of an actual
zero-winding torus plus-cylinder: plus and minus configurations are equinumerous. -/
theorem card_pairedMinus_eq_pairedPlus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {a : ℤ}
    (hsep : OrbitSeparated n u s i) :
    (pairedMinus (n := n) u s i a).card = (pairedPlus (n := n) u s i a).card := by
  classical
  apply Finset.card_bij (fun h _hh => orbitFlip h (u i) a)
  · intro h hh
    exact orbitFlip_mem_pairedPlus_of_pairedMinus h hh hsep
  · intro b hb c hc heq
    have hfb := (mem_flippableCylinder.mp (mem_pairedMinus.mp hb).1).2
    have hfc := (mem_flippableCylinder.mp (mem_pairedMinus.mp hc).1).2
    calc
      b = orbitFlip (orbitFlip b (u i) a) (u i) a := (orbitFlip_orbitFlip b hfb).symm
      _ = orbitFlip (orbitFlip c (u i) a) (u i) a := by rw [heq]
      _ = c := orbitFlip_orbitFlip c hfc
  · intro b hb
    refine ⟨orbitFlip b (u i) a, orbitFlip_mem_pairedMinus_of_pairedPlus b hb hsep, ?_⟩
    have hfb := (mem_flippableCylinder.mp (mem_pairedPlus.mp hb).1).2
    exact orbitFlip_orbitFlip b hfb

lemma card_flippableCylinder_eq_add {n : ℕ} [NeZero n] {ι : Type*}
    (u : ι → Lattice) (s : Finset ι) (i : ι) (a : ℤ) :
    (flippableCylinder (n := n) u s i a).card =
      (pairedPlus (n := n) u s i a).card + (pairedMinus (n := n) u s i a).card := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not
    (s := flippableCylinder u s i a) (fun h : TorusHeight n => evenSpin h.1.1 (u i) = 1)
  have hnot : (flippableCylinder u s i a).filter
      (fun h : TorusHeight n => ¬ evenSpin h.1.1 (u i) = 1) = pairedMinus u s i a := by
    ext h
    simp only [Finset.mem_filter, mem_pairedMinus]
    constructor
    · rintro ⟨hh, hn⟩
      refine ⟨hh, ?_⟩
      rcases evenSpin_eq_or h.1.1 (u i) with hp | hm
      · exact (hn hp).elim
      · exact hm
    · rintro ⟨hh, hm⟩
      refine ⟨hh, ?_⟩
      rw [hm]
      norm_num
  rw [hnot] at hsum
  exact hsum.symm

/-- Hence exactly half of the legal insertion orbit is plus, with no
normalization or probability measure hidden in the statement. -/
theorem card_flippableCylinder_eq_two_mul_pairedPlus {n : ℕ} [NeZero n] {ι : Type*}
    {u : ι → Lattice} {s : Finset ι} {i : ι} {a : ℤ}
    (hsep : OrbitSeparated n u s i) :
    (flippableCylinder (n := n) u s i a).card = 2 * (pairedPlus (n := n) u s i a).card := by
  rw [card_flippableCylinder_eq_add, ← card_pairedMinus_eq_pairedPlus hsep]
  omega

end
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
