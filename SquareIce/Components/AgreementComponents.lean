import SquareIce.Components.Representation

/-!
# Agreement-edge components and their deterministic spin flips

This file constructs the complementary components of the agreement-edge set
from an actual normalized square-ice height.  In contrast with
`Components.Representation`, the component, its boundary form, and the spin
flip are not packaged as hypotheses.  The only finiteness hypothesis in
this part is boundedness of the selected component.
-/

open Classical
namespace SquareIce

/-- A selected diagonal is an agreement edge precisely when its two selected
spins agree.  The ordered representation avoids a separate `Sym2` API; the
predicate is symmetric by `agreementDiagonal_symm`. -/
def AgreementDiagonal (h : ℤ × ℤ → ℤ) (u v : ℤ × ℤ) : Prop :=
  DiagonalAdjacent u v ∧ EvenFace u ∧ evenSpin h u = evenSpin h v

lemma diagonalAdjacent_symm {u v : ℤ × ℤ}
    (huv : DiagonalAdjacent u v) : DiagonalAdjacent v u := by
  rcases huv with h | h | h | h
  · subst v
    exact Or.inr (Or.inl (by abel))
  · subst v
    exact Or.inl (by abel)
  · subst v
    exact Or.inr (Or.inr (Or.inr (by abel)))
  · subst v
    exact Or.inr (Or.inr (Or.inl (by abel)))

lemma agreementDiagonal_symm {h : ℤ × ℤ → ℤ} {u v : ℤ × ℤ}
    (huv : AgreementDiagonal h u v) : AgreementDiagonal h v u := by
  obtain ⟨hd, hu, hs⟩ := huv
  exact ⟨diagonalAdjacent_symm hd, evenFace_of_diagonal hd hu, hs.symm⟩

/-- The agreement-edge set `Xi`, using ordered representatives of undirected
edges.  Both orientations belong by `agreementDiagonal_symm`. -/
def Xi (h : ℤ × ℤ → ℤ) : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {e | AgreementDiagonal h e.1 e.2}

@[simp] lemma mem_Xi {h : ℤ × ℤ → ℤ} (e : (ℤ × ℤ) × (ℤ × ℤ)) :
    e ∈ Xi h ↔ AgreementDiagonal h e.1 e.2 := Iff.rfl

lemma Xi_swap {h : ℤ × ℤ → ℤ} {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ Xi h) : (e.2, e.1) ∈ Xi h :=
  agreementDiagonal_symm he

/-- A diagonal step between two odd faces which crosses no agreement edge.
The four adjacency assertions describe the unit square around their common
square-lattice vertex. -/
def OddOpenStep (h : ℤ × ℤ → ℤ) (v w : ℤ × ℤ) : Prop :=
  DiagonalAdjacent v w ∧ OddFace v ∧
    ∃ u z : ℤ × ℤ, EvenFace u ∧ EvenFace z ∧
      Adjacent u v ∧ Adjacent u w ∧ Adjacent z v ∧ Adjacent z w ∧
      evenSpin h u ≠ evenSpin h z

/-- The odd faces in the complementary component containing `seed`. -/
def complementComponent (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {w | Relation.EqvGen (OddOpenStep h) seed w}

lemma oddFace_of_openStep {h : ℤ × ℤ → ℤ} {v w : ℤ × ℤ}
    (hvw : OddOpenStep h v w) : OddFace w :=
  oddFace_of_diagonal hvw.1 hvw.2.1

lemma oddOpenStep_symm {h : ℤ × ℤ → ℤ} {v w : ℤ × ℤ}
    (hvw : OddOpenStep h v w) : OddOpenStep h w v := by
  obtain ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩ := hvw
  exact ⟨diagonalAdjacent_symm hd, oddFace_of_diagonal hd hv,
    u, z, hu, hz, huw, huv, hzw, hzv, hs⟩

lemma oddOpenStep_connected {h : ℤ × ℤ → ℤ} {v w : ℤ × ℤ}
    (hvw : OddOpenStep h v w) :
    Relation.EqvGen (OddOpenStep h) v w := by
  exact Relation.EqvGen.rel _ _ hvw

lemma mem_complementComponent_iff_of_openStep {h : ℤ × ℤ → ℤ}
    (seed v w : ℤ × ℤ) (hvw : OddOpenStep h v w) :
    v ∈ complementComponent h seed ↔ w ∈ complementComponent h seed := by
  constructor
  · intro hv
    exact Relation.EqvGen.trans _ _ _ hv (oddOpenStep_connected hvw)
  · intro hw
    exact Relation.EqvGen.trans _ _ _ hw
      (oddOpenStep_connected (oddOpenStep_symm hvw))

lemma seed_mem_complementComponent (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ) :
    seed ∈ complementComponent h seed := by
  exact Relation.EqvGen.refl _

lemma oddFace_of_mem_complementComponent {h : ℤ × ℤ → ℤ}
    {seed v : ℤ × ℤ} (hseed : OddFace seed)
    (hv : v ∈ complementComponent h seed) : OddFace v := by
  have aux : ∀ {x y : ℤ × ℤ}, Relation.EqvGen (OddOpenStep h) x y →
      (OddFace x ↔ OddFace y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
        exact ⟨fun _ => oddFace_of_openStep hxy,
          fun _ => oddFace_of_openStep (oddOpenStep_symm hxy)⟩
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz
  exact (aux hv).mp hseed

/-- Equation `spin.height` around a unit square implies that opposite spins
are constant across every step not blocked by an agreement edge. -/
theorem oddSpin_eq_of_openSquare {h : ℤ × ℤ → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {v w u z : ℤ × ℤ}
    (hu : EvenFace u) (hz : EvenFace z)
    (huv : Adjacent u v) (huw : Adjacent u w)
    (hzv : Adjacent z v) (hzw : Adjacent z w)
    (hs : evenSpin h u ≠ evenSpin h z) :
    oddSpin h v = oddSpin h w := by
  have huv' := spin_height h0 hh huv hu
  have huw' := spin_height h0 hh huw hu
  have hzv' := spin_height h0 hh hzv hz
  have hzw' := spin_height h0 hh hzw hz
  have hv : h z - h u =
      (evenSpin h u - evenSpin h z) * oddSpin h v := by
    calc
      h z - h u = (h v - h u) - (h v - h z) := by ring
      _ = (evenSpin h u - evenSpin h z) * oddSpin h v := by
        rw [huv', hzv']
        ring
  have hw : h z - h u =
      (evenSpin h u - evenSpin h z) * oddSpin h w := by
    calc
      h z - h u = (h w - h u) - (h w - h z) := by ring
      _ = (evenSpin h u - evenSpin h z) * oddSpin h w := by
        rw [huw', hzw']
        ring
  have hfactor : evenSpin h u - evenSpin h z ≠ 0 := sub_ne_zero.mpr hs
  apply (mul_left_cancel₀ hfactor)
  rw [← hv, ← hw]

lemma oddSpin_eq_of_openStep {h : ℤ × ℤ → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {v w : ℤ × ℤ}
    (hvw : OddOpenStep h v w) : oddSpin h v = oddSpin h w := by
  obtain ⟨_, _, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩ := hvw
  exact oddSpin_eq_of_openSquare h0 hh hu hz huv huw hzv hzw hs

/-- Opposite spins have one common value on each actual complementary
component. -/
theorem oddSpin_eq_on_complementComponent {h : ℤ × ℤ → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {seed v : ℤ × ℤ}
    (hv : v ∈ complementComponent h seed) :
    oddSpin h v = oddSpin h seed := by
  have aux : ∀ {x y : ℤ × ℤ}, Relation.EqvGen (OddOpenStep h) x y →
      oddSpin h x = oddSpin h y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact oddSpin_eq_of_openStep h0 hh hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz
  exact (aux hv).symm

private lemma complementForm_closed_even {h : ℤ × ℤ → ℤ}
    (seed x : ℤ × ℤ) (hx : EvenFace x) :
    let p := x + (1, 0)
    let q := x + (0, 1)
    let z := x + (1, 1)
    horizontalFaceForm (componentForm 1 (evenSpin h) (complementComponent h seed)) q -
        horizontalFaceForm (componentForm 1 (evenSpin h) (complementComponent h seed)) x =
      verticalFaceForm (componentForm 1 (evenSpin h) (complementComponent h seed)) p -
        verticalFaceForm (componentForm 1 (evenSpin h) (complementComponent h seed)) x := by
  dsimp only
  let p : ℤ × ℤ := x + (1, 0)
  let q : ℤ × ℤ := x + (0, 1)
  let z : ℤ × ℤ := x + (1, 1)
  have hp : OddFace p := oddFace_of_even_adjacent (u := x) (Or.inl rfl) hx
  have hq : OddFace q := oddFace_of_even_adjacent (u := x)
    (Or.inr (Or.inr (Or.inl rfl))) hx
  have hz : EvenFace z := evenFace_of_diagonal (u := x) (Or.inl rfl) hx
  have hpz : p + (0, 1) = z := by dsimp [p, z]; abel
  have hqz : q + (1, 0) = z := by dsimp [q, z]; abel
  simp only [horizontalFaceForm, verticalFaceForm]
  rw [hpz, hqz]
  change componentForm 1 (evenSpin h) (complementComponent h seed) q z -
      componentForm 1 (evenSpin h) (complementComponent h seed) x p =
    componentForm 1 (evenSpin h) (complementComponent h seed) p z -
      componentForm 1 (evenSpin h) (complementComponent h seed) x q
  have hp' : ¬ EvenFace p := not_evenFace_of_oddFace hp
  have hq' : ¬ EvenFace q := not_evenFace_of_oddFace hq
  by_cases hs : evenSpin h x = evenSpin h z
  · by_cases hpC : p ∈ complementComponent h seed <;>
      by_cases hqC : q ∈ complementComponent h seed <;>
      simp [componentForm, hx, hp, hp', hq, hq', hz, hpC, hqC, hs] <;> ring
  · have hstep : OddOpenStep h p q := by
      refine ⟨?_, hp, x, z, hx, hz, ?_, ?_, ?_, ?_, hs⟩
      · exact Or.inr (Or.inr (Or.inr (by ext <;> simp [p, q])))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hpz.symm))
      · exact Or.inr (Or.inl hqz.symm)
    have hmem := mem_complementComponent_iff_of_openStep seed p q hstep
    by_cases hpC : p ∈ complementComponent h seed
    · have hqC := hmem.mp hpC
      simp [componentForm, hx, hp, hp', hq, hq', hz, hpC, hqC] <;> ring
    · have hqC : q ∉ complementComponent h seed := fun hc => hpC (hmem.mpr hc)
      simp [componentForm, hx, hp, hp', hq, hq', hz, hpC, hqC] <;> ring

private lemma complementForm_closed_odd {h : ℤ × ℤ → ℤ}
    (seed x : ℤ × ℤ) (hx : OddFace x) :
    let p := x + (1, 0)
    let q := x + (0, 1)
    let z := x + (1, 1)
    horizontalFaceForm (componentForm 1 (evenSpin h) (complementComponent h seed)) q -
        horizontalFaceForm (componentForm 1 (evenSpin h) (complementComponent h seed)) x =
      verticalFaceForm (componentForm 1 (evenSpin h) (complementComponent h seed)) p -
        verticalFaceForm (componentForm 1 (evenSpin h) (complementComponent h seed)) x := by
  dsimp only
  let p : ℤ × ℤ := x + (1, 0)
  let q : ℤ × ℤ := x + (0, 1)
  let z : ℤ × ℤ := x + (1, 1)
  have hp : EvenFace p := evenFace_of_odd_adjacent (v := x)
    (adjacent_symm (Or.inl rfl)) hx
  have hq : EvenFace q := evenFace_of_odd_adjacent (v := x)
    (adjacent_symm (Or.inr (Or.inr (Or.inl rfl)))) hx
  have hz : OddFace z := oddFace_of_diagonal (u := x) (Or.inl rfl) hx
  have hpz : p + (0, 1) = z := by dsimp [p, z]; abel
  have hqz : q + (1, 0) = z := by dsimp [q, z]; abel
  simp only [horizontalFaceForm, verticalFaceForm]
  rw [hpz, hqz]
  change componentForm 1 (evenSpin h) (complementComponent h seed) q z -
      componentForm 1 (evenSpin h) (complementComponent h seed) x p =
    componentForm 1 (evenSpin h) (complementComponent h seed) p z -
      componentForm 1 (evenSpin h) (complementComponent h seed) x q
  have hx' : ¬ EvenFace x := not_evenFace_of_oddFace hx
  have hz' : ¬ EvenFace z := not_evenFace_of_oddFace hz
  by_cases hs : evenSpin h p = evenSpin h q
  · by_cases hxC : x ∈ complementComponent h seed <;>
      by_cases hzC : z ∈ complementComponent h seed <;>
      simp [componentForm, hx, hx', hp, hq, hz, hz', hxC, hzC, hs] <;> ring
  · have hstep : OddOpenStep h x z := by
      refine ⟨Or.inl rfl, hx, p, q, hp, hq, ?_, ?_, ?_, ?_, hs⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl hpz.symm))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl hqz.symm
    have hmem := mem_complementComponent_iff_of_openStep seed x z hstep
    by_cases hxC : x ∈ complementComponent h seed
    · have hzC := hmem.mp hxC
      simp [componentForm, hx, hx', hp, hq, hz, hz', hxC, hzC] <;> ring
    · have hzC : z ∉ complementComponent h seed := fun hc => hxC (hmem.mpr hc)
      simp [componentForm, hx, hx', hp, hq, hz, hz', hxC, hzC] <;> ring

/-- The actual component boundary one-form is closed.  This is a local
consequence of the non-agreement step, not a supplied flip realization. -/
theorem closed_complementComponentForm (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ) :
    Closed (horizontalFaceForm (componentForm 1 (evenSpin h) (complementComponent h seed)))
      (verticalFaceForm (componentForm 1 (evenSpin h) (complementComponent h seed))) := by
  intro x
  rcases evenFace_or_oddFace x with hx | hx
  · exact complementForm_closed_even seed x hx
  · exact complementForm_closed_odd seed x hx

end SquareIce
