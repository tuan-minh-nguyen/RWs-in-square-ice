import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Path
import SquareIce.Components.Annuli.ContinuousSquareAnnulus

set_option warningAsError true

namespace SquareIce

/-- The supremum-norm distance to the centre of a square. -/
noncomputable def squareDistance (x z : ℝ × ℝ) : ℝ :=
  max |z.1 - x.1| |z.2 - x.2|

/-- Counterclockwise arclength on the boundary of a square measured from
its lower left corner. At that corner the value is zero. -/
noncomputable def squareBoundaryArclength (x : ℝ × ℝ) (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.2 - x.2 = -r then z.1 - x.1 + r
  else if z.1 - x.1 = r then z.2 - x.2 + 3 * r
  else if z.2 - x.2 = r then 5 * r - (z.1 - x.1)
  else 7 * r - (z.2 - x.2)

/-- The four formulas for arclength and their disjoint intervals on the square boundary. -/
theorem squareBoundaryArclength_cases {x z : ℝ × ℝ} {r : ℝ}
    (hz : squareDistance x z = r) :
    let a := squareBoundaryArclength x r z
    (z.2 - x.2 = -r ∧ a = z.1 - x.1 + r ∧ 0 ≤ a ∧ a ≤ 2 * r) ∨
    (z.1 - x.1 = r ∧ a = z.2 - x.2 + 3 * r ∧ 2 * r < a ∧ a ≤ 4 * r) ∨
    (z.2 - x.2 = r ∧ a = 5 * r - (z.1 - x.1) ∧ 4 * r < a ∧ a ≤ 6 * r) ∨
    (z.1 - x.1 = -r ∧ a = 7 * r - (z.2 - x.2) ∧ 6 * r < a ∧ a < 8 * r) := by
  have hx : |z.1 - x.1| ≤ r := (le_max_left _ _).trans_eq hz
  have hy : |z.2 - x.2| ≤ r := (le_max_right _ _).trans_eq hz
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx
  obtain ⟨hyl, hyu⟩ := abs_le.mp hy
  simp only [squareBoundaryArclength]
  split_ifs with hb hr ht
  · exact Or.inl ⟨hb, rfl, by linarith, by linarith⟩
  · exact Or.inr (Or.inl ⟨hr, rfl, by
      have h := lt_of_le_of_ne hyl (Ne.symm hb)
      linarith, by linarith⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ht, rfl, by
      have h := lt_of_le_of_ne hxu hr
      linarith, by linarith⟩))
  · have hside : |z.1 - x.1| = r ∨ |z.2 - x.2| = r := by
      rcases max_choice |z.1-x.1| |z.2-x.2| with h | h
      · exact Or.inl (h.symm.trans hz)
      · exact Or.inr (h.symm.trans hz)
    have hleft : z.1 - x.1 = -r := by
      rcases hside with h | h
      · rcases abs_choice (z.1 - x.1) with he | he
        · exact False.elim (hr (he.symm.trans h))
        · linarith
      · rcases abs_choice (z.2 - x.2) with he | he
        · exact False.elim (ht (he.symm.trans h))
        · exact False.elim (hb (by linarith))
    have hlt := lt_of_le_of_ne hyu ht
    have hgt := lt_of_le_of_ne hyl (Ne.symm hb)
    exact Or.inr (Or.inr (Or.inr ⟨hleft, rfl, by linarith, by linarith⟩))

/-- The arclength takes values from zero up to the perimeter, excluding
the second occurrence of the lower left corner. -/
theorem squareBoundaryArclength_mem_Ico {x z : ℝ × ℝ} {r : ℝ}
    (hr : 0 < r) (hz : squareDistance x z = r) :
    squareBoundaryArclength x r z ∈ Set.Ico 0 (8 * r) := by
  rcases squareBoundaryArclength_cases hz with
    ⟨_, _, hlo, hup⟩ | ⟨_, _, hlo, hup⟩ | ⟨_, _, hlo, hup⟩ | ⟨_, _, hlo, hup⟩ <;>
    exact ⟨by linarith, by linarith⟩

/-- Distinct points on the boundary have distinct counterclockwise arclength. -/
theorem squareBoundaryArclength_injOn (x : ℝ × ℝ) {r : ℝ} :
    Set.InjOn (squareBoundaryArclength x r) {z | squareDistance x z = r} := by
  intro z hz w hw h
  change squareDistance x z = r at hz
  change squareDistance x w = r at hw
  rcases squareBoundaryArclength_cases hz with
    ⟨zside, zpos, zl, zu⟩ | ⟨zside, zpos, zl, zu⟩ |
    ⟨zside, zpos, zl, zu⟩ | ⟨zside, zpos, zl, zu⟩ <;>
    rcases squareBoundaryArclength_cases hw with
    ⟨wside, wpos, wl, wu⟩ | ⟨wside, wpos, wl, wu⟩ |
    ⟨wside, wpos, wl, wu⟩ | ⟨wside, wpos, wl, wu⟩
  all_goals first
    | exfalso
      linarith
    | apply Prod.ext <;> linarith

/-- Alternating arms in the sense of Duminil-Copin--Kozlowski--Lammers--Manolescu,
Definition 16.3, arXiv:2603.06268v1. The paths have disjoint images, start in
cyclic order on the inner boundary and end on the outer boundary. Either sign
may occur first. A path may include its initial endpoint on the inner
boundary; the rest of its image lies outside the closed inner square. -/
def HasContinuousAlternatingArms (Splus Sminus : Set (ℝ × ℝ)) (x : ℝ × ℝ)
    (r R : ℝ) (m : ℕ) : Prop :=
  ∃ (s e : Fin (2 * m) → ℝ × ℝ) (γ : ∀ i, Path (s i) (e i)) (positiveFirst : Bool),
    StrictMono (fun i => squareBoundaryArclength x r (s i)) ∧
    Pairwise (fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
    ∀ i, squareDistance x (s i) = r ∧ squareDistance x (e i) = R ∧
      Set.range (γ i) \ {s i} ⊆ realSquareAnnulus x r R ∧
      Set.range (γ i) ⊆
        if (i.val % 2 = 0) ↔ positiveFirst = true then Splus else Sminus

/-- Simultaneous reversal of the two signs preserves the cyclic arm event,
including its ordering and all of its path images. -/
theorem hasContinuousAlternatingArms_swap
    (Splus Sminus : Set (ℝ × ℝ)) (x : ℝ × ℝ) (r R : ℝ) (m : ℕ) :
    HasContinuousAlternatingArms Sminus Splus x r R m ↔
      HasContinuousAlternatingArms Splus Sminus x r R m := by
  have transfer (A B : Set (ℝ × ℝ)) :
      HasContinuousAlternatingArms A B x r R m →
        HasContinuousAlternatingArms B A x r R m := by
    rintro ⟨s, e, γ, b, order, disjoint, hγ⟩
    refine ⟨s, e, γ, !b, order, disjoint, fun i => ?_⟩
    obtain ⟨hs, he, hann, hsign⟩ := hγ i
    refine ⟨hs, he, hann, ?_⟩
    cases b <;> by_cases hi : i.val % 2 = 0 <;> simpa [hi] using hsign
  exact ⟨transfer Sminus Splus, transfer Splus Sminus⟩


/-- Membership in the arm event depends only on the two signed sets in
the closed outer square. -/
theorem hasContinuousAlternatingArms_congr_outerSquare
    {Splus Sminus Tplus Tminus : Set (ℝ × ℝ)} {x : ℝ × ℝ} {r R : ℝ} {m : ℕ}
    (hrR : r ≤ R)
    (hp : ∀ z, squareDistance x z ≤ R → (z ∈ Splus ↔ z ∈ Tplus))
    (hm : ∀ z, squareDistance x z ≤ R → (z ∈ Sminus ↔ z ∈ Tminus)) :
    HasContinuousAlternatingArms Splus Sminus x r R m ↔
      HasContinuousAlternatingArms Tplus Tminus x r R m := by
  have transfer {A B C D : Set (ℝ × ℝ)}
      (hA : ∀ z, squareDistance x z ≤ R → (z ∈ A → z ∈ C))
      (hB : ∀ z, squareDistance x z ≤ R → (z ∈ B → z ∈ D)) :
      HasContinuousAlternatingArms A B x r R m →
        HasContinuousAlternatingArms C D x r R m := by
    rintro ⟨s, e, γ, b, order, disjoint, hγ⟩
    refine ⟨s, e, γ, b, order, disjoint, fun i => ?_⟩
    obtain ⟨hs, he, hann, hsign⟩ := hγ i
    refine ⟨hs, he, hann, ?_⟩
    intro z hz
    have houter : squareDistance x z ≤ R := by
      by_cases h : z = s i
      · rw [h, hs]
        exact hrR
      · exact (hann ⟨hz, h⟩).2
    have hside := hsign hz
    split_ifs at hside ⊢ with h
    · exact hA z houter hside
    · exact hB z houter hside
  exact ⟨transfer (fun z hz => (hp z hz).mp) (fun z hz => (hm z hz).mp),
    transfer (fun z hz => (hp z hz).mpr) (fun z hz => (hm z hz).mpr)⟩

/-- In a finite embedded graph whose edges are transverse to each side
of the inner square, each edge meets its boundary in at most four points.
The number of arms is bounded by the number of possible distinct starts. -/
theorem HasContinuousAlternatingArms.length_le_four_mul_card
    {E : Type*} [Fintype E] {Splus Sminus : Set (ℝ × ℝ)}
    {x : ℝ × ℝ} {r R : ℝ} {m : ℕ} (u v : E → ℝ × ℝ)
    (h₁ : ∀ e, (v e).1 ≠ (u e).1) (h₂ : ∀ e, (v e).2 ≠ (u e).2)
    (hsupport : Splus ∪ Sminus ⊆ ⋃ e, segment ℝ (u e) (v e))
    (H : HasContinuousAlternatingArms Splus Sminus x r R m) :
    2 * m ≤ 4 * Fintype.card E := by
  classical
  let proj : Bool → (ℝ × ℝ) → ℝ := fun b z => if b then z.1 else z.2
  let signedRadius : Bool → ℝ := fun b => if b then r else -r
  let point : E × Bool × Bool → ℝ × ℝ := fun q =>
    AffineMap.lineMap (u q.1) (v q.1)
      ((signedRadius q.2.2 + proj q.2.1 x - proj q.2.1 (u q.1)) /
        (proj q.2.1 (v q.1) - proj q.2.1 (u q.1)))
  have hlinear (e : E) (b : Bool) (t : ℝ) :
      proj b (AffineMap.lineMap (u e) (v e) t) =
        t * (proj b (v e) - proj b (u e)) + proj b (u e) := by
    rw [AffineMap.lineMap_apply_module']
    cases b <;> rfl
  have hnonzero (e : E) (b : Bool) :
      proj b (v e) - proj b (u e) ≠ 0 := by
    cases b
    · exact sub_ne_zero.mpr (h₂ e)
    · exact sub_ne_zero.mpr (h₁ e)
  have hside (z : ℝ × ℝ) (hz : squareDistance x z = r) :
      ∃ b c : Bool, proj b z - proj b x = signedRadius c := by
    have hexact : ∃ b : Bool, |proj b z - proj b x| = r := by
      rcases max_choice |z.1 - x.1| |z.2 - x.2| with h | h
      · exact ⟨true, h.symm.trans hz⟩
      · exact ⟨false, h.symm.trans hz⟩
    obtain ⟨b, hb⟩ := hexact
    rcases abs_choice (proj b z - proj b x) with h | h
    · exact ⟨b, true, h.symm.trans hb⟩
    · refine ⟨b, false, ?_⟩
      change proj b z - proj b x = -r
      linarith
  obtain ⟨s, e, γ, first, horder, _, hγ⟩ := H
  have hpoints (i : Fin (2 * m)) : ∃ q, point q = s i := by
    obtain ⟨hs, _, _, hγsign⟩ := hγ i
    have hstart : s i ∈ Set.range (γ i) := ⟨0, (γ i).source⟩
    have hsign := hγsign hstart
    have hunion : s i ∈ Splus ∪ Sminus := by
      split_ifs at hsign with h
      · exact Or.inl hsign
      · exact Or.inr hsign
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hsupport hunion)
    rw [segment_eq_image_lineMap] at hj
    obtain ⟨t, _, ht⟩ := hj
    obtain ⟨b, c, h⟩ := hside (s i) hs
    rw [← ht, hlinear] at h
    have hparameter :
        t = (signedRadius c + proj b x - proj b (u j)) /
          (proj b (v j) - proj b (u j)) := by
      apply (eq_div_iff (hnonzero j b)).2
      linarith
    refine ⟨(j, b, c), ?_⟩
    change AffineMap.lineMap (u j) (v j) _ = s i
    rwa [← hparameter]
  choose select hselect using hpoints
  have hselect_injective : Function.Injective select := by
    intro i j hij
    apply horder.injective
    change squareBoundaryArclength x r (s i) = squareBoundaryArclength x r (s j)
    rw [← hselect i, ← hselect j, hij]
  simpa [Fintype.card_prod, mul_assoc, mul_left_comm, mul_comm] using
    Fintype.card_le_of_injective select hselect_injective



/-- An initial even subfamily preserves the order, the disjoint paths and
the alternation of signs. -/
theorem HasContinuousAlternatingArms.of_le
    {Splus Sminus : Set (ℝ × ℝ)} {x : ℝ × ℝ} {r R : ℝ} {m n : ℕ}
    (H : HasContinuousAlternatingArms Splus Sminus x r R m) (hnm : n ≤ m) :
    HasContinuousAlternatingArms Splus Sminus x r R n := by
  obtain ⟨s, e, γ, first, horder, hdisjoint, hγ⟩ := H
  let f : Fin (2 * n) → Fin (2 * m) := fun i =>
    ⟨i.val, i.isLt.trans_le (Nat.mul_le_mul_left 2 hnm)⟩
  have hf : StrictMono f := fun _ _ h => h
  exact ⟨s ∘ f, e ∘ f, fun i => γ (f i), first, horder.comp hf,
    fun _ _ h => hdisjoint (hf.injective.ne h), fun i => hγ (f i)⟩

/-- The number of pairs of continuous alternating arms has a maximum when
the signed traces are contained in a finite union of transverse edges. -/
theorem exists_greatest_continuousArmPairCount
    {E : Type*} [Fintype E] {Splus Sminus : Set (ℝ × ℝ)}
    {x : ℝ × ℝ} {r R : ℝ} (u v : E → ℝ × ℝ)
    (h₁ : ∀ e, (v e).1 ≠ (u e).1) (h₂ : ∀ e, (v e).2 ≠ (u e).2)
    (hsupport : Splus ∪ Sminus ⊆ ⋃ e, segment ℝ (u e) (v e)) :
    ∃ n, ∀ m, HasContinuousAlternatingArms Splus Sminus x r R m ↔ m ≤ n := by
  classical
  have hzero : HasContinuousAlternatingArms Splus Sminus x r R 0 := by
    refine ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, true, ?_, ?_, ?_⟩
    · intro i j _
      exact Fin.elim0 i
    · intro i j _
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  let n := Nat.findGreatest (HasContinuousAlternatingArms Splus Sminus x r R)
    (2 * Fintype.card E)
  have hgreatest : HasContinuousAlternatingArms Splus Sminus x r R n :=
    Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨n, fun m => ⟨?_, hgreatest.of_le⟩⟩
  intro hm
  have hlength := hm.length_le_four_mul_card u v h₁ h₂ hsupport
  exact Nat.le_findGreatest (by omega) hm

end SquareIce
