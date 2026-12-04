import Mathlib.Topology.Path
import SquareIce.Components.ContinuousSquareAnnulus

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

end SquareIce
