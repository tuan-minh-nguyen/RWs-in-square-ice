import SquareIce.Probability.DCKMOSlitSquare

/-!
# The side-square bound after a low observation

After reflecting about the observation cap, all prescribed heights
are nonnegative. The two fixed rows have heights at least one below
the cap. We restrict the shifted raised height to a side square and
cap it at the corresponding even level. The half-probability estimate
and boundary pushing then apply to vertical crossings of that square.
This is the side-square comparison in DCKMO Section 3.5
(DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.AbsoluteCrossingSelection

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The vertical crossing of a side square in the outer law after
reflection. The exposed faces of the square lie on its boundary,
and its top and bottom rows are prescribed. -/
theorem sideSquare_crossingProbability_ge_half
    {E : Set Lattice} [Fintype E] (X : NonnegativeExactBoundary E) [Admissible X.data]
    (hE : OddParityPropagating E) (l : ℤ) {n : ℕ} (hn : 1 < n)
    {W : Set Lattice} (hW : W = rectangularPrimalCells l (l + n) 0 n)
    [Fintype (generatedFaceDomain W)] (hDE : generatedFaceDomain W ⊆ E)
    {m : ℤ} (hm : 2 < m)
    (hrows : ∀ x : generatedFaceDomain W,
      x.1.2 = (n : ℤ) ∨ x.1.2 = 0 → Set.inclusion hDE x ∈ X.B ∧
        2 * m - 1 ≤ X.ξ (Set.inclusion hDE x))
    (hshared : ∀ x : generatedFaceDomain W, Set.inclusion hDE x ∈ X.B →
      x ∈ generatedFaceBoundary W) :
    (1 / 2 : ℝ) ≤ (planarSignedUniformMeasure X.data).real
      (posCrossingEvent (Set.inclusion hDE '' Set.univ)
        (Set.inclusion hDE '' {x | x.1.2 = (n : ℤ)})
        (Set.inclusion hDE '' {x | x.1.2 = 0})
        (planarGraph E).Adj (fun (g : SignedHom X.data) x => g.1.1 x) (m - 2)) := by
  classical
  let D := generatedFaceDomain W
  let b : ℤ := 2 * m + 2
  have hb : Even b := ⟨m + 1, by dsimp only [b]; ring⟩
  let H := planarHeightRestrict hDE (NonnegativeExactBoundary.shiftedRaisedHeight X)
  let Q := heightReflect b hb (levelFloor (D := D) 0)
  let T := H ⊓ Q
  have hnonneg (x : D) (_ : x ∈ generatedFaceBoundary W) : 0 ≤ T.1 x := by
    change 0 ≤ min (H.1 x) (Q.1 x)
    refine le_min (X.shiftedRaisedHeight_nonneg (Set.inclusion hDE x)) ?_
    have h := levelFloor_le_add_one (D := D) 0 x
    change 0 ≤ b - (levelFloor (D := D) 0).1 x
    dsimp only [b]
    omega
  let Y : NonnegativeExactBoundary D := ⟨generatedFaceBoundary W, T.1, hnonneg⟩
  let _ : Admissible Y.data := generatedFace_exactBoundary_admissible T hnonneg
  have hcap (x : D) (_ : x ∈ Y.B) : Y.ξ x ≤ b := by
    change min (H.1 x) (Q.1 x) ≤ b
    apply (min_le_right _ _).trans
    have h := le_levelFloor (D := D) 0 x
    change b - (levelFloor (D := D) 0).1 x ≤ b
    omega
  have hrow (x : D) (hx : x.1.2 = (n : ℤ) ∨ x.1.2 = 0) : b - 1 ≤ Y.ξ x := by
    have hh := hrows x hx
    change b - 1 ≤ min (H.1 x) (Q.1 x)
    refine le_min ?_ ?_
    · change b - 1 ≤ X.raisedValue (Set.inclusion hDE x) + 2
      rw [X.raisedValue_eq_on_boundary _ hh.1]
      dsimp only [b]
      omega
    · have h := levelFloor_le_add_one (D := D) 0 x
      change b - 1 ≤ b - (levelFloor (D := D) 0).1 x
      omega
  have hin := square_vertical_high_probability_ge_half l hn hW Y rfl hb hcap (fun x hx => hrow x hx.symm)
    (t := m + 2) (b := (m - 2) + 2) (by dsimp only [b]; omega) (by dsimp only [b]; omega)
  refine hin.trans (X.boundaryCrossingProbability_le_outer_of_contact_of_le hE hDE Y
    (fun x _ => min_le_left (H.1 x) (Q.1 x))
    (fun x y hy hxy => mem_generatedFaceBoundary_of_adjacent_outside x hy hxy)
    hshared Set.univ _ _ (m - 2) (by omega) ?_)
  rintro γ ⟨hnγ, hfirst, _, _, _⟩
  exact ⟨γ.head hnγ, List.head_mem hnγ, (hrows _ (Or.inl hfirst)).1⟩

/-- Signed FKG for two increasing events in the exact finite law. -/
theorem planarSignedUniformMeasure_real_mul_le_inter
    {E : Set Lattice} [Fintype E] (X : PlanarBoundaryData E) [Admissible X]
    (A B : Set (SignedHom X)) (hA : IncreasingEvent A) (hB : IncreasingEvent B) :
    (planarSignedUniformMeasure X).real A * (planarSignedUniformMeasure X).real B ≤
      (planarSignedUniformMeasure X).real (A ∩ B) := by
  rw [planarSignedUniformMeasure_real, planarSignedUniformMeasure_real, planarSignedUniformMeasure_real]
  simpa only [eventIndicator_mul] using
    signedHom_fkg X (eventIndicator A) (eventIndicator B)
      (monotone_eventIndicator hA) (monotone_eventIndicator hB)

end SquareIce.RaySpinka.DCKMOBoundaryPushing
