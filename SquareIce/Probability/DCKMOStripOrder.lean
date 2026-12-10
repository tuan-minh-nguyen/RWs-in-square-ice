import SquareIce.Probability.DCKMOStripFKG

/-!
# Boundary comparison for infinite strips

The two fixed rows determine the strip law. In finite rectangles we can
increase the reference values on the vertical sides without changing
the upper law's two fixed rows. This makes finite signed boundary
comparison applicable before the sides tend to infinity.
-/

set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Set Topology
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinka.DCKMOBoundaryPushing

namespace SquareIce.DCKMOStripBoundary

private theorem unitSteps_max {a b c d : ℤ} (hab : |a - b| = 1) (hcd : |c - d| = 1)
    (hac : a % 2 = c % 2) (hbd : b % 2 = d % 2) :
    |max a c - max b d| = 1 := by
  simp only [abs_eq (show (0 : ℤ) ≤ 1 by norm_num), max_def] at *
  split_ifs <;> omega

private theorem isHeightOn_max_of_modEq {D : Set (ℤ × ℤ)} {f g : D → ℤ}
    (hf : IsHeightOn D f) (hg : IsHeightOn D g) (hpar : ∀ x, f x ≡ g x [ZMOD 2]) :
    IsHeightOn D (fun x => max (f x) (g x)) := by
  intro x y h
  exact unitSteps_max (hf h) (hg h) (hpar x) (hpar y)

/-- Ordering the prescribed values on the two rows orders the
probabilities of increasing local events for the exact strip laws. -/
theorem referenceStripProbability_limit_window_cbc {n M N : ℕ}
    {f g : stripFaces n → ℤ}
    (hf : IsHeightOn (stripFaces n) f) (hg : IsHeightOn (stripFaces n) g)
    (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hgpar : ∀ x, g x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hfbound : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ))
    (hgbound : ∀ x, x.1.2 = 0 → |g x| ≤ (N : ℤ))
    {ν : ProbabilityMeasure (StripHeights f)} {ν' : ProbabilityMeasure (StripHeights g)}
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hν : Tendsto (fun j => referenceStripProbability hf hfpar hfbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (hν' : Tendsto (fun j => referenceStripProbability hg hgpar hgbound
      (-(ψ j : ℤ)) (ψ j : ℤ)) atTop (𝓝 ν'))
    (hrows : ∀ x : stripFaces n, x.1 ∈ stripBoundary n → f x ≤ g x)
    {u v : ℤ} (huv : u ≤ v) (P : (stripRectangle u v n → ℤ) → Prop)
    (hP : Monotone P) :
    (ν : Measure (StripHeights f)).real {p | P (restrictToStripRectangle p.1)} ≤
      (ν' : Measure (StripHeights g)).real {p | P (restrictToStripRectangle p.1)} := by
  let m (x : stripFaces n) := max (f x) (g x)
  have hm : IsHeightOn (stripFaces n) m :=
    isHeightOn_max_of_modEq hf hg (fun x => (hfpar x).trans (hgpar x).symm)
  have hmpar (x : stripFaces n) : m x ≡ x.1.1 + x.1.2 [ZMOD 2] := by
    dsimp only [m]
    by_cases h : f x ≤ g x
    · rw [max_eq_right h]
      exact hgpar x
    · rw [max_eq_left (le_of_not_ge h)]
      exact hfpar x
  have hmrow (x : stripFaces n) (hx : x.1 ∈ stripBoundary n) : m x = g x :=
    max_eq_right (hrows x hx)
  have hmbound (x : stripFaces n) (hx : x.1.2 = 0) : |m x| ≤ (N : ℤ) := by
    rw [hmrow x (Or.inl hx)]
    exact hgbound x hx
  have hl : Tendsto (fun j : ℕ => -(j : ℤ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun j : ℕ => (j : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfL := referenceStripProbability_tendsto_window_of_rows hf hfpar hfbound hφ hν
    hf hfpar (fun _ _ => rfl) _ _ hl hr huv P
  have hmL := referenceStripProbability_tendsto_window_of_rows hg hgpar hgbound hψ hν'
    hm hmpar hmrow _ _ hl hr huv P
  refine le_of_tendsto_of_tendsto hfL hmL ?_
  filter_upwards [eventually_ge_atTop (u.natAbs + v.natAbs)] with j hj
  have hlu : -(j : ℤ) ≤ u := by
    have h := (abs_le.mp (le_of_eq (Int.abs_eq_natAbs u))).1
    omega
  have hvr : v ≤ (j : ℤ) := by
    have h := (Int.le_natAbs : v ≤ (v.natAbs : ℤ))
    omega
  rw [referenceStripProbability_window hf hfpar hfbound hlu hvr P,
    referenceStripProbability_window hm hmpar hmbound hlu hvr P]
  let D := stripRectangle (-(j : ℤ)) j n
  let B := stripRectangleBoundary (-(j : ℤ)) j n
  let F := restrictToStripRectangle (l := -(j : ℤ)) (r := j) f
  let G := restrictToStripRectangle (l := -(j : ℤ)) (r := j) m
  let Z := latticeGraph.induce D
  let q (x : D) := x.1.1 + x.1.2
  let i := Set.inclusion (stripRectangle_subset n hlu hvr)
  have fne : Nonempty (heightsWithTrace B F) :=
    ⟨⟨F, fun {_ _} h => hf h, fun x => hfpar (Set.inclusion (stripRectangle_subset_stripFaces _ _ n) x),
      fun _ _ => rfl⟩⟩
  have gne : Nonempty (heightsWithTrace B G) :=
    ⟨⟨G, fun {_ _} h => hm h, fun x => hmpar (Set.inclusion (stripRectangle_subset_stripFaces _ _ n) x),
      fun _ _ => rfl⟩⟩
  let _ : Finite (heightsWithTrace B F) := finite_heightsWithTrace_strip
    (fun _ hx => Or.inl (Or.inl hx)) (fun x hx => hfbound (Set.inclusion (stripRectangle_subset_stripFaces _ _ n) x) hx)
  let _ : Finite (heightsWithTrace B G) := finite_heightsWithTrace_strip
    (fun _ hx => Or.inl (Or.inl hx)) (fun x hx => hmbound (Set.inclusion (stripRectangle_subset_stripFaces _ _ n) x) hx)
  let _ : Nonempty (ExactBoundaryHeight Z q B F) := fne
  let _ : Nonempty (ExactBoundaryHeight Z q B G) := gne
  let _ : Finite (ExactBoundaryHeight Z q B F) := inferInstanceAs (Finite (heightsWithTrace B F))
  let _ : Finite (ExactBoundaryHeight Z q B G) := inferInstanceAs (Finite (heightsWithTrace B G))
  exact exactBoundaryHeight_cbc Z q B F G (fun _ _ => le_max_left _ _) (fun h => P (h ∘ i))
    (fun h h' hh => hP (fun x => hh (i x)))

end SquareIce.DCKMOStripBoundary
