import Mathlib.Analysis.Convex.Segment
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

set_option warningAsError true

namespace SquareIce

private theorem abs_add_signedStep (b d : ℤ) (hd : d = 1 ∨ d = -1)
    (t : ℝ) : |(b : ℝ) + t * (d : ℝ)| = |((d * b : ℤ) : ℝ) + t| := by
  rcases hd with rfl | rfl
  · simp
  · push_cast
    rw [← abs_neg ((b : ℝ) + t * (-1))]
    congr 1
    ring

/-- Along a unit lattice diagonal, the condition of lying inside the closed
outer square and outside the closed inner square can be checked at the two
endpoints and at the midpoint. The centre is a lattice point. -/
theorem diagonal_interpolation_mem_annulus_iff
    (b₁ b₂ d₁ d₂ : ℤ) (hd₁ : d₁ = 1 ∨ d₁ = -1) (hd₂ : d₂ = 1 ∨ d₂ = -1)
    (r R : ℝ) :
    let ρ := fun t : ℝ => max |(b₁ : ℝ) + t * (d₁ : ℝ)| |(b₂ : ℝ) + t * (d₂ : ℝ)|
    (∀ t ∈ Set.Icc (0 : ℝ) 1, r < ρ t ∧ ρ t ≤ R) ↔
      (r < ρ 0 ∧ ρ 0 ≤ R) ∧ (r < ρ 1 ∧ ρ 1 ≤ R) ∧ r < ρ (1 / 2) := by
  dsimp only
  constructor
  · intro h
    exact ⟨h 0 (by norm_num), h 1 (by norm_num), (h (1 / 2) (by norm_num)).1⟩
  · let a := max (d₁ * b₁) (d₂ * b₂)
    let b := max (-(d₁ * b₁)) (-(d₂ * b₂))
    have hnorm (t : ℝ) :
        max |(b₁ : ℝ) + t * (d₁ : ℝ)| |(b₂ : ℝ) + t * (d₂ : ℝ)| =
          max ((a : ℝ) + t) ((b : ℝ) - t) := by
      have hdistrib (u v w z : ℝ) : max (max u v) (max w z) =
          max (max u w) (max v z) := by ac_rfl
      simp only [abs_add_signedStep b₁ d₁ hd₁, abs_add_signedStep b₂ d₂ hd₂,
        abs_eq_max_neg, hdistrib, neg_add, ← sub_eq_add_neg]
      rw [max_add_add_right, max_sub_sub_right]
      simp only [a, b, Int.cast_max, Int.cast_neg]
    rw [hnorm 0, hnorm 1, hnorm (1 / 2)]
    intro ⟨h₀, h₁, hm⟩ t ht
    rw [hnorm]
    refine ⟨?_, max_le ?_ ?_⟩
    · by_cases hba : b ≤ a
      · have hba' : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
        have h0 : r < (a : ℝ) := by simpa [max_eq_left hba'] using h₀.1
        exact lt_of_lt_of_le h0 ((le_add_of_nonneg_right ht.1).trans (le_max_left _ _))
      · by_cases hab : a + 2 ≤ b
        · have hab' : (a : ℝ) + 1 ≤ (b : ℝ) - 1 := by exact_mod_cast (show a + 1 ≤ b - 1 by omega)
          have h1 : r < (b : ℝ) - 1 := by simpa [max_eq_right hab'] using h₁.1
          exact lt_of_lt_of_le h1 ((sub_le_sub_left ht.2 _).trans (le_max_right _ _))
        · have he : b = a + 1 := by omega
          have he' : (b : ℝ) = (a : ℝ) + 1 := by exact_mod_cast he
          have hm' : r < (a : ℝ) + 1 / 2 := by
            rw [he'] at hm
            have hmid : (a : ℝ) + 1 - 1 / 2 = (a : ℝ) + 1 / 2 := by ring
            rwa [hmid, max_self] at hm
          rcases le_total t (1 / 2) with hl | hr
          · have hlow : (a : ℝ) + 1 / 2 ≤ (b : ℝ) - t := by linarith
            exact hm'.trans_le (hlow.trans (le_max_right _ _))
          · exact hm'.trans_le ((add_le_add_right hr _).trans (le_max_left _ _))
    · exact (add_le_add_right ht.2 _).trans ((le_max_left _ _).trans h₁.2)
    · have h0 : (b : ℝ) ≤ R := by
        simpa only [sub_zero] using (le_max_right ((a : ℝ) + 0) ((b : ℝ) - 0)).trans h₀.2
      exact (sub_le_self _ ht.1).trans h0


/-- The continuous square annulus includes the outer boundary and excludes
the inner square, as in Duminil-Copin--Kozlowski--Lammers--Manolescu (280), arXiv:2603.06268v1. -/
def realSquareAnnulus (x : ℝ × ℝ) (r R : ℝ) : Set (ℝ × ℝ) :=
  {z | r < max |z.1 - x.1| |z.2 - x.2| ∧ max |z.1 - x.1| |z.2 - x.2| ≤ R}

/-- The parameter of a nearest point on a diagonal segment in the
supremum norm. -/
noncomputable def diagonalAnnulusMinParameter (x u v : ℝ × ℝ) : ℝ :=
  let a := (v.1 - u.1) * (u.1 - x.1)
  let b := (v.2 - u.2) * (u.2 - x.2)
  max 0 (min 1 ((max (-a) (-b) - max a b) / 2))

/-- Exact trace condition for a unit diagonal at arbitrary real scales and
centre. The third test is at the point of the segment nearest to the centre
in the supremum norm. -/
theorem diagonal_segment_subset_realSquareAnnulus_iff
    (x u v : ℝ × ℝ) (r R : ℝ)
    (h₁ : v.1 - u.1 = 1 ∨ v.1 - u.1 = -1)
    (h₂ : v.2 - u.2 = 1 ∨ v.2 - u.2 = -1) :
    segment ℝ u v ⊆ realSquareAnnulus x r R ↔
      u ∈ realSquareAnnulus x r R ∧ v ∈ realSquareAnnulus x r R ∧
        AffineMap.lineMap u v (diagonalAnnulusMinParameter x u v) ∈
          realSquareAnnulus x r R := by
  let a := (v.1 - u.1) * (u.1 - x.1)
  let b := (v.2 - u.2) * (u.2 - x.2)
  let A := max a b
  let B := max (-a) (-b)
  let s := (B - A) / 2
  let c := max 0 (min 1 s)
  let ρ := fun z : ℝ × ℝ => max |z.1 - x.1| |z.2 - x.2|
  change segment ℝ u v ⊆ realSquareAnnulus x r R ↔
    u ∈ realSquareAnnulus x r R ∧ v ∈ realSquareAnnulus x r R ∧
      AffineMap.lineMap u v c ∈ realSquareAnnulus x r R
  have hc : c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hn (t : ℝ) : ρ (AffineMap.lineMap u v t) = max (A + t) (B - t) := by
    have hstep (w d : ℝ) (hd : d = 1 ∨ d = -1) :
        |w + t * d| = |d * w + t| := by
      rcases hd with rfl | rfl
      · simp
      · rw [← abs_neg (w + t * (-1))]
        congr 1
        ring
    have hcoord (z₀ z₁ y : ℝ) :
        t * (z₁ - z₀) + z₀ - y = (z₀ - y) + t * (z₁ - z₀) := by ring
    have hmax (p q w z : ℝ) : max (max p q) (max w z) =
        max (max p w) (max q z) := by ac_rfl
    rw [AffineMap.lineMap_apply_module']
    change max |t * (v.1 - u.1) + u.1 - x.1| |t * (v.2 - u.2) + u.2 - x.2| = _
    simp only [hcoord, hstep (u.1 - x.1) (v.1 - u.1) h₁,
      hstep (u.2 - x.2) (v.2 - u.2) h₂, abs_eq_max_neg, hmax, neg_add,
      ← sub_eq_add_neg]
    rw [max_add_add_right, max_sub_sub_right]
  have hmin (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      max (A + c) (B - c) ≤ max (A + t) (B - t) := by
    rcases le_total c t with hct | htc
    · apply max_le
      · exact (add_le_add_right hct A).trans (le_max_left _ _)
      · rcases eq_or_lt_of_le hct with heq | hlt
        · rw [heq]
          exact le_max_right _ _
        · have hc1 : c < 1 := hlt.trans_le ht.2
          have hmin1 : min 1 s < 1 := (le_max_right 0 (min 1 s)).trans_lt hc1
          have hs1 : s < 1 := by
            by_contra! h
            rw [min_eq_left h] at hmin1
            exact (lt_irrefl _ hmin1)
          have hsc : s ≤ c := by
            unfold c
            rw [min_eq_right hs1.le]
            exact le_max_right _ _
          have hle : B - c ≤ A + c := by
            dsimp [s] at hsc
            linarith
          exact hle.trans ((add_le_add_right hct A).trans (le_max_left _ _))
    · apply max_le
      · rcases eq_or_lt_of_le htc with heq | hlt
        · rw [heq]
          exact le_max_left _ _
        · have hc0 : 0 < c := ht.1.trans_lt hlt
          have hmin0 : 0 < min 1 s := by
            dsimp [c] at hc0
            exact (lt_max_iff.mp hc0).resolve_left (lt_irrefl _)
          have hcs : c ≤ s := by
            change max 0 (min 1 s) ≤ s
            rw [max_eq_right hmin0.le]
            exact min_le_right _ _
          have hle : A + c ≤ B - c := by
            dsimp [s] at hcs
            linarith
          exact hle.trans ((sub_le_sub_left htc B).trans (le_max_right _ _))
      · exact (sub_le_sub_left htc B).trans (le_max_right _ _)
  rw [segment_eq_image_lineMap]
  constructor
  · intro h
    exact ⟨h ⟨0, by norm_num, AffineMap.lineMap_apply_zero _ _⟩,
      h ⟨1, by norm_num, AffineMap.lineMap_apply_one _ _⟩, h ⟨c, hc, rfl⟩⟩
  · rintro ⟨hu, hv, hcentre⟩ z ⟨t, ht, rfl⟩
    change r < ρ (AffineMap.lineMap u v c) ∧ ρ (AffineMap.lineMap u v c) ≤ R at hcentre
    have hleft : ρ (AffineMap.lineMap u v (0 : ℝ)) ≤ R := by
      rw [AffineMap.lineMap_apply_zero]
      exact hu.2
    have hright : ρ (AffineMap.lineMap u v (1 : ℝ)) ≤ R := by
      rw [AffineMap.lineMap_apply_one]
      exact hv.2
    show r < ρ (AffineMap.lineMap u v t) ∧ ρ (AffineMap.lineMap u v t) ≤ R
    rw [hn] at hcentre hleft hright ⊢
    refine ⟨hcentre.1.trans_le (hmin t ht), max_le ?_ ?_⟩
    · exact (add_le_add_right ht.2 A).trans ((le_max_left _ _).trans hright)
    · exact (sub_le_sub_left ht.1 B).trans ((le_max_right _ _).trans hleft)

end SquareIce
