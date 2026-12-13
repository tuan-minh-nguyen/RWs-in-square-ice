import SquareIce.Components.Annuli.ContinuousArmLocalSupport
import SquareIce.DKKLM.Crossings.CylinderPathOrder
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.AddCircle.Real

set_option autoImplicit false
set_option warningAsError true

/-!
# Cyclic order across nested squares

We interpolate the centres and radii of two strictly nested squares. Their
intermediate boundaries are disjoint and cover the closed annulus. Parametrising
each boundary counterclockwise by its arclength divided by its radius identifies
the annulus with a cylinder. This gives the order comparison used in DKKLM,
arXiv:2603.06268v1, (341) and (343).
-/

open Set
open scoped unitInterval

namespace SquareIce

local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

private noncomputable def squarePoint (a : ℝ) : ℝ × ℝ :=
  (-1 + max 0 (min 2 a) - max 0 (min 2 (a - 4)),
   -1 + max 0 (min 2 (a - 2)) - max 0 (min 2 (a - 6)))

private theorem continuous_squarePoint : Continuous squarePoint := by
  unfold squarePoint
  fun_prop

private theorem squarePoint_spec {a : ℝ} (ha : a ∈ Ico 0 8) :
    squareDistance 0 (squarePoint a) = 1 ∧
      squareBoundaryArclength 0 1 (squarePoint a) = a := by
  by_cases h₂ : a ≤ 2
  · have he : squarePoint a = (a - 1, -1) := by
      simp only [squarePoint, min_eq_right h₂, max_eq_right ha.1,
        max_eq_left (show min 2 (a - 4) ≤ 0 from min_le_right _ _ |>.trans (by linarith)),
        max_eq_left (show min 2 (a - 2) ≤ 0 from min_le_right _ _ |>.trans (by linarith)),
        max_eq_left (show min 2 (a - 6) ≤ 0 from min_le_right _ _ |>.trans (by linarith)),
        sub_zero, add_zero, neg_add_eq_sub]
    constructor
    · rw [he]
      simpa [squareDistance] using (max_eq_right (abs_le.mpr
        ⟨show -1 ≤ a - 1 by linarith [ha.1], show a - 1 ≤ 1 by linarith⟩))
    · rw [he]
      simp [squareBoundaryArclength]
  · by_cases h₄ : a ≤ 4
    · have he : squarePoint a = (1, a - 3) := by
        simp only [squarePoint, min_eq_left (le_of_not_ge h₂),
          min_eq_right (show a - 2 ≤ 2 by linarith),
          max_eq_right (show (0 : ℝ) ≤ 2 by norm_num),
          max_eq_right (show 0 ≤ a - 2 by linarith),
          max_eq_left (show min 2 (a - 4) ≤ 0 from min_le_right _ _ |>.trans (by linarith)),
          max_eq_left (show min 2 (a - 6) ≤ 0 from min_le_right _ _ |>.trans (by linarith)),
          sub_zero]
        apply Prod.ext <;> ring
      constructor
      · rw [he]
        simpa [squareDistance] using (max_eq_left (abs_le.mpr
          ⟨show -1 ≤ a - 3 by linarith, show a - 3 ≤ 1 by linarith⟩))
      · rw [he]
        simp [squareBoundaryArclength, show a - 3 ≠ -1 by linarith]
    · by_cases h₆ : a ≤ 6
      · have he : squarePoint a = (5 - a, 1) := by
          simp only [squarePoint, min_eq_left (le_of_not_ge h₂),
            min_eq_left (show 2 ≤ a - 2 by linarith),
            min_eq_right (show a - 4 ≤ 2 by linarith),
            max_eq_right (show (0 : ℝ) ≤ 2 by norm_num),
            max_eq_right (show 0 ≤ a - 4 by linarith),
            max_eq_left (show min 2 (a - 6) ≤ 0 from min_le_right _ _ |>.trans (by linarith)),
            sub_zero]
          apply Prod.ext <;> ring
        constructor
        · rw [he]
          simpa [squareDistance] using (max_eq_right (abs_le.mpr
            ⟨show -1 ≤ 5 - a by linarith, show 5 - a ≤ 1 by linarith⟩))
        · rw [he]
          norm_num [squareBoundaryArclength, show 5 - a ≠ 1 by linarith]
      · have he : squarePoint a = (-1, 7 - a) := by
          simp only [squarePoint, min_eq_left (le_of_not_ge h₂),
            min_eq_left (show 2 ≤ a - 2 by linarith),
            min_eq_left (show 2 ≤ a - 4 by linarith),
            min_eq_right (show a - 6 ≤ 2 by linarith [ha.2]),
            max_eq_right (show (0 : ℝ) ≤ 2 by norm_num),
            max_eq_right (show 0 ≤ a - 6 by linarith)]
          apply Prod.ext <;> ring
        constructor
        · rw [he]
          simpa [squareDistance] using (max_eq_left (abs_le.mpr
            ⟨show -1 ≤ 7 - a by linarith [ha.2], show 7 - a ≤ 1 by linarith⟩))
        · rw [he]
          norm_num [squareBoundaryArclength, show 7 - a ≠ 1 by linarith,
            show 7 - a ≠ -1 by linarith [ha.2]]

private noncomputable def squareCirclePoint : AddCircle (8 : ℝ) → ℝ × ℝ :=
  AddCircle.liftIco 8 0 squarePoint

private theorem continuous_squareCirclePoint : Continuous squareCirclePoint := by
  exact AddCircle.liftIco_zero_continuous (p := 8) (f := squarePoint) (by norm_num [squarePoint])
    continuous_squarePoint.continuousOn

private theorem squareCirclePoint_coe {a : ℝ} (ha : a ∈ Ico 0 8) :
    squareCirclePoint (a : AddCircle (8 : ℝ)) = squarePoint a := by
  exact AddCircle.liftIco_zero_coe_apply (f := squarePoint) ha

private theorem squareCirclePoint_dist (a : AddCircle (8 : ℝ)) :
    squareDistance 0 (squareCirclePoint a) = 1 := by
  let b := AddCircle.equivIco 8 0 a
  have hb : (b : ℝ) ∈ Ico 0 8 := by simpa only [zero_add] using b.property
  have he : ((b : ℝ) : AddCircle (8 : ℝ)) = a := AddCircle.coe_equivIco
  rw [← he, squareCirclePoint_coe hb]
  exact (squarePoint_spec hb).1

private theorem squareCirclePoint_injective : Function.Injective squareCirclePoint := by
  intro a b h
  let ha := AddCircle.equivIco 8 0 a
  let hb := AddCircle.equivIco 8 0 b
  have ea : ((ha : ℝ) : AddCircle (8 : ℝ)) = a := AddCircle.coe_equivIco
  have eb : ((hb : ℝ) : AddCircle (8 : ℝ)) = b := AddCircle.coe_equivIco
  have hma : (ha : ℝ) ∈ Ico 0 8 := by simpa only [zero_add] using ha.property
  have hmb : (hb : ℝ) ∈ Ico 0 8 := by simpa only [zero_add] using hb.property
  rw [← ea, ← eb, squareCirclePoint_coe hma, squareCirclePoint_coe hmb] at h
  rw [← ea, ← eb, ← (squarePoint_spec hma).2, ← (squarePoint_spec hmb).2, h]

private theorem squareCirclePoint_boundaryArclength {z : ℝ × ℝ}
    (hz : squareDistance 0 z = 1) :
    squareCirclePoint (↑(squareBoundaryArclength 0 1 z)) = z := by
  have ha : squareBoundaryArclength 0 1 z ∈ Ico 0 8 := by
    simpa only [mul_one] using squareBoundaryArclength_mem_Ico zero_lt_one hz
  rw [squareCirclePoint_coe ha]
  exact squareBoundaryArclength_injOn 0 (squarePoint_spec ha).1 hz (squarePoint_spec ha).2

private theorem squareDistance_add_smul (x u : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    squareDistance x (x + r • u) = r * squareDistance 0 u := by
  rw [squareDistance_eq_dist, squareDistance_eq_dist, dist_eq_norm, dist_zero_right]
  have hsub : x + r • u - x = r • u := by abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]

private theorem squareBoundaryArclength_add_smul (x u : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    squareBoundaryArclength x r (x + r • u) = r * squareBoundaryArclength 0 1 u := by
  have h₁ : (x + r • u).1 - x.1 = r * u.1 := by
    change x.1 + r * u.1 - x.1 = r * u.1
    ring
  have h₂ : (x + r • u).2 - x.2 = r * u.2 := by
    change x.2 + r * u.2 - x.2 = r * u.2
    ring
  have h (a b : ℝ) : r * a = r * b ↔ a = b :=
    ⟨fun hab => mul_left_cancel₀ hr.ne' hab, congrArg (fun c => r * c)⟩
  have hneg : r * u.2 = -r ↔ u.2 = -1 := by simpa only [mul_neg, mul_one] using h u.2 (-1)
  have hpos₁ : r * u.1 = r ↔ u.1 = 1 := by simpa only [mul_one] using h u.1 1
  have hpos₂ : r * u.2 = r ↔ u.2 = 1 := by simpa only [mul_one] using h u.2 1
  simp only [squareBoundaryArclength, h₁, h₂, Prod.fst_zero, Prod.snd_zero, sub_zero,
    hneg, hpos₁, hpos₂]
  split_ifs <;> ring

private theorem squareCirclePoint_place (x : ℝ × ℝ) {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ}
    (hz : squareDistance x z = r) :
    x + r • squareCirclePoint (↑(squareBoundaryArclength x r z / r)) = z := by
  let u := r⁻¹ • (z - x)
  have he : x + r • u = z := by simp [u, smul_smul, hr.ne']
  have hnorm : r * squareDistance 0 u = r := by
    rw [← squareDistance_add_smul x u hr.le, he, hz]
  have hu : squareDistance 0 u = 1 := mul_left_cancel₀ hr.ne' (by simpa only [mul_one] using hnorm)
  have hangle : squareBoundaryArclength x r z / r = squareBoundaryArclength 0 1 u := by
    rw [← he, squareBoundaryArclength_add_smul x u hr]
    exact mul_div_cancel_left₀ _ hr.ne'
  rw [hangle, squareCirclePoint_boundaryArclength hu, he]

private noncomputable def midwayCentre (x y : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  x + t • (y - x)

private noncomputable def midwayRadius (r R : ℝ) (t : ℝ) : ℝ :=
  r + t * (R - r)

private theorem continuous_midwayCentre (x y : ℝ × ℝ) : Continuous (midwayCentre x y) := by
  unfold midwayCentre
  fun_prop

private theorem continuous_midwayRadius (r R : ℝ) : Continuous (midwayRadius r R) := by
  unfold midwayRadius
  fun_prop

private theorem midwayRadius_pos {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {t : ℝ} (ht : 0 ≤ t) : 0 < midwayRadius r R t :=
  add_pos_of_pos_of_nonneg hr (mul_nonneg ht (sub_pos.mpr hR).le)

private theorem dist_midwayCentre (x y : ℝ × ℝ) {t u : ℝ} (h : t ≤ u) :
    dist (midwayCentre x y u) (midwayCentre x y t) = (u - t) * dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  have he : midwayCentre x y u - midwayCentre x y t = (u - t) • (y - x) := by
    rw [sub_smul]
    unfold midwayCentre
    abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]

private theorem midwayRadius_add_dist_lt (x y : ℝ × ℝ) {r R : ℝ}
    (h : dist y x < R - r) {t u : ℝ} (htu : t < u) :
    midwayRadius r R t + dist (midwayCentre x y u) (midwayCentre x y t) <
      midwayRadius r R u := by
  rw [dist_midwayCentre x y htu.le]
  have hmul := mul_lt_mul_of_pos_left h (sub_pos.mpr htu)
  unfold midwayRadius
  linarith

private theorem midwayCentre_zero (x y : ℝ × ℝ) : midwayCentre x y 0 = x := by
  simp [midwayCentre]

private theorem midwayCentre_one (x y : ℝ × ℝ) : midwayCentre x y 1 = y := by
  simp [midwayCentre]

private theorem midwayRadius_zero (r R : ℝ) : midwayRadius r R 0 = r := by
  simp [midwayRadius]

private theorem midwayRadius_one (r R : ℝ) : midwayRadius r R 1 = R := by
  simp [midwayRadius]

private theorem midwayRadius_add_dist_le (x y : ℝ × ℝ) {r R : ℝ}
    (h : dist y x < R - r) {t u : ℝ} (htu : t ≤ u) :
    midwayRadius r R t + dist (midwayCentre x y u) (midwayCentre x y t) ≤
      midwayRadius r R u := by
  rcases htu.eq_or_lt with rfl | htu
  · simp
  · exact (midwayRadius_add_dist_lt x y h htu).le

private noncomputable def squareAnnulusPoint (x y : ℝ × ℝ) (r R : ℝ)
    (p : I × AddCircle (8 : ℝ)) : ℝ × ℝ :=
  midwayCentre x y p.1 + midwayRadius r R p.1 • squareCirclePoint p.2

private theorem squareAnnulusPoint_dist (x y : ℝ × ℝ) {r R : ℝ} (hr : 0 < r)
    (hR : r < R) (p : I × AddCircle (8 : ℝ)) :
    dist (squareAnnulusPoint x y r R p) (midwayCentre x y p.1) = midwayRadius r R p.1 := by
  rw [← squareDistance_eq_dist, squareAnnulusPoint,
    squareDistance_add_smul _ _ (midwayRadius_pos hr hR p.1.2.1).le,
    squareCirclePoint_dist, mul_one]

private def nestedSquareAnnulus (x y : ℝ × ℝ) (r R : ℝ) : Set (ℝ × ℝ) :=
  {z | r ≤ dist z x ∧ dist z y ≤ R}

private theorem squareAnnulusPoint_mem (x y : ℝ × ℝ) {r R : ℝ} (hr : 0 < r)
    (h : dist y x < R - r) (p : I × AddCircle (8 : ℝ)) :
    squareAnnulusPoint x y r R p ∈ nestedSquareAnnulus x y r R := by
  have hR : r < R := by linarith [dist_nonneg (x := y) (y := x)]
  have hp := squareAnnulusPoint_dist x y hr hR p
  have hx := midwayRadius_add_dist_le x y h p.1.2.1
  rw [midwayCentre_zero, midwayRadius_zero, dist_comm _ x] at hx
  have hy := midwayRadius_add_dist_le x y h p.1.2.2
  rw [midwayCentre_one, midwayRadius_one, dist_comm y] at hy
  refine ⟨?_, ?_⟩
  · linarith [dist_triangle (squareAnnulusPoint x y r R p) x (midwayCentre x y p.1)]
  · linarith [dist_triangle (squareAnnulusPoint x y r R p) (midwayCentre x y p.1) y]

private theorem eq_of_dist_midwayCentre_eq (x y : ℝ × ℝ) {r R : ℝ}
    (h : dist y x < R - r) {z : ℝ × ℝ} {a b : ℝ}
    (ha : dist z (midwayCentre x y a) = midwayRadius r R a)
    (hb : dist z (midwayCentre x y b) = midwayRadius r R b) :
    a = b := by
  have hnot {t u : ℝ} (ht : dist z (midwayCentre x y t) = midwayRadius r R t)
      (hu : dist z (midwayCentre x y u) = midwayRadius r R u) (hlt : t < u) : False := by
    have hstep := midwayRadius_add_dist_lt x y h hlt
    rw [dist_comm (midwayCentre x y u)] at hstep
    linarith [dist_triangle z (midwayCentre x y t) (midwayCentre x y u)]
  exact le_antisymm (le_of_not_gt (hnot hb ha)) (le_of_not_gt (hnot ha hb))

private theorem squareAnnulusPoint_injective (x y : ℝ × ℝ) {r R : ℝ} (hr : 0 < r)
    (h : dist y x < R - r) : Function.Injective (squareAnnulusPoint x y r R) := by
  have hR : r < R := by linarith [dist_nonneg (x := y) (y := x)]
  rintro ⟨a, u⟩ ⟨b, v⟩ he
  have ha := squareAnnulusPoint_dist x y hr hR (a, u)
  have hb := squareAnnulusPoint_dist x y hr hR (b, v)
  rw [← he] at hb
  have hab : a = b := Subtype.ext (eq_of_dist_midwayCentre_eq x y h ha hb)
  subst b
  change midwayCentre x y a + midwayRadius r R a • squareCirclePoint u =
    midwayCentre x y a + midwayRadius r R a • squareCirclePoint v at he
  have hs := add_left_cancel he
  have hrad : midwayRadius r R a ≠ 0 := (midwayRadius_pos hr hR a.2.1).ne'
  have hpoint := congrArg (fun z : ℝ × ℝ => (midwayRadius r R a)⁻¹ • z) hs
  simp only [smul_smul, inv_mul_cancel₀ hrad, one_smul] at hpoint
  rw [squareCirclePoint_injective hpoint]

/-- Interpolation between strictly nested squares parametrises their closed
annulus by one radial variable and counterclockwise arclength. -/
private noncomputable def squareAnnulusHomeomorph (x y : ℝ × ℝ) {r R : ℝ}
    (hr : 0 < r) (h : dist y x < R - r) :
    (I × AddCircle (8 : ℝ)) ≃ₜ nestedSquareAnnulus x y r R := by
  let f (p : I × AddCircle (8 : ℝ)) : nestedSquareAnnulus x y r R :=
    ⟨squareAnnulusPoint x y r R p, squareAnnulusPoint_mem x y hr h p⟩
  have hinj : Function.Injective f := fun _ _ hp =>
    squareAnnulusPoint_injective x y hr h (congrArg Subtype.val hp)
  have hsurj : Function.Surjective f := by
    intro z
    let F (t : ℝ) := dist z.val (midwayCentre x y t) - midwayRadius r R t
    have hF : Continuous F :=
      (continuous_const.dist (continuous_midwayCentre x y)).sub (continuous_midwayRadius r R)
    have hzero : F 0 = dist z.val x - r := by
      simp only [F, midwayCentre_zero, midwayRadius_zero]
    have hone : F 1 = dist z.val y - R := by
      simp only [F, midwayCentre_one, midwayRadius_one]
    obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc' zero_le_one hF.continuousOn
      (show (0 : ℝ) ∈ Icc (F 1) (F 0) from
        ⟨by rw [hone]; exact sub_nonpos.mpr z.2.2, by rw [hzero]; exact sub_nonneg.mpr z.2.1⟩)
    have hR : r < R := by linarith [dist_nonneg (x := y) (y := x)]
    have hp : squareDistance (midwayCentre x y t) z.val = midwayRadius r R t := by
      rw [squareDistance_eq_dist]
      exact sub_eq_zero.mp hFt
    refine ⟨(⟨t, ht⟩, ↑(squareBoundaryArclength (midwayCentre x y t) (midwayRadius r R t)
      z.val / midwayRadius r R t)), Subtype.ext ?_⟩
    exact squareCirclePoint_place _ (midwayRadius_pos hr hR ht.1) hp
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact ((continuous_midwayCentre x y).comp (continuous_subtype_val.comp continuous_fst)).add
      (((continuous_midwayRadius r R).comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_squareCirclePoint.comp continuous_snd))
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf

private theorem squareAnnulusHomeomorph_symm_inner (x y : ℝ × ℝ) {r R : ℝ}
    (hr : 0 < r) (h : dist y x < R - r) (z : nestedSquareAnnulus x y r R)
    (hz : squareDistance x z.val = r) :
    (squareAnnulusHomeomorph x y hr h).symm z =
      (0, ↑(squareBoundaryArclength x r z.val / r)) := by
  apply (squareAnnulusHomeomorph x y hr h).injective
  rw [Homeomorph.apply_symm_apply]
  apply Eq.symm
  apply Subtype.ext
  change midwayCentre x y 0 + midwayRadius r R 0 •
    squareCirclePoint (↑(squareBoundaryArclength x r z.val / r)) = z.val
  rw [midwayCentre_zero, midwayRadius_zero]
  exact squareCirclePoint_place x hr hz

private theorem squareAnnulusHomeomorph_symm_outer (x y : ℝ × ℝ) {r R : ℝ}
    (hr : 0 < r) (h : dist y x < R - r) (z : nestedSquareAnnulus x y r R)
    (hz : squareDistance y z.val = R) :
    (squareAnnulusHomeomorph x y hr h).symm z =
      (1, ↑(squareBoundaryArclength y R z.val / R)) := by
  apply (squareAnnulusHomeomorph x y hr h).injective
  rw [Homeomorph.apply_symm_apply]
  apply Eq.symm
  apply Subtype.ext
  change midwayCentre x y 1 + midwayRadius r R 1 •
    squareCirclePoint (↑(squareBoundaryArclength y R z.val / R)) = z.val
  rw [midwayCentre_one, midwayRadius_one]
  exact squareCirclePoint_place y (by linarith [dist_nonneg (x := y) (y := x)]) hz

/-- Disjoint crossings between nested squares preserve the cyclic order of
their endpoints, measured counterclockwise on each boundary. -/
theorem cyclicallyOrdered_iff_of_disjoint_nestedSquare_paths
    {ι : Type*} [Preorder ι] {x y : ℝ × ℝ} {r R : ℝ}
    (hr : 0 < r) (h : dist y x < R - r)
    {s e : ι → ℝ × ℝ} (γ : ∀ i, Path (s i) (e i))
    (hs : ∀ i, squareDistance x (s i) = r)
    (he : ∀ i, squareDistance y (e i) = R)
    (hγ : ∀ i z, z ∈ range (γ i) → r ≤ dist z x ∧ dist z y ≤ R)
    (hd : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j)))) :
    CyclicallyOrdered (fun i => (↑(squareBoundaryArclength x r (s i) / r) : AddCircle (8 : ℝ))) ↔
      CyclicallyOrdered (fun i => (↑(squareBoundaryArclength y R (e i) / R) : AddCircle (8 : ℝ))) := by
  let H := squareAnnulusHomeomorph x y hr h
  let u (i : ι) (t : I) : nestedSquareAnnulus x y r R :=
    ⟨γ i t, hγ i _ (mem_range_self t)⟩
  let proj (p : I × AddCircle (8 : ℝ)) : ℝ × AddCircle (8 : ℝ) := (p.1.val, p.2)
  have hproj : Continuous proj :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hp (i : ι) : Continuous (fun t => proj (H.symm (u i t))) :=
    hproj.comp (H.symm.continuous.comp ((γ i).continuous.subtype_mk _))
  let P (i : ι) : Path ((0 : ℝ), (↑(squareBoundaryArclength x r (s i) / r) : AddCircle (8 : ℝ)))
      (1, ↑(squareBoundaryArclength y R (e i) / R)) :=
    ⟨⟨fun t => proj (H.symm (u i t)), hp i⟩,
      by
        change proj (H.symm (u i 0)) = _
        rw [squareAnnulusHomeomorph_symm_inner x y hr h (u i 0)
          (by change squareDistance x (γ i 0) = r; rw [(γ i).source, hs])]
        change ((0 : ℝ), ((squareBoundaryArclength x r (γ i 0) / r : ℝ) : AddCircle (8 : ℝ))) = _
        rw [(γ i).source],
      by
        change proj (H.symm (u i 1)) = _
        rw [squareAnnulusHomeomorph_symm_outer x y hr h (u i 1)
          (by change squareDistance y (γ i 1) = R; rw [(γ i).target, he])]
        change ((1 : ℝ), ((squareBoundaryArclength y R (γ i 1) / R : ℝ) : AddCircle (8 : ℝ))) = _
        rw [(γ i).target]⟩
  apply cyclicallyOrdered_iff_of_disjoint_cylinder_paths (by norm_num) P
  · intro i t
    exact (H.symm (u i t)).1.2
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨t, ht⟩ ⟨v, hv⟩
    have hP : H.symm (u j v) = H.symm (u i t) := by
      have hp' : proj (H.symm (u j v)) = proj (H.symm (u i t)) := hv.trans ht.symm
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hp')) (congrArg (fun z : ℝ × AddCircle (8 : ℝ) => z.2) hp')
    have huv : γ j v = γ i t := congrArg Subtype.val (H.symm.injective hP)
    exact Set.disjoint_left.mp (hd hij) ⟨t, rfl⟩ ⟨v, huv⟩

end SquareIce
