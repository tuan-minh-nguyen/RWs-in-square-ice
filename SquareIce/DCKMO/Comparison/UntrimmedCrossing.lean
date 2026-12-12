import SquareIce.DCKMO.Comparison.LongCrossing
import Mathlib.Data.Int.Interval

/-!
# Long crossings from unrestricted vertical paths

A vertical path from the bottom slit may make further visits to
the bottom row before it reaches the top. Either a clipped portion
starts in one of finitely many slits, or the original path already
crosses one of the two long rectangles. This extends the middle-strip
bound to the vertical event in DCKMO Theorem 3.1 (DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Set Filter MeasureTheory Topology SimpleGraph
open SquareIce Environment InfiniteVolume SquareIce.RaySpinkaGeneralHeight
open SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing
open SlitCrossingFamilies

/-- A high walk from the bottom slit to the top row, allowing
additional contacts with the two rows. -/
def middleStripVerticalEvent {n : ℕ} (I : Set ℤ) (k : ℤ) :
    Set (StripHeights (flatStripReference (3 * n))) :=
  {g | ∃ a z : Lattice, ∃ p : latticeGraph.Walk a z, a.2 = 0 ∧ z.2 = (n : ℤ) ∧ a.1 ∈ I ∧
    ∀ x ∈ p.support, x ∈ stripFaces n ∧ k ≤ middleStripHeight g.1 x}

theorem measurableSet_middleStripVerticalEvent {n : ℕ} (I : Set ℤ) (k : ℤ) :
    MeasurableSet (middleStripVerticalEvent (n := n) I k) := by
  convert measurableSet_middleStrip_highWalk (n := n) (stripFaces n)
    {x | x.2 = 0 ∧ x.1 ∈ I} {x | x.2 = (n : ℤ)} k using 1
  ext g
  constructor
  · rintro ⟨a, z, p, ha, hz, haI, hp⟩
    exact ⟨a, z, p, ⟨ha, haI⟩, hz, hp⟩
  · rintro ⟨a, z, p, ha, hz, hp⟩
    exact ⟨a, z, p, ha.1, hz, ha.2, hp⟩

private theorem exists_slit_of_column {w A B x : ℤ} (hw : 0 < w)
    (hA : A * w ≤ x) (hB : x ≤ B * w) :
    ∃ i ∈ Finset.Icc A B, x ∈ Set.Icc (i * w) ((i + 1) * w) := by
  let i := x / w
  have h₀ : i * w ≤ x := Int.ediv_mul_le x hw.ne'
  have h₁ : x < (i + 1) * w := by
    rw [add_mul, one_mul]
    have hdecomp : i * w + x % w = x := Int.ediv_mul_add_emod x w
    have := Int.emod_lt_of_pos x hw
    omega
  refine ⟨i, Finset.mem_Icc.mpr ⟨?_, ?_⟩, h₀, h₁.le⟩
  · by_contra! hh
    exact (not_lt_of_ge hA) (h₁.trans_le (mul_le_mul_of_nonneg_right (by omega) hw.le))
  · by_contra! hh
    exact (not_lt_of_ge (h₀.trans hB)) (mul_lt_mul_of_pos_right hh hw)

private theorem middleStrip_vertical_subset {n : ℕ} {w k b : ℤ} (hw : 0 < w) (hbk : b ≤ k) (m : ℕ) :
    let A := -((m : ℤ) + 1)
    let B := (m : ℤ) + 2
    let H (l r : ℤ) := {g : StripHeights (flatStripReference (3 * n)) |
      StripLongCrossing l r n (middleStripHeight g.1) b}
    middleStripVerticalEvent (Set.Icc 0 w) k ⊆ H w (B * w) ∪ (H (A * w) 0 ∪
      ⋃ i ∈ Finset.Icc A B, middleStripCrossingBetweenEvent (Set.Icc (i * w) ((i + 1) * w)) Set.univ k) := by
  classical
  intro A B H
  rintro g ⟨a, z, p, ha, hz, haI, hp⟩
  obtain ⟨u, v, q, hu, hv, hqpath, hsub, _, hbot, htop⟩ :=
    exists_clipped_stripCrossing p.bypass p.bypass_isPath ha hz
  have hq (x : Lattice) (hx : x ∈ q.support) := hp x (p.support_bypass_subset_support (hsub hx))
  have hup : u ∈ p.support := p.support_bypass_subset_support (hsub q.start_mem_support)
  let t := p.takeUntil u hup
  have hhigh (x : Lattice) (hx : x ∈ t.support) : x ∈ stripFaces n ∧ b ≤ middleStripHeight g.1 x :=
    ⟨(hp x (p.support_takeUntil_subset_support hup hx)).1,
      hbk.trans (hp x (p.support_takeUntil_subset_support hup hx)).2⟩
  by_cases hright : B * w < u.1
  · have hwB : w ≤ B * w := by
      calc
        w = 1 * w := (one_mul w).symm
        _ ≤ B * w := mul_le_mul_of_nonneg_right (by dsimp only [B]; omega) hw.le
    exact Or.inl (stripLongCrossing_of_walk t hwB haI.2 hright.le hhigh)
  by_cases hleft : u.1 < A * w
  · refine Or.inr (Or.inl (stripLongCrossing_of_walk t.reverse ?_ hleft.le haI.1 (fun x hx => ?_)))
    · exact mul_nonpos_of_nonpos_of_nonneg (by dsimp only [A]; omega) hw.le
    · exact hhigh x (by simpa only [Walk.support_reverse, List.mem_reverse] using hx)
  obtain ⟨i, hi, huI⟩ := exists_slit_of_column hw (le_of_not_gt hleft) (le_of_not_gt hright)
  refine Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ?_⟩⟩))
  exact ⟨⟨u, v, q, hu, hv, hqpath, fun x hx => (hq x hx).1.2, hbot, htop⟩,
    huI, Set.mem_univ _, fun x hx => (hq x hx).2⟩

section Limit

variable {n : ℕ} {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))} {φ : ℕ → ℕ}
variable (hφ : StrictMono φ)
variable (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
  (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
  (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))

include hφ hν in
/-- At aspect ratio `m + 1` in units of the slit width, the lower
bound holds for the unrestricted vertical probability. -/
theorem middleStrip_longCrossing_probability_ge_vertical (hne : Even (n : ℤ))
    {w K : ℤ} (hw : 0 < w) (hwe : Even w) (hwidth : 68 * (3 * w) ≤ (n : ℤ)) (hKn : K ≤ (n : ℤ))
    (hK : 124416 ≤ K) (hKe : Even K) (m : ℕ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let p := μ.real (middleStripVerticalEvent (Set.Icc 0 w) (K - 1))
    ((1 / 62208 : ℝ) * (p / (12 * (m + 2))) ^ 4) ^ (m + 1) ≤
      μ.real {g | StripLongCrossing w (((m : ℤ) + 2) * w) n (middleStripHeight g.1) (K / 15552)} := by
  classical
  intro μ p
  let A := -((m : ℤ) + 1)
  let B := (m : ℤ) + 2
  let k := K - 1
  let b := K / 15552
  let H (l r : ℤ) := {g : StripHeights (flatStripReference (3 * n)) |
    StripLongCrossing l r n (middleStripHeight g.1) b}
  let q := μ.real (H w (B * w))
  let V (I : Set ℤ) := middleStripCrossingBetweenEvent (n := n) I Set.univ k
  let t := μ.real (V (Set.Icc 0 w))
  let S := Finset.Icc A B
  let E (i : ℤ) := V (Set.Icc (i * w) ((i + 1) * w))
  let u := p / (12 * (m + 2))
  let c : ℝ := 1 / 62208
  have hu : 0 ≤ u := div_nonneg measureReal_nonneg (by positivity)
  have hcm : 0 ≤ c := by norm_num [c]
  have hbase : 0 ≤ c * u ^ 4 := mul_nonneg hcm (pow_nonneg hu _)
  change (c * u ^ 4) ^ (m + 1) ≤ q
  by_cases hbig : p / 4 ≤ q
  · have hu' : u ≤ p / 4 := by
      dsimp only [u]
      have hp : 0 ≤ p := measureReal_nonneg
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      exact div_le_div_of_nonneg_left hp (by norm_num) (by linarith)
    have hsmall : p / 4 ≤ 1 := by
      have hp : p ≤ 1 := measureReal_le_one
      linarith
    have hu₁ := hu'.trans hsmall
    have hpow : u ^ 4 ≤ u := by
      simpa only [pow_one] using (pow_le_pow_of_le_one hu hu₁ (by norm_num : 1 ≤ 4))
    have hc : c ≤ 1 := by norm_num [c]
    have hh : c * u ^ 4 ≤ p / 4 := (mul_le_of_le_one_left (pow_nonneg hu _) hc).trans (hpow.trans hu')
    have hpw := pow_le_pow_of_le_one hbase (hh.trans hsmall) (by omega : 1 ≤ m + 1)
    exact (by simpa only [pow_one] using hpw : (c * u ^ 4) ^ (m + 1) ≤ c * u ^ 4).trans (hh.trans hbig)
  have hleft : μ.real (H (A * w) 0) ≤ q := by
    have hm := middleStrip_longCrossing_translate_le hφ hν (l := A * w) (r := 0) (d := B * w)
      (mul_nonpos_of_nonpos_of_nonneg (by dsimp only [A]; omega) hw.le) (hwe.mul_left B) b
    have he : A * w + B * w = w := by dsimp only [A, B]; ring
    simpa only [H, q, zero_add, he] using hm
  have hE (i : ℤ) : μ.real (E i) ≤ t := by
    have hm := middleStripCrossingBetween_translate_le hφ hν (d := -(i * w))
      ((hwe.mul_left i).neg) (Set.Icc (i * w) ((i + 1) * w)) Set.univ k
    have he : {x | x - -(i * w) ∈ Set.Icc (i * w) ((i + 1) * w)} = Set.Icc 0 w := by
      ext x
      change (i * w ≤ x - -(i * w) ∧ x - -(i * w) ≤ (i + 1) * w) ↔ (0 ≤ x ∧ x ≤ w)
      rw [add_mul, one_mul]
      omega
    simpa only [he, Set.mem_univ, Set.ofPred_true] using hm
  have hS : S.card = 2 * (m + 2) := by
    change (Finset.Icc A B).card = 2 * (m + 2)
    rw [Int.card_Icc]
    dsimp only [A, B]
    omega
  have hsum : μ.real (⋃ i ∈ S, E i) ≤ 2 * (m + 2) * t := by
    refine (measureReal_biUnion_finset_le (μ := μ) S E).trans ?_
    calc
      (∑ i ∈ S, μ.real (E i)) ≤ ∑ _i ∈ S, t := Finset.sum_le_sum fun i _ => hE i
      _ = _ := by simp only [Finset.sum_const, hS, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
  have hcover := measureReal_mono (middleStrip_vertical_subset (n := n) hw (by omega : b ≤ k) m)
    (measure_ne_top μ _)
  have hp : p ≤ q + (q + 2 * (m + 2) * t) :=
    hcover.trans ((measureReal_union_le (μ := μ) _ _).trans
      (add_le_add le_rfl ((measureReal_union_le (μ := μ) _ _).trans (add_le_add hleft hsum))))
  have hpc : p / (4 * (m + 2)) ≤ t := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * ((m : ℝ) + 2))).mpr
    nlinarith only [hp, hbig]
  have heq : u = (p / (4 * (m + 2))) / 3 := by dsimp only [u]; rw [div_div]; congr 1; ring
  have hrel : u ≤ t / 3 := by
    rw [heq]
    exact div_le_div_of_nonneg_right hpc (by norm_num)
  have hlow := middleStrip_longCrossing_probability_ge_topRow hφ hν hne hw hwe hwidth hKn hK hKe m
  exact (pow_le_pow_left₀ hbase (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hrel 4) hcm) _).trans hlow

include hφ hν in
/-- The long rectangle of width `18 * n` used in DCKMO Theorem 3.1.
The vertical probability allows repeated row contacts. -/
theorem middleStrip_eighteen_crossing_probability_ge (hne : Even (n : ℤ))
    {K : ℤ} (hKn : K ≤ (n : ℤ)) (hK : 124416 ≤ K) (hKe : Even K) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let w := 2 * ((n : ℤ) / 408)
    let p := μ.real (middleStripVerticalEvent (Set.Icc 0 w) (K - 1))
    ((1 / 62208 : ℝ) * (p / 48012) ^ 4) ^ 4000 ≤
      μ.real {g | StripLongCrossing 0 (18 * (n : ℤ)) n (middleStripHeight g.1) (K / 15552)} := by
  intro μ w p
  have hw : 0 < w := by dsimp only [w]; omega
  have hwe : Even w := even_two_mul _
  have hwidth : 68 * (3 * w) ≤ (n : ℤ) := by dsimp only [w]; omega
  have hlong := middleStrip_longCrossing_probability_ge_vertical hφ hν hne hw hwe hwidth hKn hK hKe 3999
  change ((1 / 62208 : ℝ) * (p / (12 * (3999 + 2))) ^ 4) ^ ((3999 : ℕ) + 1) ≤
    μ.real {g | StripLongCrossing w (4001 * w) n (middleStripHeight g.1) (K / 15552)} at hlong
  rw [show (12 : ℝ) * (3999 + 2) = 48012 by norm_num, show (3999 : ℕ) + 1 = 4000 by decide] at hlong
  have htr := middleStrip_longCrossing_translate_le hφ hν (l := w) (r := 4001 * w) (d := -w)
    (by omega) hwe.neg (K / 15552)
  have htr' : μ.real {g | StripLongCrossing w (4001 * w) n (middleStripHeight g.1) (K / 15552)} ≤
      μ.real {g | StripLongCrossing 0 (4000 * w) n (middleStripHeight g.1) (K / 15552)} := by
    rw [show (4000 : ℤ) * w = 4001 * w + -w by ring, show (0 : ℤ) = w + -w by ring]
    exact htr
  refine hlong.trans (htr'.trans (measureReal_mono ?_ (measure_ne_top μ _)))
  rintro g ⟨a, z, s, ha, hz, hs⟩
  apply stripLongCrossing_of_walk s (by omega) ha.le
  · rw [hz]
    dsimp only [w]
    omega
  · exact fun x hx => ⟨⟨Set.mem_univ _, (hs x hx).1.2⟩, (hs x hx).2⟩

end Limit

end SquareIce.RaySpinka.DCKMOBoundaryPushing
