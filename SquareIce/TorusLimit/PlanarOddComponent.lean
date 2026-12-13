import SquareIce.TorusLimit.AgreementPlanarGeometry
import SquareIce.Components.Geometry.OddOpenStepCorners
import SquareIce.Components.Geometry.BoundedOddComponent
import SquareIce.TorusLimit.DualBoundaryCycle

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set Filter Topology
namespace SquareIce.TorusLimit
open InfiniteVolume

/-- Manhatten distance on the real face plane. -/
def l1Dist (p q : ℝ × ℝ) : ℝ := |p.1 - q.1| + |p.2 - q.2|

lemma l1Dist_comm (p q : ℝ × ℝ) : l1Dist p q = l1Dist q p := by
  simp only [l1Dist, abs_sub_comm]

lemma l1Dist_triangle (p q r : ℝ × ℝ) : l1Dist p r ≤ l1Dist p q + l1Dist q r := by
  unfold l1Dist
  calc
    |p.1 - r.1| + |p.2 - r.2| =
        |(p.1 - q.1) + (q.1 - r.1)| + |(p.2 - q.2) + (q.2 - r.2)| := by
          congr 1 <;> ring_nf
    _ ≤ (|p.1 - q.1| + |q.1 - r.1|) + (|p.2 - q.2| + |q.2 - r.2|) :=
      add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ = (|p.1 - q.1| + |p.2 - q.2|) + (|q.1 - r.1| + |q.2 - r.2|) := by ring_nf

lemma dist_le_l1Dist (p q : ℝ × ℝ) : dist p q ≤ l1Dist p q := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

lemma l1Dist_le_two_mul_dist (p q : ℝ × ℝ) : l1Dist p q ≤ 2 * dist p q := by
  unfold l1Dist
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hx : |p.1 - q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_left _ _
  have hy : |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
  linarith

/-- The closed Voronoi diamond of one odd face. -/
def closedOddDiamond (v : Lattice) : Set (ℝ × ℝ) :=
  {p | l1Dist p (Pick.toReal v) ≤ 1}

lemma isClosed_closedOddDiamond (v : Lattice) : IsClosed (closedOddDiamond v) := by
  apply isClosed_le _ continuous_const
  exact (continuous_fst.sub continuous_const).abs.add
    (continuous_snd.sub continuous_const).abs

lemma l1Dist_toReal_eq_abs_add_abs (v w : Lattice) :
    l1Dist (Pick.toReal v) (Pick.toReal w) =
      (|v.1 - w.1| + |v.2 - w.2| : ℤ) := by
  unfold l1Dist Pick.toReal
  push_cast
  rfl

lemma toReal_mem_closedOddDiamond (v : Lattice) : Pick.toReal v ∈ closedOddDiamond v := by
  simp [closedOddDiamond, l1Dist]

/-- A two-dimensional real identity used to tile the face plane. -/
lemma abs_add_abs_eq_max (x y : ℝ) :
    |x| + |y| = max |x + y| |x - y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy),
      max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (sub_nonneg.mpr (show y ≤ x by linarith)),
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring_nf
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (sub_nonpos.mpr (show x ≤ y by linarith)),
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring_nf
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (by linarith : x + y ≤ 0),
      max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring_nf

/-- Every real point belongs to a closed odd-face diamond. -/
theorem exists_oddFace_mem_closedOddDiamond (p : ℝ × ℝ) :
    ∃ v : Lattice, OddFace v ∧ p ∈ closedOddDiamond v := by
  let i := ⌊(p.1 + p.2) / 2⌋
  let j := ⌊(p.1 - p.2) / 2⌋
  let v : Lattice := (i + j + 1, i - j)
  have hodd : OddFace v := ⟨i, by dsimp [v]; omega⟩
  have hvs : (Pick.toReal v).1 + (Pick.toReal v).2 = 2 * (i : ℝ) + 1 := by
    simp only [Pick.toReal, v, Int.cast_add, Int.cast_sub, Int.cast_one]
    ring_nf
  have hvd : (Pick.toReal v).1 - (Pick.toReal v).2 = 2 * (j : ℝ) + 1 := by
    simp only [Pick.toReal, v, Int.cast_add, Int.cast_sub, Int.cast_one]
    ring_nf
  have his : 2 * (i : ℝ) ≤ p.1 + p.2 := by
    linarith [Int.floor_le ((p.1 + p.2) / 2)]
  have hjs : p.1 + p.2 < 2 * (i : ℝ) + 2 := by
    linarith [Int.lt_floor_add_one ((p.1 + p.2) / 2)]
  have hid : 2 * (j : ℝ) ≤ p.1 - p.2 := by
    linarith [Int.floor_le ((p.1 - p.2) / 2)]
  have hjd : p.1 - p.2 < 2 * (j : ℝ) + 2 := by
    linarith [Int.lt_floor_add_one ((p.1 - p.2) / 2)]
  refine ⟨v, hodd, ?_⟩
  change |p.1 - (Pick.toReal v).1| + |p.2 - (Pick.toReal v).2| ≤ 1
  rw [abs_add_abs_eq_max]
  have heqsum : (p.1 - (Pick.toReal v).1) + (p.2 - (Pick.toReal v).2) =
      p.1 + p.2 - (2 * (i : ℝ) + 1) := by
    linear_combination -hvs
  have heqsub : (p.1 - (Pick.toReal v).1) - (p.2 - (Pick.toReal v).2) =
      p.1 - p.2 - (2 * (j : ℝ) + 1) := by
    linear_combination -hvd
  have hsum : |(p.1 - (Pick.toReal v).1) + (p.2 - (Pick.toReal v).2)| ≤ 1 := by
    rw [heqsum, abs_le]
    constructor <;> nlinarith
  have hsub : |(p.1 - (Pick.toReal v).1) - (p.2 - (Pick.toReal v).2)| ≤ 1 := by
    rw [heqsub, abs_le]
    constructor <;> nlinarith
  exact max_le hsum hsub

/-- A square between two odd cells and a point of its even diagonal cannot
appear in the complement of the embedded agreement edges. -/
lemma oddOpenStep_of_sharedSegment_of_notMem
    {h : Lattice → ℤ} {v w u z : Lattice} {p : ℝ × ℝ}
    (hd : DiagonalAdjacent v w) (hv : OddFace v)
    (hu : EvenFace u) (hz : EvenFace z)
    (huv : Adjacent u v) (huw : Adjacent u w)
    (hzv : Adjacent z v) (hzw : Adjacent z w)
    (huz : DiagonalAdjacent u z) (hseg : p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z))
    (hp : p ∉ embeddedAgreementEdges h) : OddOpenStep h v w := by
  refine ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, fun hs => ?_⟩
  exact hp ⟨u, z, ⟨huz, hu, hs⟩, hseg⟩

/-- The common part of two northeast-neighbouring closed diamonds is on their
shared even diagonal. -/
lemma mem_sharedSegment_northeast {v : Lattice} {p : ℝ × ℝ}
    (hv : p ∈ closedOddDiamond v) (hw : p ∈ closedOddDiamond (v + (1, 1))) :
    p ∈ segment ℝ (Pick.toReal (v + (1, 0))) (Pick.toReal (v + (0, 1))) := by
  let x := p.1 - (v.1 : ℝ)
  let y := p.2 - (v.2 : ℝ)
  have h1 : |x| + |y| ≤ 1 := hv
  have h2 : |x - 1| + |y - 1| ≤ 1 := by
    change |p.1 - (Pick.toReal (v + (1, 1))).1| +
      |p.2 - (Pick.toReal (v + (1, 1))).2| ≤ 1 at hw
    simpa only [Pick.toReal, Prod.fst_add, Prod.snd_add, Prod.fst_one,
      Prod.snd_one, Int.cast_add, Int.cast_one, x, y, sub_add_eq_sub_sub] using hw
  have hx : 0 ≤ x := by
      rcases abs_cases x with h | h <;> rcases abs_cases y with h | h <;>
      rcases abs_cases (x - 1) with k | k <;> rcases abs_cases (y - 1) with l | l <;>
      simp only [h, k, l] at h1 h2 <;> nlinarith
  have hy : 0 ≤ y := by
      rcases abs_cases x with h | h <;> rcases abs_cases y with h | h <;>
      rcases abs_cases (x - 1) with k | k <;> rcases abs_cases (y - 1) with l | l <;>
      simp only [h, k, l] at h1 h2 <;> nlinarith
  have hxy : x + y = 1 := by
    rcases abs_cases x with h | h <;> rcases abs_cases y with h | h <;>
      rcases abs_cases (x - 1) with k | k <;> rcases abs_cases (y - 1) with l | l <;>
      simp only [h, k, l] at h1 h2 <;> nlinarith
  rw [segment_eq_image]
  refine ⟨y, ⟨hy, by nlinarith⟩, ?_⟩
  apply Prod.ext <;>
    simp [Pick.toReal, Int.cast_add, Int.cast_one] <;>
    dsimp [x, y] at hxy ⊢ <;> nlinarith

/-- If a point off the agreement graph lies in both a diamond and its northeast
neighbour, their odd centres are joined by an actual open step. -/
lemma oddOpenStep_of_northeast_shared {h : Lattice → ℤ} {v : Lattice}
    (hvodd : OddFace v) {p : ℝ × ℝ} (hp : p ∉ embeddedAgreementEdges h)
    (hv : p ∈ closedOddDiamond v) (hw : p ∈ closedOddDiamond (v + (1, 1))) :
    OddOpenStep h v (v + (1, 1)) := by
  rw [oddOpenStep_add_one_one_iff hvodd]
  intro hs
  have hu : EvenFace (v + (1, 0)) := evenFace_east_of_oddFace hvodd
  exact hp ⟨v + (1, 0), v + (0, 1),
    ⟨Or.inr (Or.inr (Or.inr (by
        apply Prod.ext
        · dsimp
          omega
        · dsimp
          omega))), hu, hs⟩, mem_sharedSegment_northeast hv hw⟩


/-- Southeast counterpart of the shared northeast diagonal. -/
lemma mem_sharedSegment_southeast {v : Lattice} {p : ℝ × ℝ}
    (hv : p ∈ closedOddDiamond v) (hw : p ∈ closedOddDiamond (v + (1, -1))) :
    p ∈ segment ℝ (Pick.toReal (v + (1, 0))) (Pick.toReal (v + (0, -1))) := by
  let x := p.1 - (v.1 : ℝ)
  let y := p.2 - (v.2 : ℝ)
  have h1 : |x| + |y| ≤ 1 := hv
  have h2 : |x - 1| + |y + 1| ≤ 1 := by
    change |p.1 - (Pick.toReal (v + (1, -1))).1| +
      |p.2 - (Pick.toReal (v + (1, -1))).2| ≤ 1 at hw
    convert hw using 2 <;> (simp [Pick.toReal, x, y]; ring_nf)
  have hx : 0 ≤ x := by
    rcases abs_cases x with h | h <;> rcases abs_cases y with h | h <;>
      rcases abs_cases (x - 1) with k | k <;> rcases abs_cases (y + 1) with l | l <;>
      simp only [h, k, l] at h1 h2 <;> nlinarith
  have hy : y ≤ 0 := by
    rcases abs_cases x with h | h <;> rcases abs_cases y with h | h <;>
      rcases abs_cases (x - 1) with k | k <;> rcases abs_cases (y + 1) with l | l <;>
      simp only [h, k, l] at h1 h2 <;> nlinarith
  have hxy : x - y = 1 := by
    rcases abs_cases x with h | h <;> rcases abs_cases y with h | h <;>
      rcases abs_cases (x - 1) with k | k <;> rcases abs_cases (y + 1) with l | l <;>
      simp only [h, k, l] at h1 h2 <;> nlinarith
  rw [segment_eq_image]
  refine ⟨-y, ⟨neg_nonneg.mpr hy, by nlinarith⟩, ?_⟩
  apply Prod.ext <;>
    simp [Pick.toReal, Int.cast_add, Int.cast_neg, Int.cast_one] <;>
    dsimp [x, y] at hxy ⊢ <;> nlinarith

/-- Southeast shared diamond cells give an actual open step. -/
lemma oddOpenStep_of_southeast_shared {h : Lattice → ℤ} {v : Lattice}
    (hvodd : OddFace v) {p : ℝ × ℝ} (hp : p ∉ embeddedAgreementEdges h)
    (hv : p ∈ closedOddDiamond v) (hw : p ∈ closedOddDiamond (v + (1, -1))) :
    OddOpenStep h v (v + (1, -1)) := by
  rw [oddOpenStep_add_one_neg_one_iff hvodd]
  intro hs
  have hu : EvenFace (v + (1, 0)) := evenFace_east_of_oddFace hvodd
  exact hp ⟨v + (1, 0), v + (0, -1),
    ⟨Or.inr (Or.inl (by
        apply Prod.ext
        · dsimp
          omega
        · dsimp
          omega)), hu, hs⟩, mem_sharedSegment_southeast hv hw⟩

/-- Two eastward axial diamonds induce two actual open steps through their
northeast auxiliary cell. -/
lemma eqvGen_oddOpenStep_east_two {h : Lattice → ℤ} {v : Lattice}
    (hvodd : OddFace v) {p : ℝ × ℝ} (hp : p ∉ embeddedAgreementEdges h)
    (hv : p ∈ closedOddDiamond v) (hw : p ∈ closedOddDiamond (v + (2, 0))) :
    Relation.EqvGen (OddOpenStep h) v (v + (2, 0)) := by
  let x := p.1 - (v.1 : ℝ)
  let y := p.2 - (v.2 : ℝ)
  have h1 : |x| + |y| ≤ 1 := hv
  have h2 : |x - 2| + |y| ≤ 1 := by
    simp [closedOddDiamond, l1Dist, Pick.toReal] at hw
    convert hw using 2
    all_goals (dsimp [x, y]; ring_nf)
  have hx : x = 1 := by
    rcases abs_cases x with h | h <;> rcases abs_cases y with h | h <;>
      rcases abs_cases (x - 2) with k | k <;>
      simp only [h, k] at h1 h2 <;> nlinarith
  have hy : y = 0 := by
    rcases abs_cases x with h | h <;> rcases abs_cases y with h | h <;>
      rcases abs_cases (x - 2) with k | k <;>
      simp only [h, k] at h1 h2 <;> nlinarith
  have hp' : p = Pick.toReal (v + (1, 0)) := by
    apply Prod.ext <;> simp [Pick.toReal] <;> dsimp [x, y] at hx hy ⊢ <;> nlinarith
  let q : Lattice := v + (1, 1)
  have hq : p ∈ closedOddDiamond q := by
    rw [hp']
    norm_num [closedOddDiamond, l1Dist, Pick.toReal, q, abs_of_nonneg, abs_of_nonpos]
  have hqodd : OddFace q := oddFace_northeast_of_oddFace hvodd
  have hfirst : OddOpenStep h v q := oddOpenStep_of_northeast_shared hvodd hp hv hq
  have htarget : q + (1, -1) = v + (2, 0) := by
    apply Prod.ext
    · dsimp [q]
      omega
    · dsimp [q]
      omega
  have hsecond : OddOpenStep h q (v + (2, 0)) := by
    rw [← htarget]
    exact oddOpenStep_of_southeast_shared hqodd hp hq (htarget.symm ▸ hw)
  exact Relation.EqvGen.trans _ _ _ (oddOpenStep_connected hfirst)
    (oddOpenStep_connected hsecond)

/-- Two northward axial diamonds induce two actual open steps through their
northeast auxiliary cell. -/
lemma eqvGen_oddOpenStep_north_two {h : Lattice → ℤ} {v : Lattice}
    (hvodd : OddFace v) {p : ℝ × ℝ} (hp : p ∉ embeddedAgreementEdges h)
    (hv : p ∈ closedOddDiamond v) (hw : p ∈ closedOddDiamond (v + (0, 2))) :
    Relation.EqvGen (OddOpenStep h) v (v + (0, 2)) := by
  let x := p.1 - (v.1 : ℝ)
  let y := p.2 - (v.2 : ℝ)
  have h1 : |x| + |y| ≤ 1 := hv
  have h2 : |x| + |y - 2| ≤ 1 := by
    simp [closedOddDiamond, l1Dist, Pick.toReal] at hw
    convert hw using 2
    all_goals (dsimp [x, y]; ring_nf)
  have hx : x = 0 := by
    rcases abs_cases x with h | h <;> rcases abs_cases y with h | h <;>
      rcases abs_cases (y - 2) with k | k <;>
      simp only [h, k] at h1 h2 <;> nlinarith
  have hy : y = 1 := by
    rcases abs_cases x with h | h <;> rcases abs_cases y with h | h <;>
      rcases abs_cases (y - 2) with k | k <;>
      simp only [h, k] at h1 h2 <;> nlinarith
  have hp' : p = Pick.toReal (v + (0, 1)) := by
    apply Prod.ext <;> simp [Pick.toReal] <;> dsimp [x, y] at hx hy ⊢ <;> nlinarith
  let q : Lattice := v + (1, 1)
  have hq : p ∈ closedOddDiamond q := by
    rw [hp']
    norm_num [closedOddDiamond, l1Dist, Pick.toReal, q, abs_of_nonneg, abs_of_nonpos]
  have hqodd : OddFace q := oddFace_northeast_of_oddFace hvodd
  have hfirst : OddOpenStep h v q := oddOpenStep_of_northeast_shared hvodd hp hv hq
  have htodd : OddFace (v + (0, 2)) := by
    obtain ⟨c, hc⟩ := hvodd
    exact ⟨c + 1, by dsimp; omega⟩
  have htarget : v + (0, 2) + (1, -1) = q := by
    apply Prod.ext
    · dsimp [q]
      omega
    · dsimp [q]
      omega
  have hrev : OddOpenStep h (v + (0, 2)) q := by
    rw [← htarget]
    exact oddOpenStep_of_southeast_shared htodd hp hw (htarget.symm ▸ hq)
  have hsecond : OddOpenStep h q (v + (0, 2)) := oddOpenStep_symm hrev
  exact Relation.EqvGen.trans _ _ _ (oddOpenStep_connected hfirst)
    (oddOpenStep_connected hsecond)

/-- Two diagonal-neighbouring closed diamonds are linked by an open step in
whichever of the four diagonal directions they face. -/
lemma eqvGen_oddOpenStep_of_diagonalAdjacent {h : Lattice → ℤ} {v w : Lattice}
    (hd : DiagonalAdjacent v w) (hvodd : OddFace v) {p : ℝ × ℝ}
    (hp : p ∉ embeddedAgreementEdges h)
    (hv : p ∈ closedOddDiamond v) (hw : p ∈ closedOddDiamond w) :
    Relation.EqvGen (OddOpenStep h) v w := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact oddOpenStep_connected (oddOpenStep_of_northeast_shared hvodd hp hv hw)
  · apply Relation.EqvGen.symm _ _ _
    have hwodd : OddFace (v - (1, 1)) :=
      oddFace_of_diagonal (Or.inr (Or.inl rfl)) hvodd
    have h := oddOpenStep_of_northeast_shared hwodd hp hw (by simpa using hv)
    exact oddOpenStep_connected (by simpa using h)
  · exact oddOpenStep_connected (oddOpenStep_of_southeast_shared hvodd hp hv hw)
  · apply Relation.EqvGen.symm _ _ _
    have hwodd : OddFace (v - (1, -1)) :=
      oddFace_of_diagonal (Or.inr (Or.inr (Or.inr rfl))) hvodd
    have h := oddOpenStep_of_southeast_shared hwodd hp hw (by simpa using hv)
    exact oddOpenStep_connected (by simpa using h)

/-- Same-point compatibility of all closed odd-face diamonds off `Xi`. -/
theorem eqvGen_oddOpenStep_of_mem_closedOddDiamond
    {h : Lattice → ℤ} {v w : Lattice} (hvodd : OddFace v) (hwodd : OddFace w)
    {p : ℝ × ℝ} (hp : p ∉ embeddedAgreementEdges h)
    (hv : p ∈ closedOddDiamond v) (hw : p ∈ closedOddDiamond w) :
    Relation.EqvGen (OddOpenStep h) v w := by
  have hcenter : l1Dist (Pick.toReal v) (Pick.toReal w) ≤ 2 := by
    have ht := l1Dist_triangle (Pick.toReal v) p (Pick.toReal w)
    rw [l1Dist_comm (Pick.toReal v) p] at ht
    have hvw : l1Dist p (Pick.toReal w) ≤ 1 := hw
    have hvp : l1Dist p (Pick.toReal v) ≤ 1 := hv
    linarith
  rw [l1Dist_toReal_eq_abs_add_abs] at hcenter
  have hcenter' : |v.1 - w.1| + |v.2 - w.2| ≤ 2 := by exact_mod_cast hcenter
  rw [abs_sub_comm v.1 w.1, abs_sub_comm v.2 w.2] at hcenter'
  obtain ⟨a, ha⟩ := hvodd
  obtain ⟨b, hb⟩ := hwodd
  have hvodd0 : OddFace v := ⟨a, ha⟩
  have hshape :
      (w.1 = v.1 ∧ w.2 = v.2) ∨
      (w.1 = v.1 + 1 ∧ w.2 = v.2 + 1) ∨
      (w.1 = v.1 - 1 ∧ w.2 = v.2 - 1) ∨
      (w.1 = v.1 + 1 ∧ w.2 = v.2 - 1) ∨
      (w.1 = v.1 - 1 ∧ w.2 = v.2 + 1) ∨
      (w.1 = v.1 + 2 ∧ w.2 = v.2) ∨
      (w.1 = v.1 - 2 ∧ w.2 = v.2) ∨
      (w.1 = v.1 ∧ w.2 = v.2 + 2) ∨
      (w.1 = v.1 ∧ w.2 = v.2 - 2) := by
    have hpar : Even (v.1 + v.2 - (w.1 + w.2)) := ⟨a - b, by omega⟩
    obtain ⟨c, hc⟩ := hpar
    rcases abs_cases (w.1 - v.1) with hx | hx <;>
      rcases abs_cases (w.2 - v.2) with hy | hy <;>
      simp only [hx, hy] at hcenter' <;> omega
  rcases hshape with heq | hne | hsw | hse | hnw | he | hwst | hn | hs
  · have h : v = w := Prod.ext heq.1.symm heq.2.symm
    exact h ▸ Relation.EqvGen.refl v
  · have h : w = v + (1, 1) := Prod.ext hne.1 hne.2
    rw [h] at hw ⊢
    exact eqvGen_oddOpenStep_of_diagonalAdjacent (Or.inl rfl) hvodd0 hp hv hw
  · have h : w = v - (1, 1) := by apply Prod.ext <;> dsimp <;> omega
    rw [h] at hw ⊢
    exact eqvGen_oddOpenStep_of_diagonalAdjacent (Or.inr (Or.inl rfl)) hvodd0 hp hv hw
  · have h : w = v + (1, -1) := Prod.ext hse.1 hse.2
    rw [h] at hw ⊢
    exact eqvGen_oddOpenStep_of_diagonalAdjacent (Or.inr (Or.inr (Or.inl rfl))) hvodd0 hp hv hw
  · have h : w = v - (1, -1) := by apply Prod.ext <;> dsimp <;> omega
    rw [h] at hw ⊢
    exact eqvGen_oddOpenStep_of_diagonalAdjacent (Or.inr (Or.inr (Or.inr rfl))) hvodd0 hp hv hw
  · have h : w = v + (2, 0) := by apply Prod.ext <;> simp [he.1, he.2]
    rw [h] at hw ⊢
    exact eqvGen_oddOpenStep_east_two hvodd0 hp hv hw
  · have h : w = v - (2, 0) := by apply Prod.ext <;> dsimp <;> omega
    rw [h] at hw ⊢
    apply Relation.EqvGen.symm _ _ _
    have hwodd' : OddFace (v - (2, 0)) := by
      obtain ⟨c, hc⟩ := hvodd0
      exact ⟨c - 1, by dsimp; omega⟩
    have h := eqvGen_oddOpenStep_east_two hwodd' hp hw (by simpa using hv)
    simpa using h
  · have h : w = v + (0, 2) := by apply Prod.ext <;> simp [hn.1, hn.2]
    rw [h] at hw ⊢
    exact eqvGen_oddOpenStep_north_two hvodd0 hp hv hw
  · have h : w = v - (0, 2) := by apply Prod.ext <;> dsimp <;> omega
    rw [h] at hw ⊢
    apply Relation.EqvGen.symm _ _ _
    have hwodd' : OddFace (v - (0, 2)) := by
      obtain ⟨c, hc⟩ := hvodd0
      exact ⟨c - 1, by dsimp; omega⟩
    have h := eqvGen_oddOpenStep_north_two hwodd' hp hw (by simpa using hv)
    simpa using h


/-- The embedded agreement graph is closed: its diagonal edges are locally
finite in the sup-norm metric. -/
theorem isClosed_embeddedAgreementEdges (h : Lattice → ℤ) :
    IsClosed (embeddedAgreementEdges h) := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have hi : Isometry Pick.toReal := Real.isometry_intCast.prodMap Real.isometry_intCast
  have hcompact : IsCompact (Metric.closedBall p 4) := isCompact_closedBall _ _
  let K : Set Lattice := Pick.toReal ⁻¹' Metric.closedBall p 4
  have hK : K.Finite :=
    (hi.isClosedEmbedding.isCompact_preimage hcompact).finite_of_discrete
  have hKK : (K ×ˢ K).Finite := hK.prod hK
  have hneighbour : ∀ᶠ q in nhds p, ∀ e ∈ K ×ˢ K,
      p ∉ segment ℝ (Pick.toReal e.1) (Pick.toReal e.2) →
      q ∉ segment ℝ (Pick.toReal e.1) (Pick.toReal e.2) :=
    hKK.eventually_all.mpr fun e he => by
      have hclosed : IsClosed (segment ℝ (Pick.toReal e.1) (Pick.toReal e.2)) := by
        rw [segment_eq_image]
        exact (isCompact_Icc.image (by fun_prop)).isClosed
      by_cases hps : p ∈ segment ℝ (Pick.toReal e.1) (Pick.toReal e.2)
      · exact Filter.Eventually.of_forall (fun q hn => (hn hps).elim)
      · filter_upwards [hclosed.compl_mem_nhds hps] with q hq
        exact fun _ => hq
  have hball : ∀ᶠ q in nhds p, q ∈ Metric.ball p 1 := Metric.ball_mem_nhds p zero_lt_one
  apply mem_of_superset (hball.and hneighbour)
  rintro q ⟨hq, hlocal⟩ hmem
  obtain ⟨u, z, ha, hseg⟩ := hmem
  have hlen : dist (Pick.toReal u) (Pick.toReal z) = 1 := by
    have hd0 := ha.1
    rw [diagonalAdjacent_iff_coords] at hd0
    rcases hd0 with hd | hd | hd | hd <;>
      simp [Prod.dist_eq, Pick.toReal, hd.1, hd.2]
  have hqu : dist q (Pick.toReal u) ≤ 1 := by
    calc
      dist q (Pick.toReal u) = dist (Pick.toReal u) q := dist_comm _ _
      _ ≤ dist (Pick.toReal u) q + dist q (Pick.toReal z) :=
        le_add_of_nonneg_right dist_nonneg
      _ = 1 := (dist_add_dist_of_mem_segment hseg).trans hlen
  have hzq : dist (Pick.toReal z) q ≤ 1 := by
    calc
      dist (Pick.toReal z) q = dist q (Pick.toReal z) := dist_comm _ _
      _ ≤ dist (Pick.toReal u) q + dist q (Pick.toReal z) :=
        le_add_of_nonneg_left dist_nonneg
      _ = 1 := (dist_add_dist_of_mem_segment hseg).trans hlen
  have hqp : dist q p < 1 := by simpa [Metric.mem_ball, dist_comm] using hq
  have huq : dist (Pick.toReal u) q ≤ 1 := by simpa [dist_comm] using hqu
  have huB : dist (Pick.toReal u) p < 4 := by
    calc
      dist (Pick.toReal u) p ≤ dist (Pick.toReal u) q + dist q p := dist_triangle _ _ _
      _ < 2 := by linarith
      _ < 4 := by norm_num
  have hzB : dist (Pick.toReal z) p < 4 := by
    calc
      dist (Pick.toReal z) p ≤ dist (Pick.toReal z) q + dist q p := dist_triangle _ _ _
      _ < 2 := by linarith
      _ < 4 := by norm_num
  have huK : u ∈ K := by
    change dist (Pick.toReal u) p ≤ 4
    exact huB.le
  have hzK : z ∈ K := by
    change dist (Pick.toReal z) p ≤ 4
    exact hzB.le
  exact hlocal (u, z) ⟨huK, hzK⟩ (fun hps => hp ⟨u, z, ha, hps⟩) hseg


/-- Continuum points whose odd-face diamond belongs to the actual discrete
complement component at a root. -/
def oddComponentCarrier (h : Lattice → ℤ) (seed : Lattice) : Set (ℝ × ℝ) :=
  {p | p ∉ embeddedAgreementEdges h ∧
    ∃ v ∈ complementComponent h seed, p ∈ closedOddDiamond v}

/-- Every actual odd component carrier is open. -/
theorem isOpen_oddComponentCarrier (h : Lattice → ℤ) {seed : Lattice}
    (hs : OddFace seed) : IsOpen (oddComponentCarrier h seed) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨hpXi, v, hvC, hvD⟩
  have hvodd := oddFace_of_mem_complementComponent hs hvC
  let W : Set Lattice := {w | |v.1 - w.1| + |v.2 - w.2| ≤ 4}
  have hW : W.Finite := (Set.finite_Icc (v - (4, 4)) (v + (4, 4))).subset (by
    intro w hw
    rw [Set.mem_Icc]
    change |v.1 - w.1| + |v.2 - w.2| ≤ 4 at hw
    change (v.1 - 4 ≤ w.1 ∧ v.2 - 4 ≤ w.2) ∧
      w.1 ≤ v.1 + 4 ∧ w.2 ≤ v.2 + 4
    rcases abs_cases (v.1 - w.1) with hx | hx <;>
      rcases abs_cases (v.2 - w.2) with hy | hy <;>
      simp only [hx, hy] at hw <;> omega)
  have hlocal : ∀ᶠ q in nhds p, ∀ w ∈ W, p ∉ closedOddDiamond w →
      q ∉ closedOddDiamond w :=
    hW.eventually_all.mpr fun w _ => by
      by_cases hpw : p ∈ closedOddDiamond w
      · exact Filter.Eventually.of_forall (fun q hn => (hn hpw).elim)
      · filter_upwards [(isClosed_closedOddDiamond w).compl_mem_nhds hpw] with q hq
        exact fun _ => hq
  have hball : ∀ᶠ q in nhds p, q ∈ Metric.ball p 1 := Metric.ball_mem_nhds p zero_lt_one
  filter_upwards [(isClosed_embeddedAgreementEdges h).compl_mem_nhds hpXi, hlocal,
    hball] with q hqXi hloc hq
  refine ⟨hqXi, ?_⟩
  obtain ⟨w, hwodd, hwD⟩ := exists_oddFace_mem_closedOddDiamond q
  have hvp : l1Dist p (Pick.toReal v) ≤ 1 := hvD
  have hwq : l1Dist q (Pick.toReal w) ≤ 1 := hwD
  have hpq : l1Dist p q ≤ 2 * dist p q := l1Dist_le_two_mul_dist p q
  have hqp' : dist p q < 1 := by simpa [Metric.mem_ball, dist_comm] using hq
  have ht1 := l1Dist_triangle (Pick.toReal v) p q
  rw [l1Dist_comm (Pick.toReal v) p] at ht1
  have ht2 := l1Dist_triangle (Pick.toReal v) q (Pick.toReal w)
  have hcenter : l1Dist (Pick.toReal v) (Pick.toReal w) ≤ 4 := by linarith
  have hwW : w ∈ W := by
    change |v.1 - w.1| + |v.2 - w.2| ≤ 4
    rw [l1Dist_toReal_eq_abs_add_abs] at hcenter
    exact_mod_cast hcenter
  have hpw : p ∈ closedOddDiamond w := by
    by_contra hn
    exact hloc w hwW hn hwD
  refine ⟨w, ?_, hwD⟩
  exact Relation.EqvGen.trans _ _ _ hvC
    (eqvGen_oddOpenStep_of_mem_closedOddDiamond hvodd hwodd hpXi hvD hpw)

/-- The open union of all carriers other than the root's component. -/
def otherOddComponentCarriers (h : Lattice → ℤ) (seed : Lattice) : Set (ℝ × ℝ) :=
  ⋃ t : {t : Lattice // OddFace t ∧ t ∉ complementComponent h seed},
    oddComponentCarrier h t.1

theorem isOpen_otherOddComponentCarriers (h : Lattice → ℤ) (seed : Lattice) :
    IsOpen (otherOddComponentCarriers h seed) :=
  isOpen_iUnion fun t => isOpen_oddComponentCarrier h t.2.1

theorem disjoint_oddComponentCarriers (h : Lattice → ℤ) {seed : Lattice}
    (hs : OddFace seed) : Disjoint (oddComponentCarrier h seed)
      (otherOddComponentCarriers h seed) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨hpXi, v, hvC, hvD⟩ hpOther
  obtain ⟨t, hpT⟩ := mem_iUnion.mp hpOther
  obtain ⟨hpTXi, w, hwT, hwD⟩ := hpT
  have hvodd := oddFace_of_mem_complementComponent hs hvC
  have hwodd := oddFace_of_mem_complementComponent t.2.1 hwT
  have hrel := eqvGen_oddOpenStep_of_mem_closedOddDiamond hvodd hwodd hpXi hvD hwD
  apply t.2.2
  exact Relation.EqvGen.trans _ _ _ hvC
    (Relation.EqvGen.trans _ _ _ hrel (Relation.EqvGen.symm _ _ hwT))

/-- The root carrier and all other carriers cover the agreement complement. -/
theorem carrier_cover (h : Lattice → ℤ) {seed : Lattice} (_hs : OddFace seed)
    {p : ℝ × ℝ} (hp : p ∉ embeddedAgreementEdges h) :
    p ∈ oddComponentCarrier h seed ∪ otherOddComponentCarriers h seed := by
  by_cases hpC : p ∈ oddComponentCarrier h seed
  · exact Or.inl hpC
  · obtain ⟨w, hwodd, hwD⟩ := exists_oddFace_mem_closedOddDiamond p
    have hwC : w ∉ complementComponent h seed := by
      intro hwC
      exact hpC ⟨hp, w, hwC, hwD⟩
    exact Or.inr (mem_iUnion.mpr ⟨⟨w, hwodd, hwC⟩, hp, w,
      seed_mem_complementComponent h w, hwD⟩)

/-- A planar complementary component never splits an actual discrete odd
component: its odd faces all lie in the one discrete complement component. -/
theorem oddComponent_subset_carrier (h : Lattice → ℤ) {seed : Lattice}
    (hs : OddFace seed) :
    connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) ⊆
      oddComponentCarrier h seed := by
  have hseedC : Pick.toReal seed ∈
      connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) :=
    toReal_mem_planarComponent_of_mem_complementComponent hs
      (seed_mem_complementComponent h seed)
  have hseedXi : Pick.toReal seed ∉ embeddedAgreementEdges h :=
    connectedComponentIn_subset _ _ hseedC
  have hseedCarrier : Pick.toReal seed ∈ oddComponentCarrier h seed :=
    ⟨hseedXi, seed, seed_mem_complementComponent h seed,
      toReal_mem_closedOddDiamond seed⟩
  intro p hp
  have hpXi := connectedComponentIn_subset _ _ hp
  have hpre : IsPreconnected
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) :=
    isPreconnected_connectedComponentIn
  by_contra hpC
  have hleft : (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) ∩
      oddComponentCarrier h seed).Nonempty :=
    ⟨Pick.toReal seed, hseedC, hseedCarrier⟩
  have hright : (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) ∩
      otherOddComponentCarriers h seed).Nonempty :=
    ⟨p, hp, (carrier_cover h hs hpXi).resolve_left hpC⟩
  obtain ⟨q, hqC, hqLeft, hqRight⟩ := hpre (oddComponentCarrier h seed)
    (otherOddComponentCarriers h seed) (isOpen_oddComponentCarrier h hs)
    (isOpen_otherOddComponentCarriers h seed) (fun x hx => carrier_cover h hs (connectedComponentIn_subset _ _ hx))
    hleft hright
  exact Set.disjoint_left.mp (disjoint_oddComponentCarriers h hs) hqLeft hqRight

/-- Exact discrete/planar component equivalence at odd faces. -/
theorem mem_complementComponent_iff_toReal_mem_planarComponent
    {h : Lattice → ℤ} {seed v : Lattice} (hs : OddFace seed) (hv : OddFace v) :
    v ∈ complementComponent h seed ↔
      Pick.toReal v ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) := by
  constructor
  · exact toReal_mem_planarComponent_of_mem_complementComponent hs
  · intro hp
    have hpC := oddComponent_subset_carrier h hs hp
    obtain ⟨hpXi, w, hwC, hwD⟩ := hpC
    have hrel := eqvGen_oddOpenStep_of_mem_closedOddDiamond
      (oddFace_of_mem_complementComponent hs hwC) hv hpXi hwD
      (toReal_mem_closedOddDiamond v)
    exact Relation.EqvGen.trans _ _ _ hwC hrel

end SquareIce.TorusLimit
