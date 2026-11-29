import SquareIce.Probability.ActualCutArmNonvacuous

/-!
# A fixed-angle obstruction to the literal dyadic arm reduction

The published arm count uses cyclic order.  `AlternatingArms` instead uses the
strictly increasing value of `Complex.arg` in the fixed branch `(-π, π]`.  This
file gives an actual normalized one-Lipschitz square-ice height for which the
big arm annulus `(5,15)` has an alternating pair, while the nested dyadic arm
annulus `(9,15)` has no positive-size alternating family.  The defect is at the
negative real axis: the unique possible plus start has angle `π`, and no second
arm can have a strictly larger fixed-branch angle.

Consequently `2 ≤ cutArmCounter height seed 4 16` whereas
`cutArmCounter height seed 8 16 ≤ 1`.  Both real radius pairs satisfy the
published `4 ≤ r ≤ R/2` range.  This refutes the literal dyadic counter
comparison for the current formal counter.  It does not refute DKKLM's original
cyclic-order statement, and it does not construct or evaluate any probability
measure.
-/

namespace SquareIce.ActualCutArmAngularObstruction

open Components ComponentBandBridge InfiniteVolume TorusLimit
open ActualCutArmNonvacuous

/-- An odd seed makes the west endpoint at odd lattice radius an even face. -/
def seed : Lattice := (1, 0)

/-- The global plus-path vertices. — relative to `seed`, this path starts at
`(2,-5)`, meets radius nine only at `(-9,0)`, and ends at `(-15,2)`. -/
def plusPath : List Lattice :=
  [(3, -5), (2, -6), (1, -5), (0, -6), (-1, -5), (-2, -6),
   (-3, -5), (-4, -4), (-5, -3), (-6, -2), (-7, -1), (-8, 0),
   (-9, 1), (-10, 0), (-11, 1), (-12, 0), (-13, 1), (-14, 2)]

/-- A disjoint companion path with the opposite spin. -/
def negativePath : List Lattice :=
  [(6, 2), (7, 1), (8, 0), (9, 1), (10, 0), (11, 1),
   (12, 2), (13, 1), (14, 2), (15, 1), (16, 2)]

/-- Plus-spin vertices; the origin is included to give normalization `h 0 = 0`. -/
def plusSupport : List Lattice := (0, 0) :: plusPath

/-- A genuine normalized height. — even faces have height zero on the plus
support and two elsewhere, while every odd face has height one. -/
noncomputable def height (z : Lattice) : ℤ := by
  classical
  exact if EvenFace z then (if z ∈ plusSupport then 0 else 2) else 1

theorem height_zero : height 0 = 0 := by
  have he : EvenFace (0 : Lattice) := by norm_num [EvenFace]
  have hm : (0 : Lattice) ∈ plusSupport := List.mem_cons_self
  unfold height
  rw [if_pos he, if_pos hm]

theorem height_of_odd {z : Lattice} (hz : OddFace z) : height z = 1 := by
  simp [height, not_evenFace_of_oddFace hz]

theorem height_of_mem_plusSupport {z : Lattice} (hz : EvenFace z)
    (hm : z ∈ plusSupport) : height z = 0 := by
  simp [height, hz, hm]

theorem height_of_not_mem_plusSupport {z : Lattice} (hz : EvenFace z)
    (hm : z ∉ plusSupport) : height z = 2 := by
  simp [height, hz, hm]

/-- Every nearest-neighbour edge joins an even face to an odd face, so its
height difference is exactly one in absolute value. -/
theorem height_oneLipschitz : OneLipschitz height := by
  intro u v huv
  rcases evenFace_or_oddFace u with hu | hu
  · have hv := oddFace_of_even_adjacent huv hu
    rw [height_of_odd hv]
    by_cases hm : u ∈ plusSupport
    · rw [height_of_mem_plusSupport hu hm]
      norm_num
    · rw [height_of_not_mem_plusSupport hu hm]
      norm_num
  · have hv := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    rw [height_of_odd hu]
    by_cases hm : v ∈ plusSupport
    · rw [height_of_mem_plusSupport hv hm]
      norm_num
    · rw [height_of_not_mem_plusSupport hv hm]
      norm_num

theorem evenSpin_height_of_mem_plusSupport {z : Lattice} (hz : EvenFace z)
    (hm : z ∈ plusSupport) : evenSpin height z = 1 := by
  rw [evenSpin, height_of_mem_plusSupport hz hm]
  norm_num [signPow]

theorem evenSpin_height_of_not_mem_plusSupport {z : Lattice} (hz : EvenFace z)
    (hm : z ∉ plusSupport) : evenSpin height z = -1 := by
  rw [evenSpin, height_of_not_mem_plusSupport hz hm]
  norm_num [signPow]

theorem evenSpin_height_eq_one_iff_mem_plusSupport {z : Lattice} (hz : EvenFace z) :
    evenSpin height z = 1 ↔ z ∈ plusSupport := by
  by_cases hm : z ∈ plusSupport
  · simp [hm, evenSpin_height_of_mem_plusSupport hz hm]
  · have hs := evenSpin_height_of_not_mem_plusSupport hz hm
    simp [hm, hs]

/-- The displayed plus path is an actual agreement path of spin `+1`. -/
theorem plusPath_signed : SignedAgreementPath height 1 plusPath := by
  norm_num [SignedAgreementPath, AgreementDiagonal, height, plusPath,
    plusSupport, evenSpin, signPow, DiagonalAdjacent, EvenFace]

/-- The companion is an actual agreement path of spin `-1`. -/
theorem negativePath_signed : SignedAgreementPath height (-1) negativePath := by
  norm_num [SignedAgreementPath, AgreementDiagonal, height, negativePath,
    plusPath, plusSupport, evenSpin, signPow, DiagonalAdjacent, EvenFace]

/-- The big plus arm, from inner radius five to outer radius fifteen. -/
def plusArm : SignedAgreementArm height 1 seed 5 15 where
  firstVertex := (3, -5)
  lastVertex := (-14, 2)
  vertices := plusPath
  path := plusPath_signed
  nodup := by norm_num [plusPath]
  head_eq := by norm_num [plusPath]
  last_eq := by norm_num [plusPath]
  inner_radius := by norm_num [latticeRadius, seed, plusPath]
  outer_radius := by norm_num [latticeRadius, seed, plusPath]
  support := by norm_num [plusPath, centeredFaceBox, latticeRadius, seed]

/-- The disjoint big negative arm at the same two radii. -/
def negativeArm : SignedAgreementArm height (-1) seed 5 15 where
  firstVertex := (6, 2)
  lastVertex := (16, 2)
  vertices := negativePath
  path := negativePath_signed
  nodup := by norm_num [negativePath]
  head_eq := by norm_num [negativePath]
  last_eq := by norm_num [negativePath]
  inner_radius := by norm_num [latticeRadius, seed, negativePath]
  outer_radius := by norm_num [latticeRadius, seed, negativePath]
  support := by norm_num [negativePath, centeredFaceBox, latticeRadius, seed]

/-- The two-arm family in the big annulus. -/
def bigFamily : AgreementArmFamily height seed 5 15 2 :=
  ![⟨1, plusArm⟩, ⟨-1, negativeArm⟩]

/-- The fixed branches of the two big start angles occur in the required order. -/
theorem bigFamily_angles :
    StrictMono (fun i => armAngle seed (bigFamily i).2.firstVertex) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  change armAngle seed (3, -5) < armAngle seed (6, 2)
  have hp : armAngle seed (3, -5) < 0 :=
    Complex.arg_neg_iff.mpr (by norm_num [armAngle, seed])
  have hn : 0 ≤ armAngle seed (6, 2) :=
    Complex.arg_nonneg_iff.mpr (by norm_num [armAngle, seed])
  exact hp.trans_le hn

/-- The big annulus really does contain one alternating pair. -/
theorem big_alternatingArms : AlternatingArms height seed 5 15 1 := by
  refine ⟨bigFamily, ?_, ?_, bigFamily_angles⟩
  · intro i
    fin_cases i <;> norm_num [bigFamily, alternatingSign]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · simp at hij
    · exact disjoint_signedAgreementPath_one_neg_one plusArm.path negativeArm.path
    · exact (disjoint_signedAgreementPath_one_neg_one plusArm.path negativeArm.path).symm
    · simp at hij

/-- Any plus-support vertex of radius nine about the odd seed is the unique
west endpoint `(-8,0)`. -/
theorem eq_west_of_mem_plusSupport_of_radius_nine {z : Lattice}
    (hz : z ∈ plusSupport) (hr : latticeRadius seed z = 9) : z = (-8, 0) := by
  simp only [plusSupport, plusPath, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [latticeRadius, seed] at hr
  rfl

/-- The unique possible small plus start has the maximal fixed-branch angle. -/
theorem armAngle_seed_west : armAngle seed (-8, 0) = Real.pi := by
  apply Complex.arg_eq_pi_iff.mpr
  norm_num [armAngle, seed]

/-- No positive-size alternating family exists in the small annulus `(9,15)`.
The argument uses only its first two arms; no truncation or enlarged counter
is introduced. -/
theorem not_small_alternatingArms {k : ℕ} (hk : 0 < k) :
    ¬ AlternatingArms height seed 9 15 k := by
  rintro ⟨A, hsign, _hdisjoint, hang⟩
  let i0 : Fin (2 * k) := ⟨0, by omega⟩
  let i1 : Fin (2 * k) := ⟨1, by omega⟩
  have hi : i0 < i1 := by simp [i0, i1]
  have hangle := hang hi
  have hs0 : (A i0).1 = 1 := by
    rw [hsign i0]
    norm_num [alternatingSign, i0]
  have hmem0 := start_mem_signedAgreementArm_vertices (A i0).2
  have hspin := evenSpin_mem_signedAgreementPath (A i0).2.path hmem0
  have heven := evenFace_mem_signedAgreementPath (A i0).2.path hmem0
  have hspin1 : evenSpin height (A i0).2.firstVertex = 1 := hspin.trans hs0
  have hplus := (evenSpin_height_eq_one_iff_mem_plusSupport heven).mp hspin1
  have hwest := eq_west_of_mem_plusSupport_of_radius_nine hplus (A i0).2.inner_radius
  change armAngle seed (A i0).2.firstVertex <
    armAngle seed (A i1).2.firstVertex at hangle
  rw [hwest, armAngle_seed_west] at hangle
  have hle : armAngle seed (A i1).2.firstVertex ≤ Real.pi := Complex.arg_le_pi _
  exact (not_lt_of_ge hle) hangle

/-- The small arm number therefore vanishes exactly. -/
theorem small_alternatingArmNumber : alternatingArmNumber height seed 9 15 = 0 := by
  classical
  unfold alternatingArmNumber
  have hg : Nat.findGreatest (fun k => AlternatingArms height seed 9 15 k)
      (centeredFaceBox seed 9).card = 0 := by
    apply Nat.findGreatest_eq_zero_iff.mpr
    intro k hk _hk_bound
    exact not_small_alternatingArms hk
  rw [hg]

/-- The big arm number supplies at least one pair. -/
theorem two_le_big_alternatingArmNumber :
    2 ≤ alternatingArmNumber height seed 5 15 := by
  have hb := alternatingArmNumber_ge_of_alternatingArms big_alternatingArms
  omega

/-- The literal raw counter in the large source annulus is at least two. -/
theorem two_le_big_cutArmCounter : 2 ≤ cutArmCounter height seed 4 16 := by
  exact two_le_big_alternatingArmNumber.trans (Nat.le_max_right _ _)

/-- The literal raw counter in the dyadic subannulus is at most the cut defect
one, since its arm number vanishes. -/
theorem small_cutArmCounter_le_one : cutArmCounter height seed 8 16 ≤ 1 := by
  classical
  unfold cutArmCounter
  rw [small_alternatingArmNumber]
  split_ifs <;> simp

/-- The fixed-angle formal counter violates the literal nested dyadic
comparison at fully admissible radii. -/
theorem not_dyadic_cutArmCounter_le :
    ¬ cutArmCounter height seed 4 16 ≤ cutArmCounter height seed 8 16 := by
  have hb := two_le_big_cutArmCounter
  have hs := small_cutArmCounter_le_one
  omega

/-- The actual square-ice environment represented by the displayed height. -/
noncomputable def environment : Environment := arrowOfHeight height height_oneLipschitz

theorem normalizedHeight_environment : normalizedHeight environment = height := by
  exact (normalizedHeight_unique height_zero (arrowOfHeight_rep height height_oneLipschitz)).symm

/-- The same lower bound on the actual real-scale counter. -/
theorem two_le_big_actualCutArmK : 2 ≤ actualCutArmK environment seed 16 4 := by
  norm_num [actualCutArmK, scaledCutArmCounter, normalizedHeight_environment]
  exact two_le_big_cutArmCounter

/-- The same upper bound on the actual real-scale counter. -/
theorem small_actualCutArmK_le_one : actualCutArmK environment seed 16 8 ≤ 1 := by
  norm_num [actualCutArmK, scaledCutArmCounter, normalizedHeight_environment]
  exact small_cutArmCounter_le_one

/-- **Checked obstruction, actual carrier.** The literal `actualCutArmK` cannot
satisfy DKKLM equation (341) as currently represented with fixed `Complex.arg`
order.  The two scales are `(R,r)=(16,4)` and `(16,8)`, both in the published
range. -/
theorem not_dyadic_actualCutArmK_le :
    ¬ actualCutArmK environment seed 16 4 ≤ actualCutArmK environment seed 16 8 := by
  have hb := two_le_big_actualCutArmK
  have hs := small_actualCutArmK_le_one
  omega

/-- Exactly the same obstruction with the source indices `m = 2`, `i = 1` and
base radius `r = 4`; the outer radii are `2^m*r = 16`, while the dyadic inner
radius is `2^i*r = 8`. -/
theorem not_dyadic_actualCutArmK_le_at_two_one :
    ¬ actualCutArmK environment seed (((2 ^ 2 * 4 : ℕ) : ℝ)) (4 : ℝ) ≤
      actualCutArmK environment seed (((2 ^ (1 + 1) * 4 : ℕ) : ℝ))
        ((2 ^ 1 * 4 : ℕ) : ℝ) := by
  have hR : (2 ^ 2 * 4 : ℕ) = 16 := by norm_num
  have hr : (2 ^ 1 * 4 : ℕ) = 8 := by norm_num
  rw [hR, hr]
  exact not_dyadic_actualCutArmK_le

end SquareIce.ActualCutArmAngularObstruction
