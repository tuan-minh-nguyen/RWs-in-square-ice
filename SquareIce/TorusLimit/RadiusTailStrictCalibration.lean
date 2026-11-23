import SquareIce.TorusLimit.WiredAlternatingArm
import SquareIce.TorusLimit.WiredRadiusCalibration

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

local instance radiusCalibrationPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

/-- On the flat odd profile every selected even spin is positive. -/
lemma flatOdd_evenSpin_of_even {u : Lattice} (hu : EvenFace u) :
    evenSpin flatOddHeight u = 1 := by
  rw [flatOddHeight_eq_zeroEvenHeight u]
  exact evenSpin_zeroEvenHeight_of_even true hu

/-- A nonempty negative agreement path is impossible on the flat odd profile. -/
lemma flatOdd_not_negative_signedAgreementPath {γ : List Lattice}
    (hγ : γ ≠ []) : ¬ SignedAgreementPath flatOddHeight (-1) γ := by
  intro hp
  have hu : γ.head hγ ∈ γ := List.head_mem hγ
  have he := evenFace_mem_signedAgreementPath hp hu
  have hs := evenSpin_mem_signedAgreementPath hp hu
  rw [flatOdd_evenSpin_of_even he] at hs
  norm_num at hs

/-- In particular the flat odd profile has no negative agreement circuit. -/
lemma flatOdd_not_negative_signedAgreementCircuit {γ : List Lattice} :
    ¬ SignedAgreementCircuit flatOddHeight (-1) γ := by
  intro C
  apply flatOdd_not_negative_signedAgreementPath (γ := γ) ?_ C.path
  intro hγ
  subst γ
  norm_num [SignedAgreementCircuit] at C

/-- Nor does it have a negative signed agreement arm. -/
lemma flatOdd_not_negative_signedAgreementArm {seed : Lattice} {r R : ℕ} :
    SignedAgreementArm flatOddHeight (-1) seed r R → False := by
  intro A
  have hu := start_mem_signedAgreementArm_vertices A
  have he := evenFace_mem_signedAgreementPath A.path hu
  have hs := evenSpin_mem_signedAgreementPath A.path hu
  rw [flatOdd_evenSpin_of_even he] at hs
  norm_num at hs

/-- Any nonempty alternating family contains a negative arm (its index one). -/
lemma flatOdd_not_alternatingArms_of_pos {seed : Lattice} {r R m : ℕ}
    (hm : 0 < m) : ¬ AlternatingArms flatOddHeight seed r R m := by
  rintro ⟨A, hsign, _hdisjoint, _hangle⟩
  let i : Fin (2 * m) := ⟨1, by omega⟩
  have hi : (A i).1 = -1 := by
    rw [hsign i]
    norm_num [SquareIce.alternatingSign]
  exact flatOdd_not_negative_signedAgreementArm (hi ▸ (A i).2)

/-- The literal even arm counter vanishes on the flat odd profile. -/
theorem flatOdd_alternatingArmNumber (seed : Lattice) (r R : ℕ) :
    alternatingArmNumber flatOddHeight seed r R = 0 := by
  unfold alternatingArmNumber
  have hg : Nat.findGreatest (fun m => AlternatingArms flatOddHeight seed r R m)
      (centeredFaceBox seed r).card = 0 := by
    apply Nat.findGreatest_eq_zero_iff.mpr
    intro m hm _hm_bound
    exact flatOdd_not_alternatingArms_of_pos hm
  rw [hg]

/-- The cut-certified alternating pair also cannot occur on this profile. -/
lemma flatOdd_not_alternatingCutCircuits {seed : Lattice} {r R : ℕ} :
    ¬ AlternatingCutCircuits flatOddHeight seed r R := by
  rintro ⟨γ, δ, _hγann, _hδann, _hγ, hδ, _hdisj, _hγsep, _hδsep⟩
  exact flatOdd_not_negative_signedAgreementCircuit hδ

/-- Consequently its raw cut-arm counter is exactly one at every pair of scales. -/
theorem flatOdd_cutArmCounter (seed : Lattice) (r R : ℕ) :
    cutArmCounter flatOddHeight seed r R = 1 := by
  rw [cutArmCounter, if_neg flatOdd_not_alternatingCutCircuits,
    flatOdd_alternatingArmNumber]
  norm_num

/-- The same computation for the real-scale counter on an absolute torus profile. -/
theorem flatOdd_scaledCutArmCounter (m : ℕ) [NeZero (2 * m)]
    (seed : Lattice) (R r : ℝ) :
    scaledCutArmCounter (flatOddProfile m).1.1.1 seed R r = 1 := by
  exact flatOdd_cutArmCounter seed ⌈r⌉₊ ⌊R⌋₊

/-- Its first-defect event at the source's radius-tail scales always holds. -/
lemma flatOdd_absoluteCutArmTail (m : ℕ) [NeZero (2 * m)]
    (seed : Lattice) (L : ℝ) :
    AbsoluteCutArmTail seed (L / 8) 4 1 (flatOddProfile m) := by
  change 1 ≤ scaledCutArmCounter (flatOddProfile m).1.1.1 seed (L / 8) 4
  rw [flatOdd_scaledCutArmCounter]

/-- The genuine radius event implies the first cut-arm defect, profile by profile. -/
lemma absoluteCutArmTail_of_absoluteComponentRadiusGt {n : ℕ}
    {ξ : NonnegativeTorusHeight n} {seed : Lattice} {L : ℝ} (hL : 64 ≤ L)
    (hr : AbsoluteComponentRadiusGt seed L ξ) :
    AbsoluteCutArmTail seed (L / 8) 4 1 ξ := by
  change 1 ≤ scaledCutArmCounter ξ.1.1.1 seed (L / 8) 4
  by_contra hn
  have hzero : scaledCutArmCounter ξ.1.1.1 seed (L / 8) 4 = 0 :=
    Nat.eq_zero_of_not_pos hn
  exact (not_lt_of_ge (componentRadiusTop_le_of_scaledCutArmCounter_eq_zero hL hzero)) hr

/-- The summandwise normalized-numerator comparison, before division by the
same positive partition function. -/
lemma positiveBoundaryEventWeight_radius_le_cutArm (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) (seed : Lattice) {L : ℝ} (hL : 64 ≤ L)
    (ξ : PositiveBoundaryProfile n B) :
    positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L) ξ ≤
      positiveBoundaryEventWeight (AbsoluteCutArmTail seed (L / 8) 4 1) ξ := by
  by_cases hr : AbsoluteComponentRadiusGt seed L ξ.1
  · have ha := absoluteCutArmTail_of_absoluteComponentRadiusGt hL hr
    simp [positiveBoundaryEventWeight, hr, ha]
  · by_cases ha : AbsoluteCutArmTail seed (L / 8) 4 1 ξ.1 <;>
      simp [positiveBoundaryEventWeight, hr, ha, (positiveBoundaryWeight_pos ξ).le]

/-- Exact arm-event weight contributed by the flat profile with empty wiring. -/
theorem flatOdd_armEventWeight_empty (m : ℕ) [NeZero (2 * m)]
    (seed : Lattice) (L : ℝ) :
    positiveBoundaryEventWeight (AbsoluteCutArmTail seed (L / 8) 4 1)
      (flatOddBoundaryProfileEmpty m) = (2 : ℝ) ^ (2 * m ^ 2) := by
  change (if AbsoluteCutArmTail seed (L / 8) 4 1 (flatOddProfile m) then
    positiveBoundaryWeight (flatOddBoundaryProfileEmpty m) else 0) = _
  rw [if_pos (flatOdd_absoluteCutArmTail m seed L), flatOdd_weight_empty]

/-- The full all-profile normalized radius numerator is strictly smaller than
analogous arm numerator on every even torus with empty wiring.  The strict
witness has weight `2 ^ (2*m^2)`, so this is not a zero-weight fiber argument. -/
theorem positiveBoundaryWeight_radiusTail_lt_cutArmTail
    (m : ℕ) [NeZero (2 * m)] (seed : Lattice) (hseed : OddFace seed)
    {L : ℝ} (hL : 64 ≤ L) :
    (∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
        positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L) ξ) /
        ∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
          positiveBoundaryWeight ξ <
      (∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
        positiveBoundaryEventWeight (AbsoluteCutArmTail seed (L / 8) 4 1) ξ) /
        ∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
          positiveBoundaryWeight ξ := by
  let x : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))) :=
    flatOddBoundaryProfileEmpty m
  have hxr : positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L) x = 0 := by
    rw [show x = flatOddBoundaryProfileEmpty m from rfl,
      flatOdd_radiusEventWeight_empty m seed hseed L]
    exact if_neg (by linarith)
  have hxa : positiveBoundaryEventWeight (AbsoluteCutArmTail seed (L / 8) 4 1) x =
      (2 : ℝ) ^ (2 * m ^ 2) := by
    exact flatOdd_armEventWeight_empty m seed L
  have hx : positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L) x <
      positiveBoundaryEventWeight (AbsoluteCutArmTail seed (L / 8) 4 1) x := by
    rw [hxr, hxa]
    positivity
  have hsum :
      (∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
        positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L) ξ) <
      ∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
        positiveBoundaryEventWeight (AbsoluteCutArmTail seed (L / 8) 4 1) ξ := by
    apply Finset.sum_lt_sum
    · intro ξ _hξ
      exact positiveBoundaryEventWeight_radius_le_cutArm (2 * m) ∅ seed hL ξ
    · exact ⟨x, Finset.mem_univ x, hx⟩
  let _ : Nonempty (PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m)))) := ⟨x⟩
  apply (div_lt_div_iff_of_pos_right
    (positiveBoundaryWeight_sum_pos (2 * m) ∅)).mpr
  exact hsum

/-- Quantitative normalized gap: at least the entire flat profile's weighted
arm contribution survives after subtracting the radius-tail probability. -/
theorem positiveBoundaryWeight_radiusTail_add_flatOdd_gap_le_cutArmTail
    (m : ℕ) [NeZero (2 * m)] (seed : Lattice) (hseed : OddFace seed)
    {L : ℝ} (hL : 64 ≤ L) :
    (∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
        positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L) ξ) /
        ∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
          positiveBoundaryWeight ξ +
      (2 : ℝ) ^ (2 * m ^ 2) /
        ∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
          positiveBoundaryWeight ξ ≤
      (∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
        positiveBoundaryEventWeight (AbsoluteCutArmTail seed (L / 8) 4 1) ξ) /
        ∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
          positiveBoundaryWeight ξ := by
  let x : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))) :=
    flatOddBoundaryProfileEmpty m
  have hxr : positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L) x = 0 := by
    rw [show x = flatOddBoundaryProfileEmpty m from rfl,
      flatOdd_radiusEventWeight_empty m seed hseed L]
    exact if_neg (by linarith)
  have hxa : positiveBoundaryEventWeight (AbsoluteCutArmTail seed (L / 8) 4 1) x =
      (2 : ℝ) ^ (2 * m ^ 2) := flatOdd_armEventWeight_empty m seed L
  have hsum :
      (∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
        positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L) ξ) +
        (2 : ℝ) ^ (2 * m ^ 2) ≤
      ∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
        positiveBoundaryEventWeight (AbsoluteCutArmTail seed (L / 8) 4 1) ξ := by
    have hone :
        (∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
          if ξ = x then (2 : ℝ) ^ (2 * m ^ 2) else 0) = (2 : ℝ) ^ (2 * m ^ 2) := by
      simp
    rw [← hone, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ξ _hξ
    by_cases hξ : ξ = x
    · subst ξ
      simp [hxr, hxa]
    · simp only [if_neg hξ, add_zero]
      exact positiveBoundaryEventWeight_radius_le_cutArm (2 * m) ∅ seed hL ξ
  let _ : Nonempty (PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m)))) := ⟨x⟩
  have hZ : 0 < ∑ ξ : PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))),
      positiveBoundaryWeight ξ := positiveBoundaryWeight_sum_pos (2 * m) ∅
  rw [← add_div]
  exact (div_le_div_iff_of_pos_right hZ).mpr hsum

/-- The strict normalized comparison is also an inequality of genuine event
probabilities for the uniform positively wired zero-winding torus law. -/
theorem integral_absoluteRadiusTail_lt_scaledCutArmTail
    (m : ℕ) [NeZero (2 * m)]
    [Nonempty (PositiveBoundaryZeroWindingEnvironment (2 * m)
      (∅ : Set (Vertex (2 * m))))]
    (seed : Lattice) (hseed : OddFace seed) {L : ℝ} (hL : 64 ≤ L) :
    (∫ ω, (if AbsoluteComponentRadiusGt seed L (positiveBoundaryAbsoluteHeight ω)
        then (1 : ℝ) else 0)
      ∂(positiveBoundaryZeroWindingMeasure (2 * m) (∅ : Set (Vertex (2 * m))))) <
    ∫ ω, (if AbsoluteCutArmTail seed (L / 8) 4 1 (positiveBoundaryAbsoluteHeight ω)
        then (1 : ℝ) else 0)
      ∂(positiveBoundaryZeroWindingMeasure (2 * m) (∅ : Set (Vertex (2 * m)))) := by
  rw [integral_positiveBoundaryZeroWinding_event (2 * m) ∅
      (AbsoluteComponentRadiusGt seed L),
    integral_positiveBoundaryZeroWinding_event (2 * m) ∅
      (AbsoluteCutArmTail seed (L / 8) 4 1)]
  exact positiveBoundaryWeight_radiusTail_lt_cutArmTail m seed hseed hL

end
end SquareIce.TorusLimit
