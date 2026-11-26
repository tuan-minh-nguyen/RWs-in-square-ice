import SquareIce.Probability.RaySpinkaDCHLRRInterlacing
import SquareIce.Probability.RaySpinkaAbsoluteCrossingSelectionClient

/-!
# Concrete clients for DCHLRR interlacing

The first client uses the actual symmetric `[-2,2]` uniform signed Hom law on
an isolated odd vertex.  It exhibits a negative and a positive singleton path
and verifies the exact sign-flipped event characterization.  The second client
checks the real-power endgame at `C=1`, including the nonvacuous near-threshold
value `q=1/171`.  These clients are tests of the proved steps, not substitutes
for the source's eight-arc selection or planar bridge.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinka.DCHLRRInterlacing.Client

open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinkaPlanarFKG.Client
open SquareIce.RaySpinka.AbsoluteCrossingSelection.Client
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.DCHLRRInterlacing

noncomputable section

lemma point_ext (v : oddPoint) : v = odd := by
  apply Subtype.ext
  simpa [oddPoint, odd] using v.2

lemma source_Bpos_empty : source.Bpos = ∅ := rfl

/-- A signed source configuration with a prescribed value in `[-2,2]`. -/
def signedOfInterval (z : ℤ) (hz : -2 ≤ z ∧ z ≤ 2) : SignedHom source := by
  refine ⟨height z, ?_⟩
  intro v hv
  rw [point_ext v]
  change ((-2 : ℤ) : EInt) ≤ (z : EInt) ∧ (z : EInt) ≤ 2
  exact ⟨WithBotTop.coe_le_coe.mpr (by exact_mod_cast hz.1),
    WithBotTop.coe_le_coe.mpr (by exact_mod_cast hz.2)⟩

/-- The actual source configuration of constant height `-2`. -/
def negativeTwo : SignedHom source := signedOfInterval (-2) (by norm_num)

/-- The actual source configuration of constant height `2`. -/
def positiveTwo : SignedHom source := signedOfInterval 2 (by norm_num)

@[simp] lemma negativeTwo_value : negativeTwo.1.1 odd = -2 := by
  rfl

@[simp] lemma positiveTwo_value : positiveTwo.1.1 odd = 2 := by
  rfl

/-- A singleton path is a negative achieving path at height `-2`. -/
theorem negativeTwo_mem_negativeAchieving :
    negativeTwo ∈ negativeAchievingEvent source Set.univ Set.univ
      (fun _ => True) pointRelation Set.univ := by
  refine ⟨[odd], ⟨⟨by simp, by simp, by simp, ?_, by simp⟩, trivial⟩⟩
  intro z hz
  simp only [List.mem_singleton] at hz
  subst z
  exact ⟨Set.mem_univ _, by simp⟩

/-- No path at constant height `2` belongs to the negative event. -/
theorem positiveTwo_not_mem_negativeAchieving :
    positiveTwo ∉ negativeAchievingEvent source Set.univ Set.univ
      (fun _ => True) pointRelation Set.univ := by
  rintro ⟨γ, ⟨⟨hne, hhead, hlast, hmem, hchain⟩, hgeom⟩⟩
  have hz := (hmem (γ.head hne) (List.head_mem hne)).2
  rw [point_ext (γ.head hne)] at hz
  simp at hz

/-- A singleton path is a positive achieving path at height `2`. -/
theorem positiveTwo_mem_positiveAchieving :
    positiveTwo ∈ {h : SignedHom source |
      AchievingCrossing Set.univ (Set.univ : Set oddPoint) Set.univ pointRelation
        (fun z => 0 < h.1.1 z) (fun _ => True)} := by
  refine ⟨[odd], ⟨⟨by simp, by simp, by simp, ?_, by simp⟩, trivial⟩⟩
  intro z hz
  simp only [List.mem_singleton] at hz
  subst z
  exact ⟨Set.mem_univ _, by simp⟩

/-- The sign-flipped negative event genuinely contains the positive source
configuration, through the main module's path-level equality. -/
theorem positiveTwo_mem_flippedNegativeAchieving :
    positiveTwo ∈ flippedNegativeAchievingEvent source source_Bpos_empty
      Set.univ Set.univ (fun _ => True) pointRelation Set.univ := by
  rw [flippedNegativeAchievingEvent_eq_positive source source_Bpos_empty]
  exact positiveTwo_mem_positiveAchieving

/-- Negating the positive configuration gives the negative one, so the client
also checks the precise involution used to transport the uniform law. -/
theorem neg_positiveTwo_eq_negativeTwo :
    signedHomNegEquiv source source_Bpos_empty positiveTwo = negativeTwo := by
  apply Subtype.ext
  apply Subtype.ext
  funext v
  rw [point_ext v]
  change -positiveTwo.1.1 odd = negativeTwo.1.1 odd
  simp

/-- Instantiating the generic finite union bound at the genuine source law,
with all seven events taken from the negative singleton-path event. -/
theorem actual_source_union_bound (q : ℝ)
    (hprob : ∀ _k : Fin 7, 1 - q ≤ (planarSignedUniformMeasure source).real
      (negativeAchievingEvent source Set.univ Set.univ
        (fun _ => True) pointRelation Set.univ)) :
    1 - 7 * q ≤ (planarSignedUniformMeasure source).real
      {h | ∀ _k : Fin 7,
        h ∈ negativeAchievingEvent source Set.univ Set.univ
          (fun _ => True) pointRelation Set.univ} := by
  simpa using one_sub_card_mul_le_joint_probability
    (planarSignedUniformMeasure source)
    (fun _ : Fin 7 => negativeAchievingEvent source Set.univ Set.univ
      (fun _ => True) pointRelation Set.univ) q
    (fun _ => MeasurableSet.of_discrete) hprob

/-- The final comparison at `C=1`, stated with the usual `p^(1/8)` real power. -/
theorem explicit_constant_C_one {p : ℝ} (hp : 0 ≤ p)
    (hfinal : 1 - 7 * p ^ ((1 / 8 : ℝ)) ≤
      1 - (1 / 24 : ℝ) * (1 - p ^ ((1 / 8 : ℝ))) ^ 4) :
    (1 / 172 : ℝ) ^ 8 ≤ p := by
  have h := dchlrr_explicit_constant (Cscale := 1) hp (by norm_num) (by
    convert hfinal using 1 <;> norm_num)
  convert h using 1
  norm_num [Real.rpow_natCast]

/-- The near-threshold value `q=1/171` really satisfies the final polynomial
inequality.  In contrast, `q=1/172` is only the sufficient explicit bound
obtained after the extra Bernoulli step. -/
theorem one_div_171_final_inequality :
    1 - 7 * (1 / 171 : ℝ) ≤
      1 - (1 / 24 : ℝ) * (1 - (1 / 171 : ℝ)) ^ 4 := by
  norm_num

/-- Taking `p=(1/171)^8` gives a nonvacuous exact real-power instance of the
`C=1` comparison and hence of the explicit lower-bound theorem. -/
theorem near_threshold_client :
    (1 / 172 : ℝ) ^ 8 ≤ (1 / 171 : ℝ) ^ 8 := by
  apply explicit_constant_C_one (by positivity)
  have hpow : (((1 / 171 : ℝ) ^ 8) ^ (1 / 8 : ℝ)) = (1 / 171 : ℝ) := by
    convert Real.pow_rpow_inv_natCast (x := (1 / 171 : ℝ)) (by positivity)
      (by norm_num : (8 : ℕ) ≠ 0) using 1
    norm_num
  rw [hpow]
  exact one_div_171_final_inequality

end
end SquareIce.RaySpinka.DCHLRRInterlacing.Client
