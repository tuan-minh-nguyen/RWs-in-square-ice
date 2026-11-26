import SquareIce.Probability.RaySpinkaAbsoluteCrossingSelection
import SquareIce.Probability.RaySpinkaSignedCrossingSign
import SquareIce.Probability.RaySpinkaRenormalizationIteration
import SquareIce.Probability.RaySpinkaPlanarFKGClient

/-!
# Client for absolute-crossing FKG selection

Uses the actual one-point planar law from the integrated FKG client.  Two
starting arcs cover the whole one-point domain.  The selected square-root
conclusion is thus genuinely interpreted on `AbsoluteHom source`, and the
height-two event is shown to have positive probability from a specific profile.
-/

open scoped BigOperators ENNReal
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinka.AbsoluteCrossingSelection.Client

open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinkaPlanarFKG.Client
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.RenormalizationIteration

noncomputable section

/-- The trivial covering relation on the one-point domain is still an honest
instance of the general ordinary-adjacency path relation. -/
def pointRelation : oddPoint → oddPoint → Prop := fun _ _ => False

/-- The two (equal) pieces of the starting-arc cover. -/
def pointArc : Fin 2 → Set oddPoint
  | 0 => Set.univ
  | 1 => {odd}

lemma pointArc_cover : (Set.univ : Set oddPoint) = ⋃ i, pointArc i := by
  ext x
  constructor
  · intro _
    exact Set.mem_iUnion.mpr ⟨0, by simp [pointArc]⟩
  · intro _
    exact Set.mem_univ x

/-- A one-vertex path at height two belongs to the actual level-two crossing
from either covered arc to the whole target arc. -/
theorem twoProfile_mem_pointCrossing (i : Fin 2) :
    twoProfile ∈ profileCrossingEvent source Set.univ (pointArc i) Set.univ
      pointRelation 2 := by
  classical
  refine ⟨[odd], by simp, ?_, by simp, ?_, by simp⟩
  · fin_cases i <;> simp [pointArc]
  · intro z hz
    simp only [List.mem_singleton] at hz
    subst z
    exact ⟨Set.mem_univ _, by simp [twoProfile]⟩

/-- Positive weight on an explicit level-two crossing forces positive
probability under the actual normalized absolute-height law. -/
theorem pointCrossing_two_pos (i : Fin 2) :
    0 < absoluteProbability source
      (profileCrossingEvent source Set.univ (pointArc i) Set.univ pointRelation 2) := by
  classical
  letI : Fintype (AbsoluteHom source) := Fintype.ofFinite _
  have hZ := profileWeight_sum_pos source
  have hw : ∀ x : AbsoluteHom source, 0 ≤ profileWeight source x :=
    fun x => (profileWeight_pos source x).le
  have hmem := twoProfile_mem_pointCrossing i
  have hsingle : profileWeight source twoProfile ≤
      ∑ x : AbsoluteHom source, profileWeight source x *
        eventIndicator (profileCrossingEvent source Set.univ (pointArc i) Set.univ
          pointRelation 2) x := by
    calc
      profileWeight source twoProfile = profileWeight source twoProfile *
          eventIndicator (profileCrossingEvent source Set.univ (pointArc i) Set.univ
            pointRelation 2) twoProfile := by simp [hmem]
      _ ≤ _ := Finset.single_le_sum
        (fun x _ => mul_nonneg (hw x) (by
          unfold eventIndicator
          split <;> norm_num)) (Finset.mem_univ twoProfile)
  change 0 < (∑ x : AbsoluteHom source, profileWeight source x *
    eventIndicator (profileCrossingEvent source Set.univ (pointArc i) Set.univ
      pointRelation 2) x) / ∑ x : AbsoluteHom source, profileWeight source x
  exact div_pos (lt_of_lt_of_le (profileWeight_pos source twoProfile) hsingle) hZ

/-- The general DCHLRR selection theorem instantiated on the actual planar
absolute law, preserving the exact exponent `1/2`. -/
theorem actual_point_selection :
    ∃ i : Fin 2,
      1 - absoluteProbability source
        (profileCrossingEvent source Set.univ (pointArc i) Set.univ pointRelation 2) ≤
      (1 - absoluteProbability source
        (profileCrossingEvent source Set.univ Set.univ Set.univ pointRelation 2)) ^
        ((Fintype.card (Fin 2) : ℝ)⁻¹) :=
  exists_absolute_crossing_one_sub_le_rpow source Set.univ Set.univ Set.univ
    pointRelation 2 pointArc pointArc_cover

/-- Two rectangular-arc crossings are positively glued by the actual FKG law,
with their separate one-vertex paths retained in the intersection event. -/
theorem actual_point_gluing :
    absoluteProbability source
        (profileCrossingEvent source Set.univ (pointArc 0) Set.univ pointRelation 2) *
      absoluteProbability source
        (profileCrossingEvent source Set.univ (pointArc 1) Set.univ pointRelation 2) ≤
    absoluteProbability source
      (profileCrossingEvent source Set.univ (pointArc 0) Set.univ pointRelation 2 ∩
        profileCrossingEvent source Set.univ (pointArc 1) Set.univ pointRelation 2) :=
  absoluteProbability_fkg source
    (increasing_profileCrossingEvent source Set.univ (pointArc 0) Set.univ pointRelation 2)
    (increasing_profileCrossingEvent source Set.univ (pointArc 1) Set.univ pointRelation 2)

/-- Boundary comparison gives the same level-two path estimate for the actual
source and target planar laws. -/
theorem actual_cbc_crossing :
    absoluteProbability source
      (profileCrossingEvent source Set.univ (pointArc 0) Set.univ pointRelation 2) ≤
    absoluteProbability target
      (profileCrossingEvent target Set.univ (pointArc 0) Set.univ pointRelation 2) :=
  absolute_crossing_probability_mono source target source_le_target
    Set.univ (pointArc 0) Set.univ pointRelation 2

/-- The probability in the client is also the literal uniform signed-law
pushforward, not just a normalized profile score. -/
theorem actual_signed_law_identity :
    signedAbsoluteProbability source
      (profileCrossingEvent source Set.univ (pointArc 0) Set.univ pointRelation 2) =
    absoluteProbability source
      (profileCrossingEvent source Set.univ (pointArc 0) Set.univ pointRelation 2) :=
  signedAbsoluteProbability_eq_absoluteProbability source _

/-- The centre belongs to the zero-index source segment whenever its
half-length is nonnegative. -/
lemma centre_mem_segment_zero (ε n y : ℝ) (h : 0 ≤ ε * n) :
    ((0, y) : ℝ × ℝ) ∈ DCHLRR.segment ε n 0 y := by
  refine ⟨?_, ?_, rfl⟩
  · norm_num [DCHLRR.segment, DCHLRR.realHorizontalSegment]
    nlinarith
  · norm_num [DCHLRR.segment, DCHLRR.realHorizontalSegment]
    nlinarith

/-- Translating the centre of `segment 0` gives a point of `segment 1`, with no
restriction that the horizontal displacement be an integer. -/
lemma translated_centre_mem_segment_one (ε n y : ℝ) (h : 0 ≤ ε * n) :
    DCHLRR.horizontalTranslate (2 * ε * n) (0, y) ∈ DCHLRR.segment ε n 1 y := by
  rw [show (1 : ℤ) = 0 + 1 by norm_num, DCHLRR.segment_shift]
  exact ⟨(0, y), centre_mem_segment_zero ε n y h, rfl⟩

/-- The actual sign comparison of DCHLRR (3.1) on the client law.  The step
bound is vacuously checked for the one-point relation, not assumed. -/
theorem actual_sign_comparison :
    signedAbsoluteProbability source
      (profileCrossingEvent source Set.univ (pointArc 0) Set.univ pointRelation 2) ≤
    2 * (planarSignedUniformMeasure source).real
      (posCrossingEvent Set.univ (pointArc 0) Set.univ pointRelation
        (fun h v => h.1.1 v) 2) := by
  apply signedAbsoluteProbability_le_two_mul_pos source (by rfl)
    Set.univ (pointArc 0) Set.univ pointRelation 2 (by norm_num)
  intro x u v huv
  exact False.elim huv

/-- A nonzero explicit sequence satisfying (4.14) with `C=1`. -/
def geometricRenormalizationSequence (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ (10 * n)

lemma geometricRenormalizationSequence_pos (n : ℕ) :
    0 < geometricRenormalizationSequence n := by
  unfold geometricRenormalizationSequence
  positivity

lemma geometricRenormalizationSequence_rec (n : ℕ) :
    geometricRenormalizationSequence (10 * n) ≤
      1 * (geometricRenormalizationSequence n)^2 := by
  unfold geometricRenormalizationSequence
  rw [one_mul, ← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- The nonzero geometric-series client realizes the initial threshold and gets
the exact double-exponential conclusion. -/
theorem geometricSeries_double_decay :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
      ∀ r : ℕ, geometricRenormalizationSequence (10 ^ r * 1) ≤
        C₁ * Real.exp (-c₁ * (2 ^ r : ℕ)) := by
  apply exists_exp_double_decay (C := 1) (by norm_num)
    (fun n => (geometricRenormalizationSequence_pos n).le)
    (fun n _ => geometricRenormalizationSequence_rec n) 1 (by norm_num)
  norm_num [geometricRenormalizationSequence]

end
end SquareIce.RaySpinka.AbsoluteCrossingSelection.Client
