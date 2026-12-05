import SquareIce.Probability.RaySpinkaAlternatingBoundaryClasses
import SquareIce.TorusLimit.Entropy.BoxEntropy

set_option warningAsError true
set_option autoImplicit false

/-!
# Topological entropy density of alternating-boundary squares

The finite alternating square cardinality has the same per-site logarithmic
asymptotics as the unrestricted proper box colouring count.  The argument uses
no external source, no new law and no limiting assumption.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.AlternatingBoundaryCount

open SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.TorusLimit
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess

noncomputable section

/-- Cardinality of the exact alternating-boundary height type on a positive
coordinate square. -/
noncomputable def alternatingSquareCard (n : ℕ) : ℕ :=
  @Fintype.card (FiniteAlternating.Height01 (positiveSquare n))
    (FiniteAlternating.height01Fintype _ (finiteSimplyConnected_positiveSquare n))

/-- Its natural-logarithm density per square vertex. -/
noncomputable def alternatingSquareLogDensity (n : ℕ) : ℝ :=
  Real.log (alternatingSquareCard n) / ((n + 1 : ℕ) : ℝ) ^ 2

/-- Identification of the Finset square and the rectangle subtype used by
`BoxColoring`. -/
def positiveSquareBoxEquiv (n : ℕ) :
    positiveSquare n ≃ RaySpinkaFiniteRectangles.Rectangle (n : ℤ) (n : ℤ) where
  toFun v := ⟨v.1, by rw [← coe_positiveSquare]; exact v.2⟩
  invFun v := ⟨v.1, by
    have hv : (v : ℤ × ℤ) ∈ RaySpinkaFiniteRectangles.Rectangle (n : ℤ) (n : ℤ) := v.2
    exact (Set.ext_iff.mp (coe_positiveSquare n) (v : ℤ × ℤ)).mpr hv⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forget the frozen alternating boundary while changing to the canonical
`BoxColoring` coordinates. -/
def alternatingColoringToBox (n : ℕ)
    (c : Coloring (squareLatticeModel (positiveSquare n) 0 1)) : BoxColoring n where
  val v := c.1 ((positiveSquareBoxEquiv n).symm v)
  property := by
    intro v w hvw
    exact c.2.1 _ _ hvw

lemma injective_alternatingColoringToBox (n : ℕ) :
    Function.Injective (alternatingColoringToBox n) := by
  intro c d h
  apply Subtype.ext
  funext v
  have he := congrFun (congrArg Subtype.val h) ((positiveSquareBoxEquiv n) v)
  exact he

lemma alternatingSquareCard_le_boxColoring (n : ℕ) :
    alternatingSquareCard n ≤ Fintype.card (BoxColoring n) := by
  let _ : Fintype (FiniteAlternating.Height01 (positiveSquare n)) :=
    FiniteAlternating.height01Fintype _ (finiteSimplyConnected_positiveSquare n)
  have hu := Fintype.card_le_of_injective (alternatingColoringToBox n)
    (injective_alternatingColoringToBox n)
  unfold alternatingSquareCard
  rw [Fintype.card_congr
    (FiniteAlternating.heightColorEquiv (positiveSquare n)
      (finiteSimplyConnected_positiveSquare n))]
  exact hu

lemma boxEntropyRatio_natCast (n : ℕ) :
    boxEntropyRatio n = boxLogCount n / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  unfold boxEntropyRatio
  norm_num

lemma alternatingSquareLogDensity_le_boxEntropyRatio (n : ℕ) :
    alternatingSquareLogDensity n ≤ boxEntropyRatio n := by
  rw [boxEntropyRatio_natCast]
  let _ : Fintype (FiniteAlternating.Height01 (positiveSquare n)) :=
    FiniteAlternating.height01Fintype _ (finiteSimplyConnected_positiveSquare n)
  unfold alternatingSquareLogDensity alternatingSquareCard boxLogCount
  let _ : Nonempty (FiniteAlternating.Height01 (positiveSquare n)) :=
    ⟨FiniteAlternating.colorToHeight _ (finiteSimplyConnected_positiveSquare n)
      (alternatingSquareLatticeColoring _ (by decide))⟩
  have hp : 0 < @Fintype.card (FiniteAlternating.Height01 (positiveSquare n))
      (FiniteAlternating.height01Fintype _ (finiteSimplyConnected_positiveSquare n)) :=
    Fintype.card_pos
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact Real.log_le_log (by exact_mod_cast hp)
    (by exact_mod_cast alternatingSquareCard_le_boxColoring n)

/-- Canonical largest modulo-three boundary class. -/
noncomputable def chosenBoundaryClass (m : ℕ) : Finset (BoxHeight m) :=
  Classical.choose (exists_boxBoundaryClass m)

lemma chosenBoundaryClass_pos (m : ℕ) : 0 < (chosenBoundaryClass m).card :=
  (Classical.choose_spec (exists_boxBoundaryClass m)).1

lemma boxHeight_card_le_mul_chosenBoundaryClass (m : ℕ) :
    Fintype.card (BoxHeight m) ≤ 3 ^ (4 * (m + 1)) * (chosenBoundaryClass m).card :=
  (Classical.choose_spec (exists_boxBoundaryClass m)).2.1

lemma chosenBoundaryClass_code (m : ℕ) (h : BoxHeight m)
    (hh : h ∈ chosenBoundaryClass m) (g : BoxHeight m)
    (hg : g ∈ chosenBoundaryClass m) : boxBoundaryCode m h = boxBoundaryCode m g :=
  (Classical.choose_spec (exists_boxBoundaryClass m)).2.2 h hh g hg

/-- Log density of a largest boundary class, indexed by side `k+1`. -/
noncomputable def chosenClassLogRate (k : ℕ) : ℝ :=
  Real.log ((chosenBoundaryClass (k + 1)).card : ℕ) / ((k + 2 : ℕ) : ℝ) ^ 2

private lemma chosenClass_log_upper (k : ℕ) :
    Real.log ((chosenBoundaryClass (k + 1)).card : ℕ) ≤ boxLogCount (k + 1) := by
  have hcard : (chosenBoundaryClass (k + 1)).card ≤ Fintype.card (BoxHeight (k + 1)) :=
    Finset.card_le_univ _
  have hpos := chosenBoundaryClass_pos (k + 1)
  have hposR : (0 : ℝ) < (chosenBoundaryClass (k + 1)).card := by exact_mod_cast hpos
  have hcardR : (chosenBoundaryClass (k + 1)).card ≤
      (Fintype.card (BoxHeight (k + 1)) : ℝ) := by exact_mod_cast hcard
  have hlog := Real.log_le_log hposR hcardR
  have hbox : boxLogCount (k + 1) =
      Real.log (3 : ℕ) + Real.log (Fintype.card (BoxHeight (k + 1))) := by
    unfold boxLogCount
    rw [card_boxColoring]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
  rw [hbox]
  have hnon : 0 ≤ Real.log (3 : ℕ) := Real.log_nonneg (by norm_num)
  linarith

private lemma chosenClass_log_lower (k : ℕ) :
    boxLogCount (k + 1) -
        9 * Real.log 3 * ((k + 2 : ℕ) : ℝ) ≤
      Real.log ((chosenBoundaryClass (k + 1)).card : ℕ) := by
  have hc := card_boxColoring (k + 1)
  have hb := boxHeight_card_le_mul_chosenBoundaryClass (k + 1)
  have hreal : (Fintype.card (BoxColoring (k + 1)) : ℝ) ≤
      (3 : ℝ) * (3 : ℝ) ^ (4 * (k + 2 : ℕ)) * (chosenBoundaryClass (k + 1)).card := by
    rw [hc]
    have hb' : (Fintype.card (BoxHeight (k + 1)) : ℝ) ≤
        (3 : ℝ) ^ (4 * (k + 2 : ℕ)) * (chosenBoundaryClass (k + 1)).card := by
      exact_mod_cast hb
    push_cast at hb' ⊢
    nlinarith
  have hpos : (0 : ℝ) < Fintype.card (BoxColoring (k + 1)) := by positivity
  have hlog := Real.log_le_log hpos hreal
  have hS : ((chosenBoundaryClass (k + 1)).card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (chosenBoundaryClass_pos (k + 1)))
  rw [Real.log_mul (by positivity) hS,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))
  have hlog3 : 0 ≤ Real.log 3 := by positivity
  have hk2 : (0 : ℝ) ≤ (k + 2 : ℕ) := by positivity
  have hfactor : (0 : ℝ) ≤ 5 * ((k + 2 : ℕ) : ℝ) - 1 := by
    push_cast
    linarith
  have hmul : 0 ≤ Real.log 3 * (5 * ((k + 2 : ℕ) : ℝ) - 1) :=
    mul_nonneg hlog3 hfactor
  unfold boxLogCount
  push_cast at hmul ⊢
  linarith

lemma boxEntropyRatio_sub_error_le_chosenClassLogRate (k : ℕ) :
    boxEntropyRatio (k + 1) - 9 * Real.log 3 / ((k + 2 : ℕ) : ℝ) ≤
      chosenClassLogRate k := by
  have hl := chosenClass_log_lower k
  rw [boxEntropyRatio_natCast]
  unfold chosenClassLogRate
  have hM : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hconvert : boxLogCount (k + 1) / ((k + 2 : ℕ) : ℝ) ^ 2 -
      9 * Real.log 3 / ((k + 2 : ℕ) : ℝ) =
      (boxLogCount (k + 1) - 9 * Real.log 3 * ((k + 2 : ℕ) : ℝ)) /
        ((k + 2 : ℕ) : ℝ) ^ 2 := by
    field_simp
  rw [hconvert]
  exact div_le_div_of_nonneg_right hl (sq_nonneg _)

lemma chosenClassLogRate_le_boxEntropyRatio (k : ℕ) :
    chosenClassLogRate k ≤ boxEntropyRatio (k + 1) := by
  have hu := chosenClass_log_upper k
  rw [boxEntropyRatio_natCast]
  unfold chosenClassLogRate
  exact div_le_div_of_nonneg_right hu (sq_nonneg _)

lemma tendsto_chosenClassLogRate :
    Tendsto chosenClassLogRate atTop (𝓝 boxTopologicalEntropy) := by
  have hbase : Tendsto (fun k : ℕ => boxEntropyRatio (k + 1)) atTop
      (𝓝 boxTopologicalEntropy) := by
    exact tendsto_boxEntropyRatio.comp (tendsto_add_atTop_nat 1)
  have herr : Tendsto (fun k : ℕ => 9 * Real.log 3 / ((k + 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    exact (tendsto_const_div_atTop_nhds_zero_nat (9 * Real.log 3)).comp
      (tendsto_add_atTop_nat 2)
  have hlow := hbase.sub herr
  simp only [sub_zero] at hlow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hbase
    (Filter.Eventually.of_forall boxEntropyRatio_sub_error_le_chosenClassLogRate)
    (Filter.Eventually.of_forall chosenClassLogRate_le_boxEntropyRatio)

/-- Uniform height bound used for the block at side `k+1`. -/
noncomputable def entropyBoxBound (k : ℕ) : ℕ := boxHeightUniformBound (k + 1)

/-- The multiplicity `R+1`, always positive, used with that block. -/
noncomputable def entropyBlockMultiplicity (k : ℕ) : ℕ := entropyBoxBound k + 1

/-- Explicit target square side. -/
noncomputable def entropySquareSide (k : ℕ) : ℕ :=
  countSquareSide (k + 1) (entropyBlockMultiplicity k) (entropyBoxBound k)

lemma entropyBlockMultiplicity_pos (k : ℕ) : 0 < entropyBlockMultiplicity k := by
  unfold entropyBlockMultiplicity
  omega

lemma entropySquareSide_eq (k : ℕ) :
    entropySquareSide k = 2 * entropyBlockMultiplicity k * (k + 2) := by
  unfold entropySquareSide countSquareSide entropyBlockMultiplicity
  ring

lemma two_mul_add_two_le_entropySquareSide (k : ℕ) :
    2 * (k + 2) ≤ entropySquareSide k := by
  rw [entropySquareSide_eq]
  have hq := entropyBlockMultiplicity_pos k
  nlinarith

lemma tendsto_entropySquareSide : Tendsto entropySquareSide atTop atTop := by
  apply tendsto_atTop_mono (fun k => show k ≤ entropySquareSide k by
    have h := two_mul_add_two_le_entropySquareSide k
    omega)
  exact tendsto_id

lemma entropyCardLower (k : ℕ) :
    (chosenBoundaryClass (k + 1)).card ^ ((2 * entropyBlockMultiplicity k) ^ 2) ≤
      alternatingSquareCard (entropySquareSide k) := by
  have h := card_boundaryClass_pow_le_height01 (m := k + 1)
    (q := entropyBlockMultiplicity k) (by omega) (entropyBlockMultiplicity_pos k)
    (chosenBoundaryClass (k + 1)) (chosenBoundaryClass_code (k + 1))
  unfold alternatingSquareCard
  exact h

lemma entropyLogLower (k : ℕ) :
    ((2 * entropyBlockMultiplicity k : ℕ) : ℝ) ^ 2 *
        Real.log ((chosenBoundaryClass (k + 1)).card : ℕ) /
        ((entropySquareSide k + 1 : ℕ) : ℝ) ^ 2 ≤
      alternatingSquareLogDensity (entropySquareSide k) := by
  have hc := entropyCardLower k
  have hbase : (0 : ℝ) <
      (chosenBoundaryClass (k + 1)).card ^ ((2 * entropyBlockMultiplicity k) ^ 2) := by
    have hp : (0 : ℝ) < (chosenBoundaryClass (k + 1)).card := by
      exact_mod_cast chosenBoundaryClass_pos (k + 1)
    exact pow_pos hp _
  have hreal : ((chosenBoundaryClass (k + 1)).card : ℝ) ^
      ((2 * entropyBlockMultiplicity k) ^ 2) ≤
      (alternatingSquareCard (entropySquareSide k) : ℝ) := by exact_mod_cast hc
  have hlog := Real.log_le_log hbase hreal
  rw [Real.log_pow] at hlog
  push_cast at hlog
  unfold alternatingSquareLogDensity
  have hh := div_le_div_of_nonneg_right hlog (sq_nonneg ((entropySquareSide k + 1 : ℕ) : ℝ))
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh

/-- Squared ratio by which the explicit independent-grid side approaches the
whole enlarged square side. -/
noncomputable def entropyLowerFactor (k : ℕ) : ℝ :=
  ((entropySquareSide k : ℝ) / ((entropySquareSide k : ℝ) + 1)) ^ 2

lemma entropyLowerFactor_mul_le (k : ℕ) :
    entropyLowerFactor k * chosenClassLogRate k ≤
      alternatingSquareLogDensity (entropySquareSide k) := by
  calc
    entropyLowerFactor k * chosenClassLogRate k =
        ((2 * entropyBlockMultiplicity k : ℕ) : ℝ) ^ 2 *
          Real.log ((chosenBoundaryClass (k + 1)).card : ℕ) /
          ((entropySquareSide k + 1 : ℕ) : ℝ) ^ 2 := by
      unfold entropyLowerFactor chosenClassLogRate
      have hN : (entropySquareSide k : ℝ) + 1 ≠ 0 := by positivity
      have hK : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hside : (entropySquareSide k : ℝ) =
          2 * (entropyBlockMultiplicity k : ℝ) * ((k + 2 : ℕ) : ℝ) := by
        exact_mod_cast entropySquareSide_eq k
      push_cast
      rw [hside]
      field_simp [hN, hK]
      push_cast
      ring
    _ ≤ alternatingSquareLogDensity (entropySquareSide k) := entropyLogLower k

lemma tendsto_entropyLowerFactor : Tendsto entropyLowerFactor atTop (𝓝 1) := by
  have hn : Tendsto entropySquareSide atTop atTop := tendsto_entropySquareSide
  have hzero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hn
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  simp only [sub_zero] at h
  have hr : Tendsto (fun k : ℕ =>
      (entropySquareSide k : ℝ) / ((entropySquareSide k : ℝ) + 1)) atTop (𝓝 1) := by
    apply h.congr'
    filter_upwards with k
    have hN : (entropySquareSide k : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    field_simp [hN]
    ring
  have hs := hr.pow 2
  norm_num at hs
  change Tendsto (fun k : ℕ =>
    ((entropySquareSide k : ℝ) / ((entropySquareSide k : ℝ) + 1)) ^ 2) atTop (𝓝 1)
  exact hs

end
end SquareIce.RaySpinka.AlternatingBoundaryCount
