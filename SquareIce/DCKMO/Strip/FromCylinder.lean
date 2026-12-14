import SquareIce.DCKMO.Strip.SquareLaw
import SquareIce.SixVertex.Cylinder.AlternatingBethe

/-!
# Passage from the finite cylinder bounds to the middle strip

We combine the two conditional count inequalities of DCKMO Lemmas 4.4
and 4.5 with the square-ice free-energy estimate. The count form works
also when a conditioning event has zero mass.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Finset Filter MeasureTheory Topology
open SquareIce.Environment.Torus.SixVertexRowTrace SquareIce.SixVertexBethe
open SquareIce.DCKMOStripBoundary
open scoped Classical

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- Two outer-slice bounds per selected pair suffice for the lower count
in (4.8). For the upper count it suffices to select at least half of the
pairs. A strip bound greater than one gives the upper count by inclusion. -/
theorem ridge_fence_counts_of_selected_pairs
    {α : Type*} [DecidableEq α] (C A : Finset α) (R F : α → Prop)
    {s g : ℕ} (hhalf : s ≤ 2 * g) (hg : g ≤ s)
    {q p : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hp₀ : 0 ≤ p)
    (hA : A ⊆ C.filter R)
    (hlower : q ^ (2 * g) * ((C.filter R).card : ℝ) ≤
      ((C.filter (fun f => R f ∧ F f)).card : ℝ))
    (hupper : ((C.filter (fun f => R f ∧ F f)).card : ℝ) ≤
      (2 * p) ^ g * ((C.filter F).card : ℝ)) :
    ∃ ridge fence : Finset α, fence ⊆ C ∧ A ⊆ ridge ∧
      q ^ (3 * s) * (ridge.card : ℝ) ≤ ((ridge ∩ fence).card : ℝ) ∧
      ((ridge ∩ fence).card : ℝ) ≤ (2 * p) ^ ((s : ℝ) / 2) * (fence.card : ℝ) := by
  have hinter : C.filter R ∩ C.filter F = C.filter (fun f => R f ∧ F f) := by
    ext f
    simp only [Finset.mem_inter, Finset.mem_filter]
    tauto
  refine ⟨C.filter R, C.filter F, Finset.filter_subset _ _, hA, ?_, ?_⟩
  · rw [hinter]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq₀ hq₁ (by omega : 2 * g ≤ 3 * s))
      (by positivity)).trans hlower
  · by_cases hp₁ : 2 * p ≤ 1
    · rw [hinter]
      refine hupper.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [← Real.rpow_natCast]
      have hb : (s : ℝ) ≤ 2 * (g : ℝ) := by exact_mod_cast hhalf
      exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) hp₁ (by positivity) (by linarith)
    · have hf : (((C.filter R ∩ C.filter F).card : ℕ) : ℝ) ≤ (C.filter F).card := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : C.filter R ∩ C.filter F ⊆ C.filter F)
      exact hf.trans (le_mul_of_one_le_left (by positivity)
        (Real.one_le_rpow (lt_of_not_ge hp₁).le (by positivity)))

private theorem stripProbability_lower_of_counts {α : Type*} [DecidableEq α]
    {C A ridge fence : Finset α} (hC : C.Nonempty) (hFC : fence ⊆ C) (hAR : A ⊆ ridge)
    {s : ℕ} (hs : 0 < s) {c p lower : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hF : c ^ (3 * s) * (ridge.card : ℝ) ≤ ((ridge ∩ fence).card : ℝ))
    (hR : ((ridge ∩ fence).card : ℝ) ≤ (2 * p) ^ ((s : ℝ) / 2) * (fence.card : ℝ))
    (hA : lower ≤ ((A.card : ℝ) / C.card) ^ ((2 : ℝ) / s)) :
    c ^ 6 / 2 * lower ≤ p := by
  have hCn : 0 < (C.card : ℝ) := by exact_mod_cast card_pos.mpr hC
  have hpc : 0 ≤ (2 * p) ^ ((s : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have hcardA : (A.card : ℝ) ≤ ridge.card := by exact_mod_cast Finset.card_le_card hAR
  have hcardF : (fence.card : ℝ) ≤ C.card := by exact_mod_cast Finset.card_le_card hFC
  have hmass : c ^ (3 * s) * ((A.card : ℝ) / C.card) ≤ (2 * p) ^ ((s : ℝ) / 2) := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hCn).mpr <|
      (mul_le_mul_of_nonneg_left hcardA (pow_nonneg hc _)).trans
        (hF.trans (hR.trans (mul_le_mul_of_nonneg_left hcardF hpc)))
  have hpow := Real.rpow_le_rpow (show 0 ≤ c ^ (3 * s) * ((A.card : ℝ) / C.card) by positivity)
    hmass (show 0 ≤ (2 : ℝ) / s by positivity)
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have he₁ : ((3 * s : ℕ) : ℝ) * (2 / (s : ℝ)) = (6 : ℕ) := by
    push_cast
    field_simp
    norm_num
  have he₂ : ((s : ℝ) / 2) * (2 / (s : ℝ)) = 1 := by field_simp
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast c (3 * s),
    ← Real.rpow_mul hc, he₁, Real.rpow_natCast, ← Real.rpow_mul (by positivity), he₂,
    Real.rpow_one] at hpow
  have hl := (mul_le_mul_of_nonneg_left hA (pow_nonneg hc 6)).trans hpow
  linarith

/-- The two joint counts needed in DCKMO (4.8), for the low and high
crossings on a single realization of the low-component revelation. -/
def CylinderSliceCountComparisons (R K : ℕ) (c p : ℝ) : Prop :=
  let B := 4 * (R / 39168)
  ∀ (j t : ℕ), 0 < t →
    let N := (j + 1) * B - 1
    let m := 3 * R * t - 1
    ∀ (S : Fin (2 * (j + 1)) → Fin (N + 1)) (f : Fin (N + 1) → Fin (m + 2) → ℤ),
      f ∈ cylinderHeightFinset N (m + 1) ((N + 1) / 2) 0 →
      HasCylinderAlternatingCrossingsAt f (K : ℤ) (j + 1) S →
      let C := cylinderClusterRevelation N (m + 1) ((N + 1) / 2) f 1
        (cylinderAlternatingZeroStarts (m := m) S)
      ∃ ridge fence : Finset (Fin (N + 1) → Fin (m + 2) → ℤ),
        fence ⊆ C ∧
        C.filter (fun g => HasCylinderAlternatingCrossingsAt g (K : ℤ) (j + 1) S) ⊆ ridge ∧
        c ^ (3 * ((j + 1) * t)) * (ridge.card : ℝ) ≤ ((ridge ∩ fence).card : ℝ) ∧
        ((ridge ∩ fence).card : ℝ) ≤ (2 * p) ^ ((((j + 1) * t : ℕ) : ℝ) / 2) * (fence.card : ℝ)

/-- Using the cylinder comparisons and the free-energy bound, we obtain
a positive lower bound independent of the strip height. -/
theorem middleStripVertical_probability_lower_of_cylinder_comparisons
    {R K : ℕ} (hK : 4 ≤ K) (hKe : Even K) (hR : 39168 * K ≤ R)
    (ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * R)))) (level : ℤ)
    {c : ℝ} (hc : 0 ≤ c)
    (hcomparisons : CylinderSliceCountComparisons R K c
      ((ν : Measure (StripHeights (flatStripReference (3 * R)))).real
        (middleStripVerticalEvent (Set.Icc 0 (2 * ((R : ℤ) / 408))) level))) :
    c ^ 6 / 2 * Real.exp (-(156672 : ℝ) * (iceBetheQuadraticConstant * (K : ℝ) ^ 2 + 1)) ≤
      (ν : Measure (StripHeights (flatStripReference (3 * R)))).real
        (middleStripVerticalEvent (Set.Icc 0 (2 * ((R : ℤ) / 408))) level) := by
  obtain ⟨-, hj⟩ := eventually_cylinder_alternating_exploration_power_lower hK hKe hR
  obtain ⟨j, hj⟩ := hj.exists
  obtain ⟨t, ht, hBethe⟩ := ((eventually_ge_atTop (1 : ℕ)).and hj).exists
  obtain ⟨S, f, hf, hA, hlow⟩ := hBethe
  obtain ⟨ridge, fence, hFC, hAR, hF, hR'⟩ := hcomparisons j t ht S f hf hA
  exact stripProbability_lower_of_counts
    (cylinderClusterRevelation_nonempty hf 1 (cylinderAlternatingZeroStarts S)) hFC hAR
    (Nat.mul_pos (Nat.succ_pos _) ht) hc measureReal_nonneg hF hR' hlow

/-- The two count comparisons at all large even scales suffice for the
height-102 circuit bound on the flat square. We take a subsequential
limit of the centred finite strips at each scale. -/
theorem exists_pos_flatSquareCircuitProbability_height102_of_cylinderComparisons
    {K : ℕ} (hK : 4 ≤ K) (hKe : Even K) {c : ℝ} (hc : 0 < c)
    (hcomparisons : ∀ (R : ℕ), 39168 * K ≤ R → Even (R : ℤ) →
      ∀ {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * R)))} {φ : ℕ → ℕ},
        StrictMono φ →
        Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * R))
          (flatStripReference_parity (3 * R)) (flatStripReference_bound (3 * R))
          (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν) →
        CylinderSliceCountComparisons R K c
          ((ν : Measure (StripHeights (flatStripReference (3 * R)))).real
            (middleStripVerticalEvent (Set.Icc 0 (2 * ((R : ℤ) / 408))) 4167935))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      δ ≤ flatSquareCircuitProbability (-2 * (r : ℤ) - 1) (4 * (r : ℤ) + 1) (by omega)
        ((r : ℝ) - 1 / 2) (2 * (r : ℝ)) 102 := by
  let p := c ^ 6 / 2 * Real.exp (-(156672 : ℝ) * (iceBetheQuadraticConstant * (K : ℝ) ^ 2 + 1))
  have hp : 0 < p := by dsimp [p]; positivity
  apply exists_pos_flatSquareCircuitProbability_height102_of_uniform_middleStrip hp
  intro R hR heven
  obtain ⟨ν, φ, hφ, hν⟩ := exists_referenceStripProbability_subseq
    (flatStripReference_isHeight (3 * R)) (flatStripReference_parity (3 * R))
    (flatStripReference_bound (3 * R))
  exact ⟨ν, φ, hφ, hν, middleStripVertical_probability_lower_of_cylinder_comparisons
    hK hKe hR ν 4167935 hc.le (hcomparisons R hR heven hφ hν)⟩

end SquareIce.RaySpinka.DCKMOBoundaryPushing
