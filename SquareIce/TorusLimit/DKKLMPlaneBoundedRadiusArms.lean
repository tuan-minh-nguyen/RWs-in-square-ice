import SquareIce.Probability.DKKLMAnnulusBlockingPattern
import SquareIce.Probability.DKKLMAnnulusArmCapacity
import SquareIce.Probability.DKKLMAnnulusCircuitTail
import SquareIce.TorusLimit.DKKLMPlaneEvenSpinFiniteEnergy

set_option autoImplicit false
set_option warningAsError true

/-!
# The bounded-radius case of the annular arm estimate

We apply finite energy to the spin pattern that makes the signed count
zero. The deterministic upper bound on the total number of arms then
gives a geometric tail for every threshold on a bounded range of radii.
-/

open scoped Topology ENNReal
open Filter MeasureTheory Set Metric
open SquareIce InfiniteVolume

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

open Client

private theorem card_annulusEvenFaces_le_of_radius_le
    (x : ℝ × ℝ) (r : ℝ) (N : ℕ) (hrN : r ≤ (N : ℝ)) :
    (annulusEvenFaces x 0 (2 * r)).card ≤ (4 * N + 3) ^ 2 := by
  let c : Lattice := (⌊x.1⌋, ⌊x.2⌋)
  let M : ℤ := 2 * (N : ℤ) + 1
  let S := (Finset.Icc (c.1 - M) (c.1 + M)) ×ˢ (Finset.Icc (c.2 - M) (c.2 + M))
  have hsub : annulusEvenFaces x 0 (2 * r) ⊆ S := by
    intro z hz
    have h := ((mem_annulusEvenFaces x 0 (2 * r) z).mp hz).2.2
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at h
    obtain ⟨h₁, h₂⟩ := h
    have h₁' : ((c.1 : ℤ) : ℝ) - (M : ℝ) ≤ (z.1 : ℝ) ∧
        (z.1 : ℝ) ≤ (c.1 : ℝ) + (M : ℝ) := by
      rcases abs_le.mp h₁ with ⟨hl, hu⟩
      dsimp only [c, M]
      push_cast
      exact ⟨by linarith [Int.floor_le x.1], by linarith [Int.lt_floor_add_one x.1]⟩
    have h₂' : ((c.2 : ℤ) : ℝ) - (M : ℝ) ≤ (z.2 : ℝ) ∧
        (z.2 : ℝ) ≤ (c.2 : ℝ) + (M : ℝ) := by
      rcases abs_le.mp h₂ with ⟨hl, hu⟩
      dsimp only [c, M]
      push_cast
      exact ⟨by linarith [Int.floor_le x.2], by linarith [Int.lt_floor_add_one x.2]⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by exact_mod_cast h₁'),
      Finset.mem_Icc.mpr (by exact_mod_cast h₂')⟩
  have hcount (u : ℤ) : (Finset.Icc (u - M) (u + M)).card = 4 * N + 3 := by
    rw [Int.card_Icc]
    dsimp only [M]
    omega
  exact (Finset.card_le_card hsub).trans_eq (by simp [S, hcount, pow_two])

private theorem measure_pattern_le_of_bounded_radius
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {P : ProbabilityMeasure PlaneSpinState} (hP : Tendsto (e8Sequence ∘ φ) atTop (𝓝 P))
    (x : ℝ × ℝ) {r : ℝ} (N : ℕ) (hrN : r ≤ N)
    (ξ : annulusEvenFaces x 0 (2 * r) → Bool) {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E) :
    ((32 : ℝ) ^ (4 * N + 3) ^ 2)⁻¹ * (P : Measure PlaneSpinState).real E ≤
      (P : Measure PlaneSpinState).real (E ∩ planePatternCell (annulusEvenFaces x 0 (2 * r)) ξ) := by
  let S := annulusEvenFaces x 0 (2 * r)
  have hcard : S.card ≤ (4 * N + 3) ^ 2 := card_annulusEvenFaces_le_of_radius_le x r N hrN
  have hδ : ((32 : ℝ) ^ (4 * N + 3) ^ 2)⁻¹ ≤ ((32 : ℝ) ^ S.card)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hcard)
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  exact (mul_le_mul_of_nonneg_right hδ measureReal_nonneg).trans
    (inv_pow_mul_le_planePatternCell_inter_exterior_of_tendsto_e8Sequence hφ hP S
      (fun z hz => ((mem_annulusEvenFaces x 0 (2 * r) z).mp hz).1) ξ hB)

/-- At every fixed radius cutoff, there is a uniform positive probability
of a zero signed count, under any exterior even-spin observation. -/
theorem measure_one_le_signedK_le_of_bounded_radius
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {P : ProbabilityMeasure PlaneSpinState} (hP : Tendsto (e8Sequence ∘ φ) atTop (𝓝 P))
    (x : ℝ × ℝ) {r : ℝ} (hr : 4 ≤ r) (N : ℕ) (hrN : r ≤ N)
    (hshift : r + 1 ≤ 2 * r - 1) {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E) :
    (P : Measure PlaneSpinState)
        (E ∩ {ω | 1 ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift 1 (-1)}) ≤
      ENNReal.ofReal (1 - ((32 : ℝ) ^ (4 * N + 3) ^ 2)⁻¹) * (P : Measure PlaneSpinState) E := by
  classical
  let S := annulusEvenFaces x 0 (2 * r)
  let δ := ((32 : ℝ) ^ (4 * N + 3) ^ 2)⁻¹
  let ξ (z : S) : Bool := decide (r + 2 < squareDistance x (Pick.toReal z.1))
  let T := planePatternCell S ξ
  let A := {ω : PlaneSpinState | 1 ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift 1 (-1)}
  let μ : Measure PlaneSpinState := P
  have hδone : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hmass : δ * μ.real E ≤ μ.real (E ∩ T) :=
    measure_pattern_le_of_bounded_radius hφ hP x N hrN ξ hE
  have hsub : E ∩ A ⊆ E \ T := by
    rintro ω ⟨hω, hK⟩
    refine ⟨hω, fun hT => ?_⟩
    have hspin (z : Lattice) (he : EvenFace z)
        (hz : squareDistance x (Pick.toReal z) ≤ 2 * r) :
        evenSpin (planeHeight ω) z = if r + 2 < squareDistance x (Pick.toReal z) then 1 else -1 := by
      have hzS : z ∈ S := (mem_annulusEvenFaces x 0 (2 * r) z).mpr
        ⟨he, dist_nonneg, (squareDistance_eq_dist x (Pick.toReal z)) ▸ hz⟩
      have hξ : finitePlaneObservation S ω ⟨z, hzS⟩ = ξ ⟨z, hzS⟩ := congrFun hT _
      change planeSpin ω z = decide (r + 2 < squareDistance x (Pick.toReal z)) at hξ
      rw [evenSpin_eq_if_planeSpin, hξ]
      split <;> simp_all
    change 1 ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift 1 (-1) at hK
    rw [continuousSignedK_eq_zero_of_annulus_spin_pattern (planeHeight ω) x hr hshift hspin] at hK
    omega
  have hpart := measureReal_inter_add_sdiff (μ := μ) (s := E)
    (isClopen_planePatternCell S ξ).1.measurableSet
  have hreal : μ.real (E ∩ A) ≤ (1 - δ) * μ.real E := by
    linarith [measureReal_mono (μ := μ) hsub]
  have hconv := ENNReal.ofReal_le_ofReal hreal
  rwa [ofReal_measureReal, ENNReal.ofReal_mul (sub_nonneg.mpr hδone), ofReal_measureReal] at hconv


/-- The square-ice spin law has a conditional geometric tail at every
threshold on doubled annuli of bounded inner radius. -/
theorem exists_exterior_boundedRadius_signedK_tail
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {P : ProbabilityMeasure PlaneSpinState} (hP : Tendsto (e8Sequence ∘ φ) atTop (𝓝 P))
    (N : ℕ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → r ≤ N → ∀ (hshift : r + 1 ≤ 2 * r - 1)
        (k : ℕ) (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
        (P : Measure PlaneSpinState)
            (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift 1 (-1)}) ≤
          ENNReal.ofReal q ^ k * (P : Measure PlaneSpinState) E := by
  let δ := ((32 : ℝ) ^ (4 * N + 3) ^ 2)⁻¹
  let M : ℕ := 16 * N + 24
  let q := 1 - δ / (M : ℝ)
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by dsimp [M]; omega)
  have hMp : 0 < (M : ℝ) := zero_lt_one.trans_le hM
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ < 1 := by
    apply inv_lt_one_of_one_lt₀
    apply one_lt_pow₀ (by norm_num : (1 : ℝ) < 32)
    positivity
  have hq : 0 < q := sub_pos.mpr ((div_le_self hδ.le hM).trans_lt hδ₁)
  have hq₁ : q < 1 := sub_lt_self _ (div_pos hδ hMp)
  refine ⟨q, hq, hq₁, ?_⟩
  intro x r hr hN hshift k E hE
  let μ : Measure PlaneSpinState := P
  let A (k : ℕ) := E ∩ {ω : PlaneSpinState |
    k ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift 1 (-1)}
  change μ (A k) ≤ _
  by_cases hk : k = 0
  · subst k
    simpa only [pow_zero, one_mul] using measure_mono (μ := μ) (s := A 0) inter_subset_left
  by_cases hcap : k ≤ M
  · have hmono : μ (A k) ≤ μ (A 1) := measure_mono
      (fun _ hω => ⟨hω.1, (show 1 ≤ k by omega).trans hω.2⟩)
    have hon := measure_one_le_signedK_le_of_bounded_radius hφ hP x hr N hN hshift hE
    have hle : 1 - δ ≤ q ^ k := by
      have hbern := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ q by linarith) k
      have hkM : (k : ℝ) ≤ M := by exact_mod_cast hcap
      have hdiv := mul_le_mul_of_nonneg_right hkM (div_nonneg hδ.le hMp.le)
      rw [show q - 1 = -(δ / (M : ℝ)) by dsimp [q]; ring, mul_neg] at hbern
      rw [mul_div_cancel₀ δ hMp.ne'] at hdiv
      linarith
    exact hmono.trans (hon.trans (by
      rw [← ENNReal.ofReal_pow hq.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _))
  · have hempty : A k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have hk' : (M : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_not_ge hcap)
      have hm := continuousSignedK_le (planeHeight ω) x (by linarith : 0 ≤ r) hshift 1 (-1)
      have hω' : (k : ℝ) ≤ (continuousSignedK (planeHeight ω) x r (2 * r) hshift 1 (-1) : ℝ) :=
        by exact_mod_cast hω.2
      simp only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hk'
      linarith
    rw [hempty, measure_empty]
    exact zero_le

/-- The single signed circuit estimate also holds on every bounded
range of radii, with a constant depending only on the cutoff. -/
theorem measure_planeAnnularCircuitEvent_lower_of_bounded_radius
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {P : ProbabilityMeasure PlaneSpinState} (hP : Tendsto (e8Sequence ∘ φ) atTop (𝓝 P))
    (x : ℝ × ℝ) {r : ℝ} (hr : 4 ≤ r) (N : ℕ) (hrN : r ≤ N) (κ : ℤ)
    (hκ : κ = 1 ∨ κ = -1) {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E) :
    ENNReal.ofReal (((32 : ℝ) ^ (4 * N + 3) ^ 2)⁻¹) * (P : Measure PlaneSpinState) E ≤
      (P : Measure PlaneSpinState) (E ∩ planeAnnularCircuitEvent x r (2 * r) κ) := by
  classical
  let S := annulusEvenFaces x 0 (2 * r)
  let ξ (_ : S) : Bool := decide (κ = 1)
  let T := planePatternCell S ξ
  let μ : Measure PlaneSpinState := P
  have hsub : T ⊆ planeAnnularCircuitEvent x r (2 * r) κ := by
    intro ω hT
    obtain ⟨γ, C, hC, hxC⟩ := exists_signedCircuit_surrounding_closedSquare
      (planeHeight ω) x (by linarith : 1 ≤ r) κ (by
        intro z he hz
        have hz' : dist (Pick.toReal z) x ≤ 2 * r := by
          rw [← squareDistance_eq_dist]
          exact hz.2.trans (by linarith)
        have hzS : z ∈ S := (mem_annulusEvenFaces x 0 (2 * r) z).mpr ⟨he, dist_nonneg, hz'⟩
        have hξ : finitePlaneObservation S ω ⟨z, hzS⟩ = ξ ⟨z, hzS⟩ := congrFun hT _
        change planeSpin ω z = decide (κ = 1) at hξ
        rw [evenSpin_eq_if_planeSpin, hξ]
        rcases hκ with h | h <;> simp [h])
    exact ⟨γ, C, fun z hz => ⟨(hC hz).1, (hC hz).2.trans (by linarith)⟩,
      hxC (mem_closedBall_self (by linarith))⟩
  have hreal := (measure_pattern_le_of_bounded_radius hφ hP x N hrN ξ hE).trans
    (measureReal_mono (μ := μ) (inter_subset_inter_right E hsub))
  have hconv := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_mul (by positivity), ofReal_measureReal, ofReal_measureReal] at hconv

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
