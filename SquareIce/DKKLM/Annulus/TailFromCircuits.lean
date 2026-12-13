import SquareIce.DKKLM.Annulus.AnnularGluing
import SquareIce.DKKLM.Annulus.CircuitBoundFromDCKMO
import SquareIce.DKKLM.Crossings.DoublingAnnulusRectangleTail
import SquareIce.DKKLM.Plane.BoundedRadiusArms

set_option autoImplicit false
set_option warningAsError true

/-!
# The quadratic arm bound from the two exterior estimates

The buffered rectangle tail is used only at large thresholds. At the
remaining thresholds, we use a single-circuit estimate of each sign on
doubled annuli. This is the circuit estimate of DKKLM, arXiv:2603.06268v1,
Corollary 16.6, in the conditional form for the plane spin law.
-/

open scoped ENNReal Topology
open Filter MeasureTheory Set
open SquareIce InfiniteVolume OrderedRectangleCrossings

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

open UnpinnedDKKLM Client EnvironmentCompact Entropy M7
open UnpinnedDKKLM.FullPlaneConditional

/-- Steps for large arm counts and for the first threshold combine on
the arrow law. The single-circuit input is on doubled annuli. -/
theorem exists_actualContinuousK_quadratic_tail_of_crossings_and_single_circuits
    (π : ProbabilityMeasure Environment) {q δ : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hcross : ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), 0 < n →
      ∀ (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (bufferedCrossingEvenFaces v n d)] E →
        (planeSpinLaw π : Measure PlaneSpinState)
            (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) ≤
          ENNReal.ofReal q ^ k * (planeSpinLaw π : Measure PlaneSpinState) E)
    (hcircuits : ∀ (x : ℝ × ℝ) (a : ℝ), 4 ≤ a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
      ∀ (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] E →
        ENNReal.ofReal δ * (planeSpinLaw π : Measure PlaneSpinState) E ≤
          (planeSpinLaw π : Measure PlaneSpinState) (E ∩ planeAnnularCircuitEvent x a (2 * a) κ)) :
    ∃ β : ℝ, 0 < β ∧
      ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R → ∀ (hshift : r + 1 ≤ R - 1)
        (k : ℕ), (π : Measure Environment) {ω | k ≤ actualContinuousK ω x r R hshift} ≤
          2 * ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2)) := by
  let μ : Measure PlaneSpinState := planeSpinLaw π
  obtain ⟨g, hg, hg₁, M, hM, hgeom⟩ :=
    exists_doubling_geometric_tail_above_of_crossings μ 1 (-1) hq hq₁ hcross
  obtain ⟨c, hc, hc₁, hquad⟩ := exists_doubling_continuousSignedK_quadratic_tail_above
    μ 1 (-1) M hg hg₁ hgeom
  let βlarge := -Real.log c / Real.log 32
  let βfirst := -Real.log (1 - δ ^ 2) / Real.log 512
  let βsmall := Real.log 2 / Real.log 32
  let β := min βlarge (min βfirst βsmall / (M : ℝ) ^ 2)
  have hcδ : 0 < 1 - δ ^ 2 := sub_pos.mpr (pow_lt_one₀ hδ.le hδ₁ (by decide))
  have hcδ₁ : 1 - δ ^ 2 < 1 := sub_lt_self _ (by positivity)
  have hlarge : 0 < βlarge :=
    div_pos (neg_pos.mpr (Real.log_neg hc hc₁)) (Real.log_pos (by norm_num))
  have hfirst : 0 < βfirst :=
    div_pos (neg_pos.mpr (Real.log_neg hcδ hcδ₁)) (Real.log_pos (by norm_num))
  have hsmall : 0 < βsmall := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hβ : 0 < β := lt_min hlarge (div_pos (lt_min hfirst hsmall) (by positivity))
  have hrep : ∀ᵐ ω ∂μ, HeightRep ω.1 (planeHeight ω) ∧ Even (planeHeight ω 0) := by
    apply ae_of_all
    rintro ⟨ω, g⟩
    refine ⟨heightRep_add_const (normalizedHeight_rep ω) (twoGaugeOffset g), ?_⟩
    change Even (normalizedHeight ω 0 + twoGaugeOffset g)
    rw [normalizedHeight_zero, zero_add]
    cases g <;> simp [twoGaugeOffset]
  have hprob (S : Set Environment) : (π : Measure Environment) S ≤ 1 := by
    simpa only [measure_univ] using (measure_mono (μ := (π : Measure Environment)) (subset_univ S))
  refine ⟨β, hβ, ?_⟩
  intro x r R hr hR hshift k
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
      Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    exact (hprob _).trans (by norm_num)
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have ht : 0 < r / R := div_pos hr0 hR0
  have ht₁ : r / R ≤ 1 := (div_le_one hR0).mpr (by linarith)
  let A (j : ℕ) := {ω : PlaneSpinState | j ≤ continuousSignedK (planeHeight ω) x r R hshift 1 (-1)}
  have finish (hpos : μ (A k) ≤ ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2))) :
      (π : Measure Environment) {ω | k ≤ actualContinuousK ω x r R hshift} ≤
        2 * ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2)) := by
    have hneg : μ {ω | k ≤ continuousSignedK (planeHeight ω) x r R hshift (-1) 1} ≤
        ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2)) := by
      rw [measure_continuousSignedK_swap_of_spinFlip planeGaugeFlip_involutive
        (measurePreserving_planeGaugeFlip_planeSpinLaw π) planeHeight evenSpin_planeGaugeFlip]
      exact hpos
    exact measure_actualContinuousK_quadratic_tail measurable_fst.aemeasurable
      (map_fst_planeSpinLaw π) planeHeight hrep x hshift k β hpos hneg
  by_cases hkM : M ≤ k
  · apply finish
    let d := c ^ ((k : ℝ) ^ 2)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hd : 0 < d := Real.rpow_pos_of_pos hc _
    have hd₁ : d < 1 := Real.rpow_lt_one hc.le hc₁ (by positivity)
    have h := measure_signedK_le_of_doubling μ x hr hR hd hd₁ hshift 1 (-1) k
      (E := univ) MeasurableSet.univ (fun y hy hsh E hE => hquad x y hy hsh k hkM E hE)
    have heq : -Real.log d / Real.log 32 = βlarge * (k : ℝ) ^ 2 := by
      simp only [d, βlarge, Real.log_rpow hc]
      ring
    have hpos : μ (A k) ≤ ENNReal.ofReal ((r / R) ^ (βlarge * (k : ℝ) ^ 2)) := by
      simpa only [A, univ_inter, measure_univ, mul_one, heq] using h
    exact hpos.trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge ht ht₁
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))))
  · have hpow : β * (k : ℝ) ^ 2 ≤ min βfirst βsmall := by
      calc
        _ ≤ β * (M : ℝ) ^ 2 := by
          have hkM' : (k : ℝ) ≤ M := by exact_mod_cast (lt_of_not_ge hkM).le
          gcongr
        _ ≤ min βfirst βsmall :=
          (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    by_cases hlargeR : 32 * r ≤ R
    · apply finish
      have hmono : μ (A k) ≤ μ (A 1) := measure_mono
        (fun _ hω => (show 1 ≤ k by omega).trans hω)
      have hfirstTail : μ (A 1) ≤ ENNReal.ofReal ((r / R) ^ βfirst) := by
        simpa only [A, βfirst, univ_inter, measure_univ, mul_one] using
          measure_one_le_signedK_of_single_circuit_bounds_large_ratio μ x hr hlargeR hδ hδ₁
            (hcircuits x) hshift (E := univ) MeasurableSet.univ
      exact hmono.trans (hfirstTail.trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (hpow.trans (min_le_left _ _)))))
    · have hbase : (1 / 32 : ℝ) ≤ r / R := (le_div_iff₀ hR0).mpr (by linarith)
      have h32 : 1 / 2 = (1 / 32 : ℝ) ^ βsmall := by
        symm
        dsimp only [βsmall]
        rw [Real.rpow_def_of_pos (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_one, zero_sub, neg_mul, mul_comm (Real.log 32),
          div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 32)).ne',
          Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have hlow : 1 / 2 ≤ (r / R) ^ (β * (k : ℝ) ^ 2) := by
        rw [h32]
        exact (Real.rpow_le_rpow (by norm_num) hbase hsmall.le).trans
          (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (hpow.trans (min_le_right _ _)))
      refine (hprob _).trans ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)


private theorem exists_buffered_crossing_tail_of_large_widths
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (W : ℕ) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hcross : ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), W < n →
      ∀ (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (bufferedCrossingEvenFaces v n d)] E →
        (planeSpinLaw H.law : Measure PlaneSpinState)
          (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) ≤
            ENNReal.ofReal q ^ k * (planeSpinLaw H.law : Measure PlaneSpinState) E) :
    ∃ q' : ℝ, 0 < q' ∧ q' < 1 ∧
      ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), 0 < n →
        ∀ (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (bufferedCrossingEvenFaces v n d)] E →
          (planeSpinLaw H.law : Measure PlaneSpinState)
            (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) ≤
              ENNReal.ofReal q' ^ k * (planeSpinLaw H.law : Measure PlaneSpinState) E := by
  let P := planeSpinLaw H.law
  have hP : Tendsto (e8Sequence ∘ id) atTop (𝓝 P) := by
    simpa only [Function.comp_id] using tendsto_e8Sequence_planeSpinLaw H U
  obtain ⟨p, hp, hp₁, hfiniteCross⟩ := exists_exterior_boundedWidth_crossing_tail tendsto_id hP W
  let q' := max p q
  refine ⟨q', hq.trans_le (le_max_right _ _), max_lt_iff.mpr ⟨hp₁, hq₁⟩, ?_⟩
  intro v n d k _ E hE
  by_cases hn : n ≤ W
  · have hE' := annulusExteriorSigma_antitone (crossingEvenFaces_subset_bufferedCrossingEvenFaces v n d) E hE
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE'
    have hf := ENNReal.ofReal_le_ofReal (hfiniteCross v n d 1 k hn B hB)
    rw [ofReal_measureReal, ENNReal.ofReal_mul (pow_nonneg hp.le _),
      ENNReal.ofReal_pow hp.le, ofReal_measureReal] at hf
    refine hf.trans ?_
    gcongr
    exact le_max_left _ _
  · refine (hcross v n d k (lt_of_not_ge hn) E hE).trans ?_
    gcongr
    exact le_max_right _ _

private theorem exists_doubling_circuit_bound_of_large_radii
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hcircuits : ∀ (x : ℝ × ℝ) (a : ℝ), 4 ≤ a → (N : ℝ) < a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
      ∀ (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] E →
        ENNReal.ofReal δ * (planeSpinLaw H.law : Measure PlaneSpinState) E ≤
          (planeSpinLaw H.law : Measure PlaneSpinState) (E ∩ planeAnnularCircuitEvent x a (2 * a) κ)) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' < 1 ∧
      ∀ (x : ℝ × ℝ) (a : ℝ), 4 ≤ a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
        ∀ (E : Set PlaneSpinState),
          MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] E →
          ENNReal.ofReal δ' * (planeSpinLaw H.law : Measure PlaneSpinState) E ≤
            (planeSpinLaw H.law : Measure PlaneSpinState)
              (E ∩ planeAnnularCircuitEvent x a (2 * a) κ) := by
  let P := planeSpinLaw H.law
  have hP : Tendsto (e8Sequence ∘ id) atTop (𝓝 P) := by
    simpa only [Function.comp_id] using tendsto_e8Sequence_planeSpinLaw H U
  let ε := ((32 : ℝ) ^ (4 * N + 3) ^ 2)⁻¹
  let δ' := min δ ε
  refine ⟨δ', lt_min hδ (by dsimp [ε]; positivity), (min_le_left _ _).trans_lt hδ₁, ?_⟩
  intro x a ha κ hκ E hE
  by_cases haN : a ≤ N
  · exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _).trans
      (measure_planeAnnularCircuitEvent_lower_of_bounded_radius tendsto_id hP x ha N haN κ hκ hE)
  · exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _).trans
      (hcircuits x a ha (lt_of_not_ge haN) κ hκ E hE)

/-- Both conclusions of the manuscript crossing and arm proposition
follow from the exterior rectangle and single-circuit estimates above
fixed cutoffs. Finite energy supplies the two bounded ranges. -/
theorem exists_rectangularLimit_crossing_and_arm_tails_of_large_scale_estimates
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (W N : ℕ) {q δ : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hcross : ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), W < n →
      ∀ (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (bufferedCrossingEvenFaces v n d)] E →
        (planeSpinLaw H.law : Measure PlaneSpinState)
            (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) ≤
          ENNReal.ofReal q ^ k * (planeSpinLaw H.law : Measure PlaneSpinState) E)
    (hcircuits : ∀ (x : ℝ × ℝ) (a : ℝ), 4 ≤ a → (N : ℝ) < a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
      ∀ (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] E →
        ENNReal.ofReal δ * (planeSpinLaw H.law : Measure PlaneSpinState) E ≤
          (planeSpinLaw H.law : Measure PlaneSpinState) (E ∩ planeAnnularCircuitEvent x a (2 * a) κ)) :
    ∃ q' β : ℝ, 0 < q' ∧ q' < 1 ∧ 0 < β ∧
      (∀ (d : Fin 4) (a b w ℓ : ℝ), 1 ≤ w → ℓ ≤ 48 * w → ∀ k : ℕ,
        (H.law : Measure Environment) {ω | 2 * k ≤
          realOrderedCrossingCount (normalizedHeight ω) d a b w ℓ} ≤ 2 * ENNReal.ofReal q' ^ k) ∧
      (∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R → ∀ (hshift : r + 1 ≤ R - 1) (k : ℕ),
        (H.law : Measure Environment) {ω | k ≤ actualContinuousK ω x r R hshift} ≤
          2 * ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2))) := by
  obtain ⟨q', hq', hq'₁, hcross'⟩ :=
    exists_buffered_crossing_tail_of_large_widths H U W hq hq₁ hcross
  obtain ⟨δ', hδ', hδ'₁, hcirc'⟩ := exists_doubling_circuit_bound_of_large_radii H U N hδ hδ₁ hcircuits
  obtain ⟨β, hβ, ht⟩ := exists_actualContinuousK_quadratic_tail_of_crossings_and_single_circuits
    H.law hq' hq'₁ hδ' hδ'₁ hcross' hcirc'
  exact ⟨q', β, hq', hq'₁, hβ, fun d a b w ℓ hw hℓ k =>
    measure_realOrderedCrossingCount_le_of_buffered_crossing_tail H.law hcross' d hw hℓ k, ht⟩


/-- The conditional quadratic tail on the plane spin law follows from the
large-width buffered crossings and the large-radius thin-annulus circuits.
Finite energy supplies both bounded ranges. -/
theorem exists_rectangularLimit_conditional_quadratic_tail_of_thin_circuits
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (W N : ℕ) {q δ : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hcross : ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), W < n →
      ∀ (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (bufferedCrossingEvenFaces v n d)] E →
        (planeSpinLaw H.law : Measure PlaneSpinState)
          (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) ≤
            ENNReal.ofReal q ^ k * (planeSpinLaw H.law : Measure PlaneSpinState) E)
    (hcircuits : ∀ (x : ℝ × ℝ) (a : ℝ), (N : ℝ) < a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
      ∀ (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (5 / 4 * a))] E →
        ENNReal.ofReal δ * (planeSpinLaw H.law : Measure PlaneSpinState) E ≤
          (planeSpinLaw H.law : Measure PlaneSpinState)
            (E ∩ planeAnnularCircuitEvent x a (5 / 4 * a) κ)) :
    ∃ β : ℝ, 0 < β ∧
      ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
        ∀ (hshift : r + 1 ≤ R - 1) (k : ℕ) (E : Set PlaneSpinState),
          MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E →
          (planeSpinLaw H.law : Measure PlaneSpinState)
            (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r R hshift 1 (-1)}) ≤
            ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2)) * (planeSpinLaw H.law : Measure PlaneSpinState) E := by
  let P := planeSpinLaw H.law
  let μ : Measure PlaneSpinState := P
  let M := max N 16
  have hP : Tendsto (e8Sequence ∘ id) atTop (𝓝 P) := by
    simpa only [Function.comp_id] using tendsto_e8Sequence_planeSpinLaw H U
  obtain ⟨q', hq', hq'₁, hcross'⟩ :=
    exists_buffered_crossing_tail_of_large_widths H U W hq hq₁ hcross
  obtain ⟨p, hp, hp₁, hfinite⟩ := exists_exterior_boundedRadius_signedK_tail tendsto_id hP M
  let ρ := max p (1 - δ ^ 2)
  have hρ : 0 < ρ := hp.trans_le (le_max_left _ _)
  have hρ₁ : ρ < 1 := max_lt_iff.mpr ⟨hp₁, sub_lt_self _ (sq_pos_of_pos hδ)⟩
  have hone (x : ℝ × ℝ) (r : ℝ) (hr : 4 ≤ r) (hshift : r + 1 ≤ 2 * r - 1)
      (E : Set PlaneSpinState)
      (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E) :
      μ (E ∩ {ω | 1 ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift 1 (-1)}) ≤
        ENNReal.ofReal ρ * μ E := by
    by_cases hrM : r ≤ M
    · have h := hfinite x r hr hrM hshift 1 E hE
      rw [pow_one] at h
      exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left p (1 - δ ^ 2))) _)
    · have hNr : (N : ℝ) < r :=
        (show (N : ℝ) ≤ M by exact_mod_cast le_max_left N 16).trans_lt (lt_of_not_ge hrM)
      have hr16 : (16 : ℝ) ≤ r :=
        (show (16 : ℝ) ≤ M by exact_mod_cast le_max_right N 16).trans (le_of_not_ge hrM)
      exact (measure_one_le_signedK_of_thin_circuit_bounds μ x hr16 hδ hδ₁
        (fun a ha => hcircuits x a (hNr.trans_le ha)) hshift hE).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right p (1 - δ ^ 2))) _)
  obtain ⟨c, hc, hc₁, hgeom⟩ :=
    exists_doubling_geometric_tail_of_crossings_and_threshold_one μ 1 (-1) hq' hq'₁ hρ hρ₁ hcross' hone
  exact exists_continuousSignedK_quadratic_tail_of_doubling μ 1 (-1) hc hc₁ hgeom

/-- The two bounds on the unpinned law follow from the buffered rectangle
estimate at large widths and the exterior-conditional estimate for single
circuits on doubled annuli. Finite energy covers the bounded scales. -/
theorem exists_rectangularLimit_unpinned_tails_of_doubling_circuits
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (W N : ℕ) {q δ : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hcross : ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), W < n →
      ∀ (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (bufferedCrossingEvenFaces v n d)] E →
        (planeSpinLaw H.law : Measure PlaneSpinState)
          (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) ≤
            ENNReal.ofReal q ^ k * (planeSpinLaw H.law : Measure PlaneSpinState) E)
    (hcircuits : ∀ (x : ℝ × ℝ) (a : ℝ), 4 ≤ a → (N : ℝ) < a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
      ∀ (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] E →
        ENNReal.ofReal δ * (planeSpinLaw H.law : Measure PlaneSpinState) E ≤
          (planeSpinLaw H.law : Measure PlaneSpinState) (E ∩ planeAnnularCircuitEvent x a (2 * a) κ)) :
    ∃ p β : ℝ, p ∈ Ioo (0 : ℝ) 1 ∧ 0 < β ∧
      (∀ (d : Fin 4) (a b w ℓ : ℝ), 2 ≤ w → w ≤ ℓ → ℓ ≤ 48 * w → ∀ k : ℕ,
        (planeSpinLaw H.law : Measure PlaneSpinState)
          {ω | 2 * k ≤ realOrderedCrossingCount (planeHeight ω) d a b w ℓ} ≤
            ENNReal.ofReal ((1 - p ^ (ℓ / w)) ^ k)) ∧
      ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
        ∀ (hshift : r + 1 ≤ R - 1) (k : ℕ) (E : Set PlaneSpinState),
          MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E →
          (planeSpinLaw H.law : Measure PlaneSpinState)
            (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r R hshift 1 (-1)}) ≤
            ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2)) * (planeSpinLaw H.law : Measure PlaneSpinState) E := by
  let μ : Measure PlaneSpinState := planeSpinLaw H.law
  obtain ⟨δ', hδ', hδ'₁, hcirc'⟩ := exists_doubling_circuit_bound_of_large_radii H U N hδ hδ₁ hcircuits
  have hcircuitsReal (x : ℝ × ℝ) (a : ℝ) (ha : 4 ≤ a) (κ : ℤ) (hκ : κ = 1 ∨ κ = -1)
      (E : Set PlaneSpinState) (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] E) :
      δ' * μ.real E ≤ μ.real (E ∩ planeAnnularCircuitEvent x a (2 * a) κ) := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) (hcirc' x a ha κ hκ E hE)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ'.le, measureReal_def] using h
  have hthin (x : ℝ × ℝ) (a : ℝ) (ha : (128 : ℝ) < a) (κ : ℤ) (hκ : κ = 1 ∨ κ = -1)
      (E : Set PlaneSpinState) (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (5 / 4 * a))] E) :
      ENNReal.ofReal (δ' ^ (260 : ℕ)) * μ E ≤ μ (E ∩ planeAnnularCircuitEvent x a (5 / 4 * a) κ) := by
    have h := measure_planeAnnularCircuitEvent_lower_of_doubling H U hδ' hδ'₁.le
      hcircuitsReal x ha.le κ hκ hE
    have h' := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_mul (pow_nonneg hδ'.le _), ofReal_measureReal, ofReal_measureReal] at h'
  obtain ⟨β, hβ, harm⟩ := exists_rectangularLimit_conditional_quadratic_tail_of_thin_circuits H U W 128 hq hq₁
    (pow_pos hδ' 260) (pow_lt_one₀ hδ'.le hδ'₁ (by decide : 260 ≠ 0)) hcross hthin
  obtain ⟨q', hq', hq'₁, hcross'⟩ := exists_buffered_crossing_tail_of_large_widths H U W hq hq₁ hcross
  obtain ⟨p, hp, hpCross⟩ := exists_unpinned_real_crossing_tail_of_buffered_bound H.law hq' hq'₁ hcross'
  exact ⟨p, β, hp, hβ, hpCross, harm⟩

/-- The DCKMO height estimate supplies the single-circuit input of the
unpinned tails. The large-width buffered rectangle estimate remains an input. -/
theorem exists_rectangularLimit_unpinned_tails_of_dckmo
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hDCKMO : RaySpinka.DCKMOBoundaryPushing.GeneratedApplication.DCKMOGeneratedDomainCircuitInput)
    (W : ℕ) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hcross : ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), W < n →
      ∀ (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (bufferedCrossingEvenFaces v n d)] E →
        (planeSpinLaw H.law : Measure PlaneSpinState)
          (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) ≤
            ENNReal.ofReal q ^ k * (planeSpinLaw H.law : Measure PlaneSpinState) E) :
    ∃ p β : ℝ, p ∈ Ioo (0 : ℝ) 1 ∧ 0 < β ∧
      (∀ (d : Fin 4) (a b w ℓ : ℝ), 2 ≤ w → w ≤ ℓ → ℓ ≤ 48 * w → ∀ k : ℕ,
        (planeSpinLaw H.law : Measure PlaneSpinState)
          {ω | 2 * k ≤ realOrderedCrossingCount (planeHeight ω) d a b w ℓ} ≤
            ENNReal.ofReal ((1 - p ^ (ℓ / w)) ^ k)) ∧
      ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
        ∀ (hshift : r + 1 ≤ R - 1) (k : ℕ) (E : Set PlaneSpinState),
          MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E →
          (planeSpinLaw H.law : Measure PlaneSpinState)
            (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r R hshift 1 (-1)}) ≤
            ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2)) * (planeSpinLaw H.law : Measure PlaneSpinState) E := by
  obtain ⟨N, δ, hδ, hcircuits⟩ := exists_measure_planeAnnularCircuitEvent_lower_of_dckmo H U hDCKMO
  exact exists_rectangularLimit_unpinned_tails_of_doubling_circuits H U W N hq hq₁ hδ.1 hδ.2 hcross hcircuits

/-- DKKLM, arXiv:2603.06268v1, Lemma 19.1 for the square-ice rectangles of
aspect ratio `48` and full width at least two. -/
abbrev ConditionalRectangleCrossingBound (π : ProbabilityMeasure Environment) (p : ℝ) : Prop :=
  ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), 2 ≤ n →
    ∀ (E : Set PlaneSpinState), MeasurableSet[rectangleExteriorSigma planeHeight v n d] E →
      let μ : Measure PlaneSpinState := planeSpinLaw π
      0 < μ E →
        μ (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) / μ E ≤
          ENNReal.ofReal (rectangleRate p ^ k)

/-- Using DKKLM, arXiv:2603.06268v1, Lemma 19.1 for the aspect-ratio
`48` rectangles of full width at least two, and the cited DCKMO height
estimate, we obtain both unpinned tails. -/
theorem exists_rectangularLimit_unpinned_tails_of_dckmo_and_dkklm_crossings
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hDCKMO : RaySpinka.DCKMOBoundaryPushing.GeneratedApplication.DCKMOGeneratedDomainCircuitInput)
    {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (hcross : ConditionalRectangleCrossingBound H.law p₀) :
    ∃ p β : ℝ, p ∈ Ioo (0 : ℝ) 1 ∧ 0 < β ∧
      (∀ (d : Fin 4) (a b w ℓ : ℝ), 2 ≤ w → w ≤ ℓ → ℓ ≤ 48 * w → ∀ k : ℕ,
        (planeSpinLaw H.law : Measure PlaneSpinState)
          {ω | 2 * k ≤ realOrderedCrossingCount (planeHeight ω) d a b w ℓ} ≤
            ENNReal.ofReal ((1 - p ^ (ℓ / w)) ^ k)) ∧
      ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
        ∀ (hshift : r + 1 ≤ R - 1) (k : ℕ) (E : Set PlaneSpinState),
          MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E →
          (planeSpinLaw H.law : Measure PlaneSpinState)
            (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r R hshift 1 (-1)}) ≤
            ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2)) * (planeSpinLaw H.law : Measure PlaneSpinState) E := by
  have hp : 0 < rectangleRate p₀ := rectangleRate_pos hp₀.1 hp₀.2
  refine exists_rectangularLimit_unpinned_tails_of_dckmo H U hDCKMO 1
    hp (rectangleRate_lt_one hp₀.1) ?_
  intro v n d k hn E hE
  let μ : Measure PlaneSpinState := planeSpinLaw H.law
  change μ (E ∩ _) ≤ ENNReal.ofReal (rectangleRate p₀) ^ k * μ E
  by_cases hzero : μ E = 0
  · rw [hzero, mul_zero]
    exact (measure_mono inter_subset_left).trans_eq hzero
  · have hsource := hcross v n d k (by omega) E
      (bufferedCrossingExterior_le_rectangleExterior v n d E hE) (pos_iff_ne_zero.mpr hzero)
    have h := (ENNReal.div_le_iff hzero (measure_ne_top μ E)).mp hsource
    simpa only [ENNReal.ofReal_pow hp.le] using h

/-- The DCKMO height estimate and finite energy give one exterior-conditional
lower bound for both signs at every inner radius at least four. -/
theorem exists_rectangularLimit_circuit_bound_of_dckmo
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hDCKMO : RaySpinka.DCKMOBoundaryPushing.GeneratedApplication.DCKMOGeneratedDomainCircuitInput) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
        ∀ E : Set PlaneSpinState, MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
          let μ : Measure PlaneSpinState := planeSpinLaw H.law
          ENNReal.ofReal δ * μ E ≤ μ (E ∩ planeAnnularCircuitEvent x r (2 * r) κ) := by
  obtain ⟨N, δ, hδ, hcircuits⟩ := exists_measure_planeAnnularCircuitEvent_lower_of_dckmo H U hDCKMO
  exact exists_doubling_circuit_bound_of_large_radii H U N hδ.1 hδ.2 hcircuits

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
