import SquareIce.DKKLM.Crossings.DoublingAnnulusRectangles
import SquareIce.DKKLM.Annulus.QuadraticTail
import SquareIce.DKKLM.Plane.BoundedWidthCrossing

set_option autoImplicit false
set_option warningAsError true

/-!
# From rectangle crossing estimates to the annular estimate

We use the four rectangles in a doubled annulus to obtain the large
threshold estimate from DKKLM, arXiv:2603.06268v1, (340). Together with the
estimate at threshold one this yields the local geometric bound required by
the quadratic tail argument.
-/

open scoped ENNReal BigOperators Topology
open Filter MeasureTheory Set
open SquareIce InfiniteVolume OrderedRectangleCrossings DoublingAnnulus
open SquareIce.UnpinnedDKKLM.FullPlaneConditional

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

/-- The even faces at distance at most one crossing width from the
closed rectangle. Conditioning outside this set allows the buffer in
DKKLM Lemma 19.1. -/
noncomputable def bufferedCrossingEvenFaces (X : Lattice) (n : ℕ) (d : Fin 4) : Finset Lattice := by
  classical
  exact (armObservationFaces (Pick.toReal X) (25 * (n : ℝ))).filter fun z =>
    EvenFace z ∧ ∃ p ∈ crossingRectangle X n d, dist (Pick.toReal z) p ≤ (n : ℝ)

theorem mem_bufferedCrossingEvenFaces {X z : Lattice} {n : ℕ} {d : Fin 4} :
    z ∈ bufferedCrossingEvenFaces X n d ↔
      EvenFace z ∧ ∃ p ∈ crossingRectangle X n d, dist (Pick.toReal z) p ≤ (n : ℝ) := by
  classical
  rw [bufferedCrossingEvenFaces, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨p, hp, hz⟩ := h.2
  have hd := abs_coordinate_sub_le_of_mem_crossingRectangle hp
  have hdist : dist p (Pick.toReal X) ≤ 24 * (n : ℝ) := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    exact hd
  apply mem_armObservationFaces
  rw [squareDistance_eq_dist]
  change dist (Pick.toReal z) (Pick.toReal X) ≤ 25 * (n : ℝ) + 1
  linarith [dist_triangle (Pick.toReal z) p (Pick.toReal X)]

theorem crossingEvenFaces_subset_bufferedCrossingEvenFaces (X : Lattice) (n : ℕ) (d : Fin 4) :
    crossingEvenFaces X n d ⊆ bufferedCrossingEvenFaces X n d := by
  intro z hz
  obtain ⟨he, hzR⟩ := mem_crossingEvenFaces.mp hz
  exact mem_bufferedCrossingEvenFaces.mpr ⟨he, Pick.toReal z, hzR, by simp⟩

/-- The exterior of the wider buffer can be read from the even spins
at distance at least `n / 5` from the rectangle. -/
theorem bufferedCrossingExterior_le_rectangleExterior (x : Lattice) (n : ℕ) (d : Fin 4) :
    annulusExteriorSigma (bufferedCrossingEvenFaces x n d) ≤
      rectangleExteriorSigma planeHeight x n d := by
  have hne : (crossingRectangle x n d).Nonempty := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    fin_cases d <;>
      simp only [crossingRectangle, crossingRectangleE, translatedRectangle, nonempty_Icc,
        Prod.le_def, Prod.fst_add, Prod.snd_add] <;>
      constructor <;> linarith
  let S := bufferedCrossingEvenFaces x n d
  let I := {z : Lattice // EvenFace z ∧ z ∉ S}
  have hout (z : I) : z.1 ∈ rectangleExteriorSupport x n d := by
    refine ⟨z.2.1, (Metric.le_infDist hne).mpr ?_⟩
    intro p hp
    have hdist : (n : ℝ) < dist (Pick.toReal z.1) p := by
      refine lt_of_not_ge fun h => z.2.2 ?_
      exact mem_bufferedCrossingEvenFaces.mpr ⟨z.2.1, p, hp, h⟩
    exact (div_le_self (Nat.cast_nonneg n) (by norm_num : (1 : ℝ) ≤ 5)).trans hdist.le
  let readSpin (g : Lattice → ℤ) (z : I) : Bool := decide (g z.1 = 1)
  have hread : Measurable readSpin := measurable_pi_lambda _ fun z =>
    (Measurable.of_discrete : Measurable (fun a : ℤ => decide (a = 1))).comp
      (measurable_pi_apply z.1)
  have hfactor : exteriorEvenSpinField S = readSpin ∘ rectangleExteriorSpinField planeHeight x n d := by
    funext s z
    simp only [Function.comp_apply, readSpin, rectangleExteriorSpinField, maskedEvenSpin,
      if_pos (hout z), exteriorEvenSpinField, planeSpin]
  change MeasurableSpace.comap (exteriorEvenSpinField S) _ ≤
    MeasurableSpace.comap (rectangleExteriorSpinField planeHeight x n d) _
  rw [hfactor, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hread.comap_le

/-- The rectangle and its exterior buffer lie in the outer annular square. -/
theorem bufferedCrossingEvenFaces_subset_annulusEvenFaces
    (x : ℝ × ℝ) {r : ℝ} (hr : 100 ≤ r) (j : Fin 4) :
    bufferedCrossingEvenFaces (rectangleCentre x r j) (rectangleWidth r) (direction j) ⊆
      annulusEvenFaces x 0 (2 * r) := by
  intro z hz
  obtain ⟨he, p, hp, hz⟩ := mem_bufferedCrossingEvenFaces.mp hz
  exact (mem_annulusEvenFaces x 0 (2 * r) z).mpr
    ⟨he, dist_nonneg, dist_le_of_within_crossingRectangle_margin x hr j hp hz⟩

/-- The unbuffered rectangle support is contained in the outer annular square. -/
theorem crossingEvenFaces_subset_annulusEvenFaces
    (x : ℝ × ℝ) {r : ℝ} (hr : 100 ≤ r) (j : Fin 4) :
    crossingEvenFaces (rectangleCentre x r j) (rectangleWidth r) (direction j) ⊆
      annulusEvenFaces x 0 (2 * r) := by
  intro z hz
  obtain ⟨he, hz⟩ := mem_crossingEvenFaces.mp hz
  exact (mem_annulusEvenFaces x 0 (2 * r) z).mpr
    ⟨he, dist_nonneg, dist_le_of_mem_crossingRectangle x hr j hz⟩

/-- The large annular threshold is bounded by the sum of the four
rectangle crossing masses, tested against the same event. -/
theorem measure_large_signedK_le_sum_crossing_masses
    (μ : Measure PlaneSpinState) (x : ℝ × ℝ) {r : ℝ} (hr : 100 ≤ r)
    (hshift : r + 1 ≤ 2 * r - 1) (s t : ℤ) (k : ℕ) (E : Set PlaneSpinState) :
    μ (E ∩ {ω | 8 * (k + 1) ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) ≤
      ∑ j : Fin 4, μ (E ∩ {ω | HasOrderedCrossings (planeHeight ω)
        (rectangleCentre x r j) (rectangleWidth r) (direction j) 1 (2 * k)}) := by
  let A (j : Fin 4) := E ∩ {ω : PlaneSpinState | HasOrderedCrossings (planeHeight ω)
    (rectangleCentre x r j) (rectangleWidth r) (direction j) 1 (2 * k)}
  have hsub : E ∩ {ω | 8 * (k + 1) ≤ continuousSignedK
      (planeHeight ω) x r (2 * r) hshift s t} ⊆ ⋃ j : Fin 4, A j := by
    rintro ω ⟨hω, hK⟩
    obtain ⟨j, hj⟩ := exists_rectangularCrossings_of_continuousSignedK
      (planeHeight ω) x hr hshift s t k hK
    exact mem_iUnion.mpr ⟨j, hω, hj⟩
  exact (measure_mono hsub).trans (measure_iUnion_fintype_le μ A)

/-- Applying the crossing tail under the exterior observation of the
doubled annulus gives the large threshold bound. -/
theorem measure_large_signedK_le_of_crossing_tail (μ : Measure PlaneSpinState)
    {q : ℝ≥0∞}
    (hcross : ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), 0 < n →
      ∀ (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (bufferedCrossingEvenFaces v n d)] E →
        μ (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) ≤ q ^ k * μ E)
    (x : ℝ × ℝ) {r : ℝ} (hr : 100 ≤ r) (hshift : r + 1 ≤ 2 * r - 1)
    (s t : ℤ) (k : ℕ) {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E) :
    μ (E ∩ {ω | 8 * (k + 1) ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) ≤
      4 * q ^ k * μ E := by
  apply (measure_large_signedK_le_sum_crossing_masses μ x hr hshift s t k E).trans
  calc
    _ ≤ ∑ _j : Fin 4, q ^ k * μ E := Finset.sum_le_sum fun j _ =>
      hcross _ _ _ k (rectangleWidth_pos hr) E
        (annulusExteriorSigma_antitone (bufferedCrossingEvenFaces_subset_annulusEvenFaces x hr j) E hE)
    _ = 4 * q ^ k * μ E := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
        mul_assoc]

private theorem exists_uniform_threshold {a : ℝ≥0∞} (ha : a < 1) :
    ∃ M : ℕ, 1625 ≤ M ∧ 4 * a ^ M ≤ 1 := by
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ha
  have hε : 0 < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨M, hM, hlt⟩ := ((eventually_ge_atTop (1625 : ℕ)).and
    (hlim.eventually (gt_mem_nhds hε))).exists
  have hmul : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) = 1 := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  exact ⟨M, hM, (mul_le_mul_right hlt.le 4).trans_eq hmul⟩

/-- The buffered crossing estimate gives the geometric bound at every
sufficiently large threshold. With bounded radius we use the capacity
bound on the number of arms. -/
theorem exists_doubling_geometric_tail_above_of_crossings
    (μ : Measure PlaneSpinState) (s t : ℤ) {q : ℝ}
    (hq : 0 < q) (hq₁ : q < 1)
    (hcross : ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), 0 < n →
      ∀ (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (bufferedCrossingEvenFaces v n d)] E →
        μ (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) ≤
          ENNReal.ofReal q ^ k * μ E) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ M : ℕ, 1625 ≤ M ∧
      ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → ∀ (hshift : r + 1 ≤ 2 * r - 1)
        (k : ℕ), M ≤ k → ∀ (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
        μ (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) ≤
          ENNReal.ofReal c ^ k * μ E := by
  let a := q ^ (1 / 32 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hq _
  have ha₁ : a < 1 := Real.rpow_lt_one hq.le hq₁ (by norm_num)
  have hroot : a ^ (32 : ℕ) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    norm_num
  let B := ENNReal.ofReal a
  have hB : B < 1 := ENNReal.ofReal_lt_one.mpr ha₁
  have hqB : ENNReal.ofReal q = B ^ (32 : ℕ) := by
    rw [← hroot, ENNReal.ofReal_pow ha.le]
  obtain ⟨M, hM, hsmall⟩ := exists_uniform_threshold hB
  refine ⟨a, ha, ha₁, M, hM, ?_⟩
  intro x r hr hshift k hlarge E hE
  let A (k : ℕ) := E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}
  have hmono : Antitone (fun k => μ (A k)) :=
    fun _ _ hjk => measure_mono (fun _ h => ⟨h.1, hjk.trans h.2⟩)
  change μ (A k) ≤ _
  by_cases hr' : 100 ≤ r
  · let j := k / 8 - 1
    have hj : 8 * (j + 1) ≤ k := by dsimp only [j]; omega
    have hj' : k ≤ 16 * j := by dsimp only [j]; omega
    have hbpow : B ^ (16 * j) ≤ B ^ k := pow_le_pow_right_of_le_one' hB.le hj'
    have hfour : 4 * B ^ k ≤ 1 := by
      exact (mul_le_mul_right (pow_le_pow_right_of_le_one' hB.le hlarge) 4).trans hsmall
    have hprod : 32 * j = 16 * j + 16 * j := by omega
    calc
      μ (A k) ≤ μ (A (8 * (j + 1))) := hmono hj
      _ ≤ 4 * ENNReal.ofReal q ^ j * μ E :=
        measure_large_signedK_le_of_crossing_tail μ hcross x hr' hshift s t j hE
      _ = (4 * B ^ (16 * j) * B ^ (16 * j)) * μ E := by
        rw [hqB, ← pow_mul, hprod, pow_add, mul_assoc (4 : ℝ≥0∞) (B ^ (16 * j)) (B ^ (16 * j))]
      _ ≤ (4 * B ^ k * B ^ k) * μ E := by gcongr
      _ ≤ (1 * B ^ k) * μ E := by gcongr
      _ = ENNReal.ofReal a ^ k * μ E := by rw [one_mul]
  · have hEmpty : A k = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr (fun ω h => ?_)
      have hK : (k : ℝ) ≤ (continuousSignedK (planeHeight ω) x r (2 * r) hshift s t : ℝ) :=
        by exact_mod_cast h.2
      have hkBig : (1625 : ℝ) ≤ k := by exact_mod_cast hM.trans hlarge
      have hcap := continuousSignedK_le (planeHeight ω) x (by linarith : 0 ≤ r) hshift s t
      linarith
    rw [hEmpty, measure_empty]
    exact zero_le

/-- The uniform crossing tail and the threshold-one estimate give the
geometric tail at every threshold on doubled annuli. For radii below 100,
we use the deterministic bound on the number of possible arms. -/
theorem exists_doubling_geometric_tail_of_crossings_and_threshold_one
    (μ : Measure PlaneSpinState) (s t : ℤ) {q ρ : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hcross : ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), 0 < n →
      ∀ (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (bufferedCrossingEvenFaces v n d)] E →
        μ (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) ≤
          ENNReal.ofReal q ^ k * μ E)
    (hone : ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → ∀ (hshift : r + 1 ≤ 2 * r - 1)
      (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
      μ (E ∩ {ω | 1 ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) ≤
        ENNReal.ofReal ρ * μ E) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → ∀ (hshift : r + 1 ≤ 2 * r - 1)
        (k : ℕ) (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
        μ (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) ≤
          ENNReal.ofReal c ^ k * μ E := by
  obtain ⟨a, ha, ha₁, M, hM, habove⟩ :=
    exists_doubling_geometric_tail_above_of_crossings μ s t hq hq₁ hcross
  let u := ρ ^ (1 / (M : ℝ))
  have hMreal : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hu : 0 < u := Real.rpow_pos_of_pos hρ _
  have hu₁ : u < 1 := Real.rpow_lt_one hρ.le hρ₁ (by positivity)
  have huM : u ^ M = ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le,
      one_div_mul_cancel hMreal.ne', Real.rpow_one]
  let c := max a u
  refine ⟨c, ha.trans_le (le_max_left _ _), max_lt_iff.mpr ⟨ha₁, hu₁⟩, ?_⟩
  intro x r hr hshift k E hE
  let A (k : ℕ) := E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}
  have hmono : Antitone (fun k => μ (A k)) :=
    fun _ _ hjk => measure_mono (fun _ h => ⟨h.1, hjk.trans h.2⟩)
  change μ (A k) ≤ _
  by_cases hk : k = 0
  · subst k
    simpa only [pow_zero, one_mul] using measure_mono (μ := μ) (s := A 0) inter_subset_left
  by_cases hlarge : M ≤ k
  · refine (habove x r hr hshift k hlarge E hE).trans ?_
    gcongr
    exact le_max_left _ _
  · have hle : ENNReal.ofReal u ^ M ≤ ENNReal.ofReal u ^ k :=
      pow_le_pow_right_of_le_one' (ENNReal.ofReal_lt_one.mpr hu₁).le (by omega)
    calc
      μ (A k) ≤ μ (A 1) := hmono (Nat.pos_of_ne_zero hk)
      _ ≤ ENNReal.ofReal ρ * μ E := hone x r hr hshift E hE
      _ = ENNReal.ofReal u ^ M * μ E := by rw [← huM, ENNReal.ofReal_pow hu.le]
      _ ≤ ENNReal.ofReal u ^ k * μ E := by gcongr
      _ ≤ ENNReal.ofReal c ^ k * μ E := by
        gcongr
        exact le_max_right _ _

open UnpinnedDKKLM Client

/-- A uniform buffered lattice tail implies the log-linear bound on
the unpinned spin law, for the same initial sign and with prefactor one. -/
theorem exists_unpinned_real_crossing_tail_of_buffered_bound
    (π : ProbabilityMeasure Environment) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hcross : ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), 0 < n →
      ∀ (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (bufferedCrossingEvenFaces v n d)] E →
        (planeSpinLaw π : Measure PlaneSpinState)
          (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) ≤
            ENNReal.ofReal q ^ k * (planeSpinLaw π : Measure PlaneSpinState) E) :
    ∃ p ∈ Ioo (0 : ℝ) 1, ∀ (d : Fin 4) (a b w ℓ : ℝ),
      2 ≤ w → w ≤ ℓ → ℓ ≤ 48 * w → ∀ k : ℕ,
        (planeSpinLaw π : Measure PlaneSpinState)
          {ω | 2 * k ≤ realOrderedCrossingCount (planeHeight ω) d a b w ℓ} ≤
            ENNReal.ofReal ((1 - p ^ (ℓ / w)) ^ k) := by
  let p := 1 - q
  have hp : 0 < p := sub_pos.mpr hq₁
  have hp₁ : p < 1 := sub_lt_self _ hq
  refine ⟨p, ⟨hp, hp₁⟩, ?_⟩
  intro d a b w ℓ hw hwℓ hℓ k
  let v := rectangleComparisonCenter d a b w
  let n := ⌊w⌋₊
  have hn : 0 < n := Nat.succ_le_iff.mp (by
    simpa only [Nat.floor_one] using Nat.floor_mono (show 1 ≤ w by linarith) : 1 ≤ n)
  have hpρ : p ^ (ℓ / w) ≤ p := by
    have hρ : 1 ≤ ℓ / w := (one_le_div (by linarith)).mpr hwℓ
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hp₁.le hρ
  have hq' : q ≤ 1 - p ^ (ℓ / w) := by dsimp [p] at hpρ ⊢; linarith
  calc
    _ ≤ (planeSpinLaw π : Measure PlaneSpinState)
        {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)} := by
      apply measure_mono
      intro ω hω
      exact hasOrderedCrossings_of_realRectangle (by linarith) hℓ
        ((le_realOrderedCrossingCount_iff (planeHeight ω) d (by linarith) hℓ k).mp hω)
    _ ≤ ENNReal.ofReal q ^ k := by
      simpa only [univ_inter, measure_univ, mul_one] using hcross v n d k hn univ MeasurableSet.univ
    _ ≤ ENNReal.ofReal ((1 - p ^ (ℓ / w)) ^ k) := by
      rw [← ENNReal.ofReal_pow hq.le]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hq.le hq' _)

/-- Using the event with zero gauge, which retains half the arrow mass,
we transfer the buffered lattice estimate to the anchored height. -/
theorem measure_realOrderedCrossingCount_le_of_buffered_crossing_tail
    (π : ProbabilityMeasure Environment) {q : ℝ}
    (hcross : ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), 0 < n →
      ∀ (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (bufferedCrossingEvenFaces v n d)] E →
        (planeSpinLaw π : Measure PlaneSpinState)
            (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) ≤
          ENNReal.ofReal q ^ k * (planeSpinLaw π : Measure PlaneSpinState) E)
    (d : Fin 4) {a b w ℓ : ℝ} (hw : 1 ≤ w) (hℓ : ℓ ≤ 48 * w) (k : ℕ) :
    (π : Measure Environment) {ω | 2 * k ≤ realOrderedCrossingCount (normalizedHeight ω) d a b w ℓ} ≤
      2 * ENNReal.ofReal q ^ k := by
  let n := ⌊w⌋₊
  let v := rectangleComparisonCenter d a b w
  have hn : 0 < n := Nat.succ_le_iff.mp (by
    simpa only [Nat.floor_one] using Nat.floor_mono hw : 1 ≤ n)
  let C := {ω : PlaneSpinState | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}
  have hpos : (planeSpinLaw π : Measure PlaneSpinState) C ≤ ENNReal.ofReal q ^ k := by
    simpa only [C, univ_inter, measure_univ, mul_one] using hcross v n d k hn univ MeasurableSet.univ
  refine (measure_le_two_mul_planeSpinLaw π (B := C) ?_).trans (mul_le_mul_right hpos 2)
  intro ω hω
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have h := (le_realOrderedCrossingCount_iff (normalizedHeight ω) d hw₀ hℓ k).mp hω
  change HasOrderedCrossings (planeHeight (ω, false)) v n d 1 (2 * k)
  have hh : planeHeight (ω, false) = normalizedHeight ω := by
    funext z
    simp [planeHeight]
  rw [hh]
  exact hasOrderedCrossings_of_realRectangle hw₀ hℓ h

/-- Reduction of the quadratic estimate on the arrow law to a uniform
crossing tail and a uniformly positive chance of a zero count on each
doubled annulus. -/
theorem exists_actualContinuousK_quadratic_tail_of_crossings_and_threshold_one
    (π : ProbabilityMeasure Environment) {q ρ : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hcross : ∀ (v : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ), 0 < n →
      ∀ (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (bufferedCrossingEvenFaces v n d)] E →
        (planeSpinLaw π : Measure PlaneSpinState)
            (E ∩ {ω | HasOrderedCrossings (planeHeight ω) v n d 1 (2 * k)}) ≤
          ENNReal.ofReal q ^ k * (planeSpinLaw π : Measure PlaneSpinState) E)
    (hone : ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → ∀ (hshift : r + 1 ≤ 2 * r - 1)
      (E : Set PlaneSpinState), MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
      (planeSpinLaw π : Measure PlaneSpinState)
          (E ∩ {ω | 1 ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift 1 (-1)}) ≤
        ENNReal.ofReal ρ * (planeSpinLaw π : Measure PlaneSpinState) E) :
    ∃ β : ℝ, 0 < β ∧
      ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R → ∀ (hshift : r + 1 ≤ R - 1)
        (k : ℕ), (π : Measure Environment) {ω | k ≤ actualContinuousK ω x r R hshift} ≤
          2 * ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2)) := by
  obtain ⟨c, hc, hc₁, htail⟩ := exists_doubling_geometric_tail_of_crossings_and_threshold_one
    (planeSpinLaw π) 1 (-1) hq hq₁ hρ hρ₁ hcross hone
  exact exists_actualContinuousK_quadratic_tail_of_doubling π hc hc₁ htail

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
