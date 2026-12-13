import SquareIce.DKKLM.Annulus.ScaleProduct

set_option autoImplicit false
set_option warningAsError true

/-!
# The first annular threshold from single signed circuits

Two disjoint doubled subannuli of a larger annulus can contain the two
signs in the required order. We apply the single-circuit bounds from the
outside in. Only an exterior observation is needed at the inner step.
-/

open MeasureTheory Set
open scoped ENNReal
open SquareIce InfiniteVolume TorusLimit TorusLimit.DKKLMPolarExplored
open SquareIce.PartialCircuitBlocking

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

/-- The event of a surrounding signed circuit in the specified annulus
of the unpinned plane spin law. -/
def planeAnnularCircuitEvent (x : ℝ × ℝ) (r R : ℝ) (κ : ℤ) : Set PlaneSpinState :=
  {ω | ∃ (γ : List Lattice) (C : SignedAgreementCircuit (planeHeight ω) κ γ),
    (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R ∧
      x ∈ boundedComplementInterior (agreementCircuitPolygon C)}

open Client

/-- With $R=2r$ and $m=1$ in DKKLM, Theorem 19.7, equation (342), we
bound the probability that the two nested circuits fail to occur.
The outer circuit is positive and the inner one is negative. -/
theorem signed_circuit_of_arm_bound (π : ProbabilityMeasure Environment) {β : ℝ}
    (hβ : 0 < β)
    (harm : ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
      ∀ (hshift : r + 1 ≤ R - 1) (m : ℕ) (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E →
        (planeSpinLaw π : Measure PlaneSpinState)
          (E ∩ {s | m ≤ continuousSignedK (planeHeight s) x r R hshift 1 (-1)}) ≤
        ENNReal.ofReal ((r / R) ^ (β * (m : ℝ) ^ 2)) *
          (planeSpinLaw π : Measure PlaneSpinState) E) :
    0 < 1 - (1 / 2 : ℝ) ^ β ∧
      ∀ (x : ℝ × ℝ) (a : ℝ), 4 ≤ a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
        ∀ E : Set PlaneSpinState,
          MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] E →
          ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ β) * (planeSpinLaw π : Measure PlaneSpinState) E ≤
            (planeSpinLaw π : Measure PlaneSpinState) (E ∩ planeAnnularCircuitEvent x a (2 * a) κ) := by
  classical
  refine ⟨sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hβ), ?_⟩
  intro x a ha κ hκ E hE
  let μ : Measure PlaneSpinState := planeSpinLaw π
  have hs : a + 1 ≤ 2 * a - 1 := by linarith
  let F : Set PlaneSpinState := {s | 1 ≤ continuousSignedK (planeHeight s) x a (2 * a) hs 1 (-1)}
  have hf := harm x a (2 * a) ha le_rfl hs 1 E hE
  rw [show a / (2 * a) = (1 / 2 : ℝ) by
        have h : 0 < a := by linarith
        field_simp, Nat.cast_one, one_pow, mul_one] at hf
  have hsub : E ⊆ (E ∩ planeAnnularCircuitEvent x a (2 * a) κ) ∪ (E ∩ F) := by
    intro ω hω
    by_cases h : continuousNestedCircuit (planeHeight ω) x a (2 * a) 1 (-1)
    · obtain ⟨γ, η, _, _, ho, hi, hγ, hη, _, hx, hin⟩ := h
      left
      refine ⟨hω, ?_⟩
      rcases hκ with rfl | rfl
      · exact ⟨γ, ho, hγ, hin hx⟩
      · exact ⟨η, hi, hη, hx⟩
    · right
      refine ⟨hω, ?_⟩
      change 1 ≤ continuousSignedK (planeHeight ω) x a (2 * a) hs 1 (-1)
      rw [continuousSignedK, if_neg h]
      exact le_max_left _ _
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.sub_mul (fun _ _ => measure_ne_top _ _), one_mul, tsub_le_iff_right]
  exact (measure_mono (μ := μ) hsub).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl hf))

private theorem exists_planePatternEvent_eq_planeAnnularCircuitEvent
    (x : ℝ × ℝ) (r R : ℝ) (κ : ℤ) :
    ∃ F : Set (annulusEvenFaces x r R → Bool),
      planeAnnularCircuitEvent x r R κ = planePatternEvent (annulusEvenFaces x r R) F := by
  let S := annulusEvenFaces x r R
  refine ⟨finitePlaneObservation S '' planeAnnularCircuitEvent x r R κ, ?_⟩
  ext ω
  constructor
  · intro hω
    exact ⟨ω, hω, rfl⟩
  · rintro ⟨η, ⟨γ, C, hC, hx⟩, hEq⟩
    have D : SignedAgreementCircuit (planeHeight ω) κ γ := by
      apply (signedAgreementCircuit_congr_of_evenSpin (h := planeHeight η) (g := planeHeight ω) ?_).mp C
      intro z hz he
      have hzC := hC (toReal_mem_agreementCircuitPolygon_boundary_of_mem C hz)
      have hzS : z ∈ S := (mem_annulusEvenFaces x r R z).mpr
        ⟨he, (squareDistance_eq_dist x (Pick.toReal z)) ▸ (show r ≤ squareDistance x
          (Pick.toReal z) from hzC.1.le), (squareDistance_eq_dist x (Pick.toReal z)) ▸
            (show squareDistance x (Pick.toReal z) ≤ R from hzC.2)⟩
      have hspin : planeSpin η z = planeSpin ω z := congrFun hEq ⟨z, hzS⟩
      rw [evenSpin_eq_if_planeSpin, evenSpin_eq_if_planeSpin, hspin]
    exact ⟨γ, D, hC, hx⟩

theorem isClopen_planeAnnularCircuitEvent (x : ℝ × ℝ) (r R : ℝ) (κ : ℤ) :
    IsClopen (planeAnnularCircuitEvent x r R κ) := by
  obtain ⟨F, hF⟩ := exists_planePatternEvent_eq_planeAnnularCircuitEvent x r R κ
  rw [hF]
  exact isClopen_planePatternEvent _ _

theorem measurableSet_planeAnnularCircuitEvent (x : ℝ × ℝ) (r R : ℝ) (κ : ℤ) :
    MeasurableSet (planeAnnularCircuitEvent x r R κ) :=
  (isClopen_planeAnnularCircuitEvent x r R κ).1.measurableSet

/-- A circuit is preserved when its face spins are changed to the prescribed sign. -/
theorem planeAnnularCircuitEvent_of_evenSpin_imp {x : ℝ × ℝ} {r R : ℝ} {κ τ : ℤ}
    {s t : PlaneSpinState}
    (h : ∀ z ∈ annulusEvenFaces x r R, evenSpin (planeHeight s) z = κ →
      evenSpin (planeHeight t) z = τ) (hs : s ∈ planeAnnularCircuitEvent x r R κ) :
    t ∈ planeAnnularCircuitEvent x r R τ := by
  obtain ⟨γ, C, hC, hx⟩ := hs
  have hs' : ∀ z ∈ γ, EvenFace z ∧ evenSpin (planeHeight t) z = τ := by
    intro z hz
    obtain ⟨he, hv⟩ := List.forall_iff_forall_mem.mp C.path.1 z hz
    have hzA := hC (toReal_mem_agreementCircuitPolygon_boundary_of_mem C hz)
    change r < squareDistance x (Pick.toReal z) ∧ squareDistance x (Pick.toReal z) ≤ R at hzA
    rw [squareDistance_eq_dist] at hzA
    exact ⟨he, h z ((mem_annulusEvenFaces _ _ _ _).mpr ⟨he, hzA.1.le, hzA.2⟩) hv⟩
  have D : SignedAgreementCircuit (planeHeight t) τ γ := by
    refine ⟨⟨List.forall_iff_forall_mem.mpr hs', ?_⟩, C.2.1, C.2.2.1, C.2.2.2⟩
    exact C.path.2.imp_of_mem_imp (fun u v hu hv huv =>
      ⟨huv.1, (hs' u hu).1, (hs' u hu).2.trans (hs' v hv).2.symm⟩)
  exact ⟨γ, D, hC, hx⟩

/-- A circuit event in a disjoint band can be used as a test event for an
exterior estimate. -/
theorem measurableSet_planeAnnularCircuitEvent_of_disjoint (D : Finset Lattice)
    (x : ℝ × ℝ) (r R : ℝ) (κ : ℤ) (hd : Disjoint (annulusEvenFaces x r R) D) :
    MeasurableSet[annulusExteriorSigma D] (planeAnnularCircuitEvent x r R κ) := by
  obtain ⟨F, hF⟩ := exists_planePatternEvent_eq_planeAnnularCircuitEvent x r R κ
  rw [hF]
  let S := annulusEvenFaces x r R
  let j (z : S) : {z : Lattice // EvenFace z ∧ z ∉ D} :=
    ⟨z.1, ((mem_annulusEvenFaces x r R z.1).mp z.2).1,
      fun hz => Finset.disjoint_left.mp hd z.2 hz⟩
  let g (b : {z : Lattice // EvenFace z ∧ z ∉ D} → Bool) (z : S) := b (j z)
  have hg : Measurable g := measurable_pi_lambda _ (fun z => measurable_pi_apply (j z))
  exact MeasurableSpace.measurableSet_comap.mpr ⟨g ⁻¹' F, hg MeasurableSet.of_discrete, rfl⟩

private theorem annulusEvenFaces_zero_subset (x : ℝ × ℝ) {r R : ℝ} (h : r ≤ R) :
    annulusEvenFaces x 0 r ⊆ annulusEvenFaces x 0 R := by
  intro z hz
  rw [mem_annulusEvenFaces] at hz ⊢
  exact ⟨hz.1, hz.2.1, hz.2.2.trans h⟩

/-- Earlier exterior conditioning remains valid when revealing the outer
circuit before applying the lower bound in the inner band. -/
theorem measure_one_le_signedK_of_separated_circuit_bounds
    (μ : Measure PlaneSpinState) [IsFiniteMeasure μ] (x : ℝ × ℝ)
    {r R a b c d δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (ha : r + 1 ≤ a) (hgap : b < c) (hd : d < R - 1)
    (hinner : ∀ F : Set PlaneSpinState,
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 b)] F →
      ENNReal.ofReal δ * μ F ≤ μ (F ∩ planeAnnularCircuitEvent x a b (-1)))
    (houter : ∀ F : Set PlaneSpinState,
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 d)] F →
      ENNReal.ofReal δ * μ F ≤ μ (F ∩ planeAnnularCircuitEvent x c d 1))
    (hbR : b ≤ R) (hshift : r + 1 ≤ R - 1) {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E) :
    μ (E ∩ {ω | 1 ≤ continuousSignedK (planeHeight ω) x r R hshift 1 (-1)}) ≤
      ENNReal.ofReal (1 - δ ^ 2) * μ E := by
  let I := planeAnnularCircuitEvent x a b (-1)
  let O := planeAnnularCircuitEvent x c d 1
  have hEo := annulusExteriorSigma_antitone
    (annulusEvenFaces_zero_subset x (show d ≤ R by linarith)) E hE
  have hEi := annulusExteriorSigma_antitone (annulusEvenFaces_zero_subset x hbR) E hE
  have hO : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 b)] O := by
    apply measurableSet_planeAnnularCircuitEvent_of_disjoint
    rw [Finset.disjoint_left]
    intro z hzO hzI
    rw [mem_annulusEvenFaces] at hzO hzI
    exact (not_lt_of_ge (hzO.2.1.trans hzI.2.2)) hgap
  have ho := houter E hEo
  have hi := hinner (E ∩ O) (hEi.inter hO)
  have hmass : ENNReal.ofReal (δ ^ 2) * μ E ≤ μ (E ∩ (O ∩ I)) := by
    rw [ENNReal.ofReal_pow hδ.le, pow_two, mul_assoc, ← inter_assoc]
    exact (mul_le_mul_right ho _).trans hi
  have hmass' : δ ^ 2 * μ.real E ≤ μ.real (E ∩ (O ∩ I)) := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) hmass
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg δ)] at h
  have hsub : E ∩ {ω | 1 ≤ continuousSignedK (planeHeight ω) x r R hshift 1 (-1)} ⊆
      E \ (O ∩ I) := by
    rintro ω ⟨hω, hk⟩
    refine ⟨hω, ?_⟩
    rintro ⟨⟨γ, C, hC, hxC⟩, ⟨η, D, hD, hxD⟩⟩
    have hzero := continuousSignedK_eq_zero_of_separated_circuits hshift ha hgap hd C D hC hD hxC hxD
    change 1 ≤ continuousSignedK (planeHeight ω) x r R hshift 1 (-1) at hk
    rw [hzero] at hk
    omega
  have hmeas : MeasurableSet (O ∩ I) :=
    (measurableSet_planeAnnularCircuitEvent _ _ _ _).inter
      (measurableSet_planeAnnularCircuitEvent _ _ _ _)
  have hpart := measureReal_inter_add_sdiff (μ := μ) (s := E) hmeas
  have hreal : μ.real (E ∩ {ω | 1 ≤ continuousSignedK (planeHeight ω)
      x r R hshift 1 (-1)}) ≤ (1 - δ ^ 2) * μ.real E := by
    linarith [measureReal_mono (μ := μ) hsub]
  have hconv := ENNReal.ofReal_le_ofReal hreal
  have hδ_sq : δ ^ 2 < 1 := pow_lt_one₀ hδ.le hδ₁ (by decide)
  rwa [ofReal_measureReal, ENNReal.ofReal_mul (sub_nonneg.mpr hδ_sq.le), ofReal_measureReal] at hconv


/-- Two disjoint doubled subannuli fit inside the annulus of ratio eight. -/
theorem measure_one_le_signedK_of_single_circuit_bounds
    (μ : Measure PlaneSpinState) [IsFiniteMeasure μ] (x : ℝ × ℝ) {r δ : ℝ}
    (hr : 4 ≤ r) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hcircuits : ∀ a : ℝ, 4 ≤ a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
      ∀ F : Set PlaneSpinState,
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] F →
      ENNReal.ofReal δ * μ F ≤ μ (F ∩ planeAnnularCircuitEvent x a (2 * a) κ))
    (hshift : r + 1 ≤ 8 * r - 1) {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (8 * r))] E) :
    μ (E ∩ {ω | 1 ≤ continuousSignedK (planeHeight ω) x r (8 * r) hshift 1 (-1)}) ≤
      ENNReal.ofReal (1 - δ ^ 2) * μ E := by
  exact measure_one_le_signedK_of_separated_circuit_bounds μ x hδ hδ₁
    (a := r + 1) (b := 2 * (r + 1)) (c := 3 * r) (d := 2 * (3 * r))
    le_rfl (by linarith) (by linarith) (hcircuits _ (by linarith) _ (Or.inr rfl))
    (hcircuits _ (by linarith) _ (Or.inl rfl)) (by linarith) hshift hE

/-- Two annuli of ratio five quarters fit between the two arm boundaries
of a doubled annulus once the inner radius is at least sixteen. -/
theorem measure_one_le_signedK_of_thin_circuit_bounds
    (μ : Measure PlaneSpinState) [IsFiniteMeasure μ] (x : ℝ × ℝ) {r δ : ℝ}
    (hr : 16 ≤ r) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hcircuits : ∀ a : ℝ, r ≤ a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
      ∀ F : Set PlaneSpinState,
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (5 / 4 * a))] F →
      ENNReal.ofReal δ * μ F ≤ μ (F ∩ planeAnnularCircuitEvent x a (5 / 4 * a) κ))
    (hshift : r + 1 ≤ 2 * r - 1) {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E) :
    μ (E ∩ {ω | 1 ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift 1 (-1)}) ≤
      ENNReal.ofReal (1 - δ ^ 2) * μ E := by
  exact measure_one_le_signedK_of_separated_circuit_bounds μ x hδ hδ₁
    (a := 9 / 8 * r) (b := 5 / 4 * (9 / 8 * r))
    (c := 3 / 2 * r) (d := 5 / 4 * (3 / 2 * r))
    (by linarith) (by linarith) (by linarith) (hcircuits _ (by linarith) _ (Or.inr rfl))
    (hcircuits _ (by linarith) _ (Or.inl rfl)) (by linarith) hshift hE

/-- Uniform single-circuit estimates on doubled annuli suffice for a
power-law bound on the first signed threshold at large ratios. -/
theorem measure_one_le_signedK_of_single_circuit_bounds_large_ratio
    (μ : Measure PlaneSpinState) [IsFiniteMeasure μ] (x : ℝ × ℝ) {r R δ : ℝ}
    (hr : 4 ≤ r) (hR : 32 * r ≤ R) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hcircuits : ∀ a : ℝ, 4 ≤ a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
      ∀ F : Set PlaneSpinState,
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] F →
      ENNReal.ofReal δ * μ F ≤ μ (F ∩ planeAnnularCircuitEvent x a (2 * a) κ))
    (hshift : r + 1 ≤ R - 1) {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E) :
    μ (E ∩ {ω | 1 ≤ continuousSignedK (planeHeight ω) x r R hshift 1 (-1)}) ≤
      ENNReal.ofReal ((r / R) ^ (-Real.log (1 - δ ^ 2) / Real.log 512)) * μ E := by
  have hq : 0 < 1 - δ ^ 2 := sub_pos.mpr (pow_lt_one₀ hδ.le hδ₁ (by decide))
  have hq₁ : 1 - δ ^ 2 < 1 := sub_lt_self _ (by positivity)
  simpa only [show (8 : ℝ) * 8 ^ 2 = 512 by norm_num] using
    (measure_signedK_le_of_fixed_ratio_of_large_ratio μ x (ratio := 8) (by norm_num) hr
      (by simpa only [show (4 : ℝ) * 8 = 32 by norm_num] using hR) hq hq₁ hshift 1 (-1) 1 hE
      (fun a ha hsh F hF => measure_one_le_signedK_of_single_circuit_bounds
        μ x ha hδ hδ₁ hcircuits hsh hF))

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
