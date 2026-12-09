import SquareIce.Components.ContinuousArmSignTransfer
import SquareIce.TorusLimit.PartialCircuitExploredObstruction
import SquareIce.Probability.DKKLMSeparatedGridTail
import SquareIce.TorusLimit.DKKLMPlaneEvenSpinFiniteEnergy

set_option autoImplicit false
set_option warningAsError true

/-!
# The even spins observed by an annular count

A clipped arm only needs the spins at the ends of each diagonal edge
that it uses. With the one-unit margins in DKKLM (334), both ends lie in
the original annulus. The same annulus contains the vertices of both
circuits in the definition of the count.
-/

open Set
open scoped Classical

namespace SquareIce

open InfiniteVolume TorusLimit.DKKLMAuxiliary TorusLimit.DKKLMPolarExplored

noncomputable section

/-- The even lattice faces in the closed radial band `[r,R]`. -/
def annulusEvenFaces (x : ℝ × ℝ) (r R : ℝ) : Finset Lattice :=
  (armObservationFaces x R).filter
    (fun z => EvenFace z ∧ dist (Pick.toReal z) x ∈ Icc r R)

theorem mem_annulusEvenFaces (x : ℝ × ℝ) (r R : ℝ) (z : Lattice) :
    z ∈ annulusEvenFaces x r R ↔
      EvenFace z ∧ dist ((z.1 : ℝ), (z.2 : ℝ)) x ∈ Icc r R := by
  rw [annulusEvenFaces, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply mem_armObservationFaces
  rw [squareDistance_eq_dist]
  exact h.2.2.trans (by linarith)

private theorem diagonal_dist {u v : Lattice} (h : DiagonalAdjacent u v) :
    dist (Pick.toReal u) (Pick.toReal v) = 1 := by
  rcases diagonalAdjacent_iff_coords.mp h with hd | hd | hd | hd <;>
    simp [Prod.dist_eq, Pick.toReal, hd.1, hd.2]

private theorem mem_annulusEvenFaces_of_mem_segment {x z : ℝ × ℝ} {r R : ℝ}
    {u v : Lattice} (hadj : DiagonalAdjacent u v) (hu : EvenFace u)
    (hz : z ∈ segment ℝ (Pick.toReal u) (Pick.toReal v))
    (hlo : r + 1 ≤ dist z x) (hhi : dist z x ≤ R - 1) :
    u ∈ annulusEvenFaces x r R ∧ v ∈ annulusEvenFaces x r R := by
  have hdist : dist (Pick.toReal u) (Pick.toReal v) = 1 := diagonal_dist hadj
  have h₁ : dist z (Pick.toReal u) ≤ 1 :=
    (segment_subset_closedBall_left _ _ hz).trans hdist.le
  have h₂ : dist z (Pick.toReal v) ≤ 1 :=
    (segment_subset_closedBall_right _ _ hz).trans hdist.le
  have hbound (w : Lattice) (hw : dist z (Pick.toReal w) ≤ 1) :
      dist (Pick.toReal w) x ∈ Icc r R := by
    have hupper := dist_triangle_left (Pick.toReal w) x z
    have hlower := dist_triangle z (Pick.toReal w) x
    exact ⟨by linarith, by linarith⟩
  exact ⟨(mem_annulusEvenFaces x r R u).mpr ⟨hu, hbound u h₁⟩,
    (mem_annulusEvenFaces x r R v).mpr
      ⟨evenFace_of_diagonal hadj hu, hbound v h₂⟩⟩

private theorem signedTrace_congr_on_erodedAnnulus {h g : Lattice → ℤ}
    (x : ℝ × ℝ) (r R : ℝ) (κ : ℤ)
    (hEq : ∀ z ∈ annulusEvenFaces x r R, evenSpin h z = evenSpin g z)
    (z : ℝ × ℝ) (hlo : r + 1 ≤ dist z x) (hhi : dist z x ≤ R - 1) :
    z ∈ latticeEdgeTrace (signedContinuousAgreementEdges h κ) ↔
      z ∈ latticeEdgeTrace (signedContinuousAgreementEdges g κ) := by
  have transfer {h g : Lattice → ℤ}
      (hEq : ∀ z ∈ annulusEvenFaces x r R, evenSpin h z = evenSpin g z) :
      z ∈ latticeEdgeTrace (signedContinuousAgreementEdges h κ) →
        z ∈ latticeEdgeTrace (signedContinuousAgreementEdges g κ) := by
    rintro ⟨e, ⟨⟨ha, he, hs⟩, hκ⟩, hz⟩
    obtain ⟨h₁, h₂⟩ := mem_annulusEvenFaces_of_mem_segment ha he hz hlo hhi
    exact ⟨e, ⟨⟨ha, he, (hEq e.1 h₁).symm.trans (hs.trans (hEq e.2 h₂))⟩,
      (hEq e.1 h₁).symm.trans hκ⟩, hz⟩
  exact ⟨transfer hEq, transfer (fun z hz => (hEq z hz).symm)⟩

private theorem continuousAgreementArmEvent_congr_on_annulusEvenFaces
    {h g : Lattice → ℤ} (x : ℝ × ℝ) {r R : ℝ} (hrR : r + 1 ≤ R - 1)
    (hEq : ∀ z ∈ annulusEvenFaces x r R, evenSpin h z = evenSpin g z) (m : ℕ) :
    continuousAgreementArmEvent h x (r + 1) (R - 1) m ↔
      continuousAgreementArmEvent g x (r + 1) (R - 1) m := by
  have transfer {h g : Lattice → ℤ}
      (hEq : ∀ z ∈ annulusEvenFaces x r R, evenSpin h z = evenSpin g z) :
      continuousAgreementArmEvent h x (r + 1) (R - 1) m →
        continuousAgreementArmEvent g x (r + 1) (R - 1) m := by
    rintro ⟨s, e, γ, b, horder, hdisj, harms⟩
    refine ⟨s, e, γ, b, horder, hdisj, fun i => ?_⟩
    obtain ⟨hs, he, hann, hsign⟩ := harms i
    refine ⟨hs, he, hann, fun z hz => ?_⟩
    have hdist : dist z x ∈ Icc (r + 1) (R - 1) := by
      by_cases heq : z = s i
      · rw [heq, ← squareDistance_eq_dist, hs]
        exact ⟨le_rfl, hrR⟩
      · rw [← squareDistance_eq_dist]
        exact ⟨(hann ⟨hz, heq⟩).1.le, (hann ⟨hz, heq⟩).2⟩
    have hzsign := hsign hz
    split_ifs at hzsign ⊢
    · exact (signedTrace_congr_on_erodedAnnulus x r R 1 hEq z hdist.1 hdist.2).mp hzsign
    · exact (signedTrace_congr_on_erodedAnnulus x r R (-1) hEq z hdist.1 hdist.2).mp hzsign
  exact ⟨transfer hEq, transfer (fun z hz => (hEq z hz).symm)⟩

private theorem continuousNestedCircuit_congr_on_annulusEvenFaces {h g : Lattice → ℤ}
    (x : ℝ × ℝ) (r R : ℝ) (s t : ℤ)
    (hEq : ∀ z ∈ annulusEvenFaces x r R, evenSpin h z = evenSpin g z) :
    continuousNestedCircuit h x r R s t ↔ continuousNestedCircuit g x r R s t := by
  have transfer {h g : Lattice → ℤ}
      (hEq : ∀ z ∈ annulusEvenFaces x r R, evenSpin h z = evenSpin g z) :
      continuousNestedCircuit h x r R s t → continuousNestedCircuit g x r R s t := by
    rintro ⟨γ, δ, hγ, hδ, ho, hi, hγA, hδA, hd, hx, hn⟩
    have convert {κ : ℤ} {l : List Lattice} (hl : SignedAgreementCircuit h κ l)
        (hA : (agreementCircuitPolygon hl).boundary ⊆ realSquareAnnulus x r R) :
        SignedAgreementCircuit g κ l := by
      apply (signedAgreementCircuit_congr_of_evenSpin (h := h) (g := g) ?_).mp hl
      intro z hz hE
      apply hEq z
      apply (mem_annulusEvenFaces x r R z).mpr
      have hdist := hA (toReal_mem_agreementCircuitPolygon_boundary_of_mem hl hz)
      exact ⟨hE, hdist.1.le, hdist.2⟩
    exact ⟨γ, δ, hγ, hδ, convert ho hγA, convert hi hδA, hγA, hδA, hd, hx, hn⟩
  exact ⟨transfer hEq, transfer (fun z hz => (hEq z hz).symm)⟩

/-- The full DKKLM count, including its value at threshold one, is
determined by the even spins in the original annulus. -/
theorem continuousSignedK_congr_on_annulusEvenFaces
    {h g : Lattice → ℤ} (x : ℝ × ℝ) {r R : ℝ} (hrR : r + 1 ≤ R - 1)
    (s t : ℤ) (hEq : ∀ z ∈ annulusEvenFaces x r R, evenSpin h z = evenSpin g z) :
    continuousSignedK h x r R hrR s t = continuousSignedK g x r R hrR s t := by
  have hc := continuousNestedCircuit_congr_on_annulusEvenFaces x r R s t hEq
  have ha : continuousAgreementArmPairCount h x (r + 1) (R - 1) hrR =
      continuousAgreementArmPairCount g x (r + 1) (R - 1) hrR := by
    apply le_antisymm
    · apply (continuousAgreementArmEvent_iff_le g x hrR _).mp
      apply (continuousAgreementArmEvent_congr_on_annulusEvenFaces x hrR hEq _).mp
      exact (continuousAgreementArmEvent_iff_le h x hrR _).mpr le_rfl
    · apply (continuousAgreementArmEvent_iff_le h x hrR _).mp
      apply (continuousAgreementArmEvent_congr_on_annulusEvenFaces x hrR hEq _).mpr
      exact (continuousAgreementArmEvent_iff_le g x hrR _).mpr le_rfl
  simp only [continuousSignedK, ha]
  rw [if_congr hc rfl rfl]

end

end SquareIce

open MeasureTheory
open scoped BigOperators ENNReal

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

open InfiniteVolume SeparatedAnnulusGrid

noncomputable section

/-- The plane count at each threshold is a finite even-spin event with
support in the closed radial band. -/
theorem exists_planePatternEvent_eq_continuousSignedK_threshold
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1) (s t : ℤ) (k : ℕ) :
    ∃ F : Set (annulusEvenFaces x r R → Bool),
      {a : PlaneSpinState | k ≤ continuousSignedK (planeHeight a) x r R hshift s t} =
        planePatternEvent (annulusEvenFaces x r R) F := by
  let S := annulusEvenFaces x r R
  let f (a : PlaneSpinState) := continuousSignedK (planeHeight a) x r R hshift s t
  let F := finitePlaneObservation S '' {a | k ≤ f a}
  refine ⟨F, ?_⟩
  ext a
  constructor
  · intro ha
    exact ⟨a, ha, rfl⟩
  · rintro ⟨b, hb, hab⟩
    change k ≤ f a
    have hEq : f b = f a := by
      apply continuousSignedK_congr_on_annulusEvenFaces
      intro z hz
      have hspin : planeSpin b z = planeSpin a z :=
        congrFun hab ⟨z, hz⟩
      rw [evenSpin_eq_if_planeSpin, evenSpin_eq_if_planeSpin, hspin]
    rwa [← hEq]

/-- Exterior conditional probabilities use the even spins of all faces
outside the finite set being updated. -/
abbrev annulusExteriorSigma (D : Finset Lattice) : MeasurableSpace PlaneSpinState :=
  MeasurableSpace.comap (exteriorEvenSpinField D) inferInstance

/-- Enlarging the hidden set can only remove exterior information. -/
theorem annulusExteriorSigma_antitone : Antitone annulusExteriorSigma := by
  intro D D' h A hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  let j (z : {z : Lattice // EvenFace z ∧ z ∉ D'}) :
      {z : Lattice // EvenFace z ∧ z ∉ D} :=
    ⟨z.1, z.2.1, fun hz => z.2.2 (h hz)⟩
  let g (b : {z : Lattice // EvenFace z ∧ z ∉ D} → Bool)
      (z : {z : Lattice // EvenFace z ∧ z ∉ D'}) : Bool := b (j z)
  have hg : Measurable g := measurable_pi_lambda _ (fun z => measurable_pi_apply (j z))
  exact MeasurableSpace.measurableSet_comap.mpr ⟨g ⁻¹' B, hg hB, rfl⟩

/-- Every threshold of the full clipped count is measurable outside any
finite face set disjoint from the annulus. -/
theorem measurableSet_continuousSignedK_threshold_of_disjoint
    (D : Finset Lattice) (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1)
    (hdis : Disjoint (annulusEvenFaces x r R) D) (s t : ℤ) (k : ℕ) :
    MeasurableSet[annulusExteriorSigma D]
      {a : PlaneSpinState | k ≤ continuousSignedK (planeHeight a) x r R hshift s t} := by
  obtain ⟨F, hF⟩ := exists_planePatternEvent_eq_continuousSignedK_threshold x hshift s t k
  rw [hF]
  let I := annulusEvenFaces x r R
  let j (z : I) : {z : Lattice // EvenFace z ∧ z ∉ D} :=
    ⟨z.1, (mem_annulusEvenFaces x r R z.1).mp z.2 |>.1,
      fun hz => Finset.disjoint_left.mp hdis z.2 hz⟩
  let g (b : {z : Lattice // EvenFace z ∧ z ∉ D} → Bool) : I → Bool := fun z => b (j z)
  have hg : Measurable g := measurable_pi_lambda _ fun z => measurable_pi_apply (j z)
  have hFmeas : MeasurableSet F := MeasurableSet.of_discrete
  apply MeasurableSpace.measurableSet_comap.mpr
  exact ⟨g ⁻¹' F, hg hFmeas, rfl⟩

/-- For a tile with half-width `a`, its annular count depends only on
spins in the enlarged box of radius `2 * a`. -/
theorem annulusEvenFaces_subset_enlargedGridBox (x : ℝ × ℝ) (a : ℝ)
    (u : ℤ × ℤ) {r : ℝ} {z : Lattice}
    (hz : z ∈ annulusEvenFaces (gridCentre x a u) r (2 * a)) :
    ((z.1 : ℝ), (z.2 : ℝ)) ∈ enlargedGridBox x a u := by
  have hr := (mem_annulusEvenFaces (gridCentre x a u) r (2 * a) z).mp hz |>.2.2
  exact max_le_iff.mp hr

/-- The enlarged grid boxes are contained in the outer square of
the original annulus. -/
theorem annulusEvenFaces_grid_subset_outer (x : ℝ × ℝ) {a : ℝ} (ha : 0 ≤ a)
    {m : ℕ} (hm : 0 < m) (u : annulusGrid m) :
    annulusEvenFaces (gridCentre x a u.1) 0 (2 * a) ⊆
      annulusEvenFaces x 0 (8 * (m : ℝ) * a) := by
  intro z hz
  have hbound := enlargedGridBox_subset_square ha u.2
    (annulusEvenFaces_subset_enlargedGridBox x a u.1 hz)
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  apply (mem_annulusEvenFaces x _ _ z).mpr
  refine ⟨((mem_annulusEvenFaces _ _ _ _).mp hz).1, dist_nonneg, ?_⟩
  exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) ha)

/-- The grid estimate for counts with a fixed number of arms
discarded at each site. Thresholds of the reduced counts have the same
finite spin supports as thresholds of the original counts. -/
theorem measure_sum_grid_continuousSignedK_sub_ge_le
    (μ : Measure PlaneSpinState) {m K : ℕ} (hm : 0 < m)
    (x : ℝ × ℝ) {a : ℝ} (ha : 0 < a)
    (hshift : a + 1 ≤ 2 * a - 1) (s t : ℤ) (cutoff : ℕ) (E : Set PlaneSpinState)
    {q b : ℝ≥0∞} (hqb : q ≤ b ^ 2) (hb : b ≤ 1)
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (8 * (m : ℝ) * a))] E)
    (htail : ∀ (u : annulusGrid m) (k : ℕ) (A : Set PlaneSpinState),
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces (gridCentre x a u.1) 0 (2 * a))] A →
      μ (A ∩ {ω | k ≤ continuousSignedK (planeHeight ω) (gridCentre x a u.1)
        a (2 * a) hshift s t - cutoff}) ≤ q ^ k * μ A) :
    μ (E ∩ {ω | 25 * (K * m ^ 2) ≤ ∑ u : annulusGrid m,
      (continuousSignedK (planeHeight ω) (gridCentre x a u.1) a (2 * a) hshift s t - cutoff)}) ≤
      25 * ((b ^ K * ((1 - b)⁻¹) ^ 20) ^ (m ^ 2) * μ E) := by
  let D (u : annulusGrid m) := annulusEvenFaces (gridCentre x a u.1) 0 (2 * a)
  let X (u : annulusGrid m) (ω : PlaneSpinState) :=
    continuousSignedK (planeHeight ω) (gridCentre x a u.1) a (2 * a) hshift s t - cutoff
  have hE' (u : annulusGrid m) : MeasurableSet[annulusExteriorSigma (D u)] E :=
    annulusExteriorSigma_antitone (annulusEvenFaces_grid_subset_outer x ha.le hm u) E hE
  have hother (u v : annulusGrid m)
      (huv : Disjoint (enlargedGridBox x a u.1) (enlargedGridBox x a v.1))
      (k : ℕ) : MeasurableSet[annulusExteriorSigma (D u)] {ω | k ≤ X v ω} := by
    by_cases hk : k = 0
    · simp only [hk, Nat.zero_le, Set.ofPred_true]
      exact MeasurableSet.univ
    have heq : {ω : PlaneSpinState | k ≤ X v ω} =
        {ω : PlaneSpinState | k + cutoff ≤ continuousSignedK (planeHeight ω)
          (gridCentre x a v.1) a (2 * a) hshift s t} := by
      ext ω
      simp only [X, Set.mem_ofPred_eq]
      omega
    have hd : Disjoint (annulusEvenFaces (gridCentre x a v.1) a (2 * a)) (D u) :=
      Finset.disjoint_left.mpr fun z hzv hzu =>
        Set.disjoint_left.mp huv (annulusEvenFaces_subset_enlargedGridBox x a u.1 hzu)
          (annulusEvenFaces_subset_enlargedGridBox x a v.1 hzv)
    rw [heq]
    exact measurableSet_continuousSignedK_threshold_of_disjoint (D u) (gridCentre x a v.1)
      hshift hd s t (k + cutoff)
  exact measure_sum_annulusGrid_ge_le_of_exterior (K := K) μ X E x ha
    (fun u => annulusExteriorSigma (D u)) hqb hb hE' hother htail

/-- The conditional tail bound of DKKLM (344) for the actual plane counts.
The tests on other tiles in the same class are measurable outside the
current box by the disjointness of boxes of the same class. -/
theorem measure_sum_grid_continuousSignedK_ge_le
    (μ : Measure PlaneSpinState) {m K : ℕ} (hm : 0 < m)
    (x : ℝ × ℝ) {a : ℝ} (ha : 0 < a)
    (hshift : a + 1 ≤ 2 * a - 1) (s t : ℤ) (E : Set PlaneSpinState)
    {q b : ℝ≥0∞} (hqb : q ≤ b ^ 2) (hb : b ≤ 1)
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (8 * (m : ℝ) * a))] E)
    (htail : ∀ (u : annulusGrid m) (k : ℕ) (A : Set PlaneSpinState),
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces (gridCentre x a u.1) 0 (2 * a))] A →
      μ (A ∩ {ω | k ≤ continuousSignedK (planeHeight ω) (gridCentre x a u.1)
        a (2 * a) hshift s t}) ≤ q ^ k * μ A) :
    μ (E ∩ {ω | 25 * (K * m ^ 2) ≤ ∑ u : annulusGrid m,
      continuousSignedK (planeHeight ω) (gridCentre x a u.1) a (2 * a) hshift s t}) ≤
      25 * ((b ^ K * ((1 - b)⁻¹) ^ 20) ^ (m ^ 2) * μ E) :=
  measure_sum_grid_continuousSignedK_sub_ge_le μ hm x ha hshift s t 0 E hqb hb hE
    (fun u k A hA => by simpa only [Nat.sub_zero] using htail u k A hA)

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
