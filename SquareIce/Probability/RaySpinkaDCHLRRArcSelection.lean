import SquareIce.Probability.RaySpinkaDCHLRRInterlacing

/-!
# DCHLRR's signed achieving-path selection and (4.4)

This module proves two finite probabilistic mechanisms in DCHLRR Proposition
4.1 on the actual uniform planar signed `Hom` law. The path predicate is the
`AchievingCrossing` predicate from the interlacing module: its domain, both
endpoint arcs, relation, intermediate vertices, and additional geometry are
preserved literally.

Positive achieving events are increasing for signed FKG. Exact height-flip
invariance gives selection for negative achieving events, including families
whose target arc and geometry vary. Specializing to eight arcs and composing
real powers gives **one arc** with `1 - P(E(I^k)) ≤ p^(1/(8C))`. This does not
claim the uniform bound for all eight ordered intervals needed in (4.2).

The second part proves signed FKG for decreasing events by exact height flip,
its finite-product form, and the probability arithmetic in (4.4). The
translated-domain four-way joint bound remains an explicit input in the general
(4.4) theorem; a same-law version proves it from downward FKG and probability
comparisons. No planar duality or conditional `1/8` bridge bound is assumed.

Primary source: Duminil-Copin--Harel--Laslier--Raoufi--Ray,
`1911.00092v2.pdf`, Section 4.1, printed pages 22--23, especially the ordered
eight-interval subdivision on page 22 and (4.3)--(4.4) on page 23. The general
theorems distinguish the square-root/probability steps proved here from the
ordered subdivision and translated-domain comparison that remain published
inputs in the integrated formalization.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinka.DCHLRRArcSelection

open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.DCHLRRInterlacing

noncomputable section

/-- A strict positive achieving crossing, on the same genuine signed `Hom`
space and with exactly the same path data as the negative source event. -/
def positiveAchievingEvent {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (S B : Set D) (Geometry : List D → Prop)
    (r : D → D → Prop) (A : Set D) : Set (SignedHom C) :=
  {h | AchievingCrossing S A B r (fun z => 0 < h.1.1 z) Geometry}

/-- Height flip identifies the positive event with the literal sign-flipped
negative event. -/
theorem positiveAchievingEvent_eq_flippedNegative {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (hC : C.Bpos = ∅)
    (S B : Set D) (Geometry : List D → Prop)
    (r : D → D → Prop) (A : Set D) :
    positiveAchievingEvent C S B Geometry r A =
      flippedNegativeAchievingEvent C hC S B Geometry r A := by
  rw [flippedNegativeAchievingEvent_eq_positive C hC]
  rfl

/-- Positive achieving paths persist under pointwise height increases. The
additional achieving geometry is unchanged rather than required monotone. -/
theorem increasing_positiveAchievingEvent {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (S B : Set D) (Geometry : List D → Prop)
    (r : D → D → Prop) (A : Set D) :
    IncreasingEvent (positiveAchievingEvent C S B Geometry r A) := by
  intro x y hxy
  rintro ⟨γ, ⟨⟨hne, hhead, hlast, hmem, hchain⟩, hgeom⟩⟩
  refine ⟨γ, ⟨⟨hne, hhead, hlast, ?_, hchain⟩, hgeom⟩⟩
  intro z hz
  obtain ⟨hzS, hzpos⟩ := hmem z hz
  exact ⟨hzS, lt_of_lt_of_le hzpos (hxy z)⟩

/-- Decompose an achieving crossing according to the arc containing its first
vertex. In particular, the same path and its full geometry witness the
selected summand. -/
theorem achievingCrossing_iff_exists_of_start_arc_cover {V ι : Type*}
    {S A B : Set V} {r : V → V → Prop} {P : V → Prop}
    {Geometry : List V → Prop} {I : ι → Set V}
    (hcover : A = ⋃ i, I i) :
    AchievingCrossing S A B r P Geometry ↔
      ∃ i, AchievingCrossing S (I i) B r P Geometry := by
  constructor
  · rintro ⟨γ, ⟨⟨hne, hhead, hlast, hmem, hchain⟩, hgeom⟩⟩
    have hhead' : γ.head hne ∈ ⋃ i, I i := by rwa [← hcover]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hhead'
    exact ⟨i, γ, ⟨⟨hne, hi, hlast, hmem, hchain⟩, hgeom⟩⟩
  · rintro ⟨i, γ, ⟨⟨hne, hhead, hlast, hmem, hchain⟩, hgeom⟩⟩
    have hhead' : γ.head hne ∈ A := by
      rw [hcover]
      exact Set.mem_iUnion.mpr ⟨i, hhead⟩
    exact ⟨γ, ⟨⟨hne, hhead', hlast, hmem, hchain⟩, hgeom⟩⟩

/-- Event-level form of the exact starting-arc decomposition. -/
theorem positiveAchievingEvent_eq_iUnion {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (S B : Set D) (Geometry : List D → Prop)
    (r : D → D → Prop) {ι : Type*} (A : Set D) (I : ι → Set D)
    (hcover : A = ⋃ i, I i) :
    positiveAchievingEvent C S B Geometry r A =
      ⋃ i, positiveAchievingEvent C S B Geometry r (I i) := by
  ext h
  simp only [positiveAchievingEvent, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact achievingCrossing_iff_exists_of_start_arc_cover hcover

/-- Event-level arc decomposition for the paper's negative achieving paths. -/
theorem negativeAchievingEvent_eq_iUnion {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (S B : Set D) (Geometry : List D → Prop)
    (r : D → D → Prop) {ι : Type*} (A : Set D) (I : ι → Set D)
    (hcover : A = ⋃ i, I i) :
    negativeAchievingEvent C S B Geometry r A =
      ⋃ i, negativeAchievingEvent C S B Geometry r (I i) := by
  ext h
  simp only [negativeAchievingEvent, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact achievingCrossing_iff_exists_of_start_arc_cover hcover

/-- The actual uniform signed law is normalized constant-weight probability. -/
theorem weightedProbability_one_eq_signedUniform {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (E : Set (SignedHom C)) :
    weightedProbability (fun _ : SignedHom C => (1 : ℝ)) E =
      (planarSignedUniformMeasure C).real E := by
  rw [planarSignedUniformMeasure_real]
  simp [weightedProbability]

/-- FKG for two increasing events, expressed directly with the actual source
uniform measure rather than with a proxy probability score. -/
theorem planarSignedUniformMeasure_fkg {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C]
    {A B : Set (SignedHom C)} (hA : IncreasingEvent A) (hB : IncreasingEvent B) :
    (planarSignedUniformMeasure C).real A *
        (planarSignedUniformMeasure C).real B ≤
      (planarSignedUniformMeasure C).real (A ∩ B) := by
  simpa only [planarSignedUniformMeasure_real, eventIndicator_mul] using
    signedHom_fkg C (eventIndicator A) (eventIndicator B)
      (monotone_eventIndicator hA) (monotone_eventIndicator hB)

/-- Downward closed events on signed configurations.  Negative and
nonpositive crossings have this orientation. -/
def DecreasingEvent {α : Type*} [Preorder α] (A : Set α) : Prop :=
  ∀ ⦃x y : α⦄, x ≤ y → y ∈ A → x ∈ A

/-- Negating a configuration reflects the ambient pointwise order. -/
lemma signedHomNeg_order_reflecting {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    {x y : SignedHom C} (hxy : x ≤ y) :
    signedHomNegEquiv C hC y ≤ signedHomNegEquiv C hC x := by
  intro z
  change -y.1.1 z ≤ -x.1.1 z
  exact neg_le_neg (hxy z)

/-- Exact flip invariance for an arbitrary source event. -/
theorem planarSignedUniformMeasure_real_preimage_neg
    {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    (E : Set (SignedHom C)) :
    (planarSignedUniformMeasure C).real
        ((signedHomNegEquiv C hC) ⁻¹' E) =
      (planarSignedUniformMeasure C).real E := by
  have hmap := map_planarSignedUniformMeasure_neg C hC
  have heq := congrArg (fun μ : Measure (SignedHom C) => μ.real E) hmap
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete] at heq
  exact heq

/-- Signed FKG in the downward orientation used by negative crossings. -/
theorem planarSignedUniformMeasure_fkg_decreasing
    {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    {A B : Set (SignedHom C)} (hA : DecreasingEvent A) (hB : DecreasingEvent B) :
    (planarSignedUniformMeasure C).real A *
        (planarSignedUniformMeasure C).real B ≤
      (planarSignedUniformMeasure C).real (A ∩ B) := by
  let F := signedHomNegEquiv C hC
  have hAF : IncreasingEvent (F ⁻¹' A) := by
    intro x y hxy hx
    exact hA (signedHomNeg_order_reflecting C hC hxy) hx
  have hBF : IncreasingEvent (F ⁻¹' B) := by
    intro x y hxy hx
    exact hB (signedHomNeg_order_reflecting C hC hxy) hx
  have h := planarSignedUniformMeasure_fkg C hAF hBF
  rw [← Set.preimage_inter] at h
  simpa only [F, planarSignedUniformMeasure_real_preimage_neg C hC] using h

/-- Finite intersection of downward closed events is downward closed. -/
lemma decreasing_finiteInter {ι α : Type*} [Preorder α] (s : Finset ι)
    (A : ι → Set α) (hA : ∀ i ∈ s, DecreasingEvent (A i)) :
    DecreasingEvent (finiteInter s A) := by
  intro x y hxy hy i hi
  exact hA i hi hxy (hy i hi)

/-- Iterated downward FKG for the actual uniform signed law. -/
theorem planarSignedUniformMeasure_prod_le_inter_decreasing
    {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    {ι : Type*} (s : Finset ι) (E : ι → Set (SignedHom C))
    (hE : ∀ i ∈ s, DecreasingEvent (E i)) :
    (∏ i ∈ s, (planarSignedUniformMeasure C).real (E i)) ≤
      (planarSignedUniformMeasure C).real (finiteInter s E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probReal_univ]
  | @insert a s ha ih =>
      have hEs : ∀ i ∈ s, DecreasingEvent (E i) :=
        fun i hi => hE i (Finset.mem_insert_of_mem hi)
      have hprod := ih hEs
      have hstep := planarSignedUniformMeasure_fkg_decreasing C hC
        (hE a (Finset.mem_insert_self a s))
        (decreasing_finiteInter s E hEs)
      rw [finiteInter_insert, Finset.prod_insert ha]
      calc
        (planarSignedUniformMeasure C).real (E a) *
            ∏ i ∈ s, (planarSignedUniformMeasure C).real (E i) ≤
          (planarSignedUniformMeasure C).real (E a) *
            (planarSignedUniformMeasure C).real (finiteInter s E) :=
          mul_le_mul_of_nonneg_left hprod measureReal_nonneg
        _ ≤ (planarSignedUniformMeasure C).real
            (E a ∩ finiteInter s E) := hstep

/-- Square-root selection for positive achieving crossings under the actual
uniform signed law. -/
theorem exists_positiveAchieving_one_sub_le_rpow
    {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (S B : Set D) (Geometry : List D → Prop) (r : D → D → Prop)
    (A : Set D) (I : ι → Set D) (hcover : A = ⋃ i, I i) :
    ∃ i, 1 - (planarSignedUniformMeasure C).real
        (positiveAchievingEvent C S B Geometry r (I i)) ≤
      (1 - (planarSignedUniformMeasure C).real
        (positiveAchievingEvent C S B Geometry r A)) ^
          ((Fintype.card ι : ℝ)⁻¹) := by
  have h := exists_one_sub_le_rpow_one_sub_weightedProbability_iUnion
    (fun _ : SignedHom C => (1 : ℝ)) (fun _ => zero_le_one)
    (signedUniform_sum_pos C)
    (fun hA hB => by
      simpa only [weightedProbability_one_eq_signedUniform] using
        planarSignedUniformMeasure_fkg C hA hB)
    (fun i => positiveAchievingEvent C S B Geometry r (I i))
    (fun i => increasing_positiveAchievingEvent C S B Geometry r (I i))
  rw [← positiveAchievingEvent_eq_iUnion C S B Geometry r A I hcover] at h
  simpa only [weightedProbability_one_eq_signedUniform] using h

/-- Exact flip transport of every positive achieving-event probability to the
corresponding negative event. -/
theorem positiveAchieving_probability_eq_negative
    {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    (S B : Set D) (Geometry : List D → Prop)
    (r : D → D → Prop) (A : Set D) :
    (planarSignedUniformMeasure C).real
        (positiveAchievingEvent C S B Geometry r A) =
      (planarSignedUniformMeasure C).real
        (negativeAchievingEvent C S B Geometry r A) := by
  rw [positiveAchievingEvent_eq_flippedNegative C hC]
  exact flippedNegativeAchieving_probability C hC S B Geometry r A

/-- **DCHLRR's square-root trick for the genuine negative achieving events.**
The input is only a finite cover of the starting arc. The selected arc,
endpoint target, ambient domain, path relation, and achieving geometry are all
unchanged. -/
theorem exists_negativeAchieving_one_sub_le_rpow
    {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (S B : Set D) (Geometry : List D → Prop) (r : D → D → Prop)
    (A : Set D) (I : ι → Set D) (hcover : A = ⋃ i, I i) :
    ∃ i, 1 - (planarSignedUniformMeasure C).real
        (negativeAchievingEvent C S B Geometry r (I i)) ≤
      (1 - (planarSignedUniformMeasure C).real
        (negativeAchievingEvent C S B Geometry r A)) ^
          ((Fintype.card ι : ℝ)⁻¹) := by
  simpa only [positiveAchieving_probability_eq_negative C hC] using
    exists_positiveAchieving_one_sub_le_rpow C S B Geometry r A I hcover

/-- Selection over the full source family, allowing the target arc and the
achieving geometry to vary as well as the starting arc.  Its decomposition
hypothesis is the exact event union used in the first square-root step of the
paper, not an assumption about probabilities of the selected members. -/
theorem exists_positiveAchieving_family_one_sub_le_rpow
    {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Set D) (A0 B0 : Set D) (Geometry0 : List D → Prop)
    (r : D → D → Prop) (A B : ι → Set D) (Geometry : ι → List D → Prop)
    (hdecomp : positiveAchievingEvent C S B0 Geometry0 r A0 =
      ⋃ i, positiveAchievingEvent C S (B i) (Geometry i) r (A i)) :
    ∃ i, 1 - (planarSignedUniformMeasure C).real
        (positiveAchievingEvent C S (B i) (Geometry i) r (A i)) ≤
      (1 - (planarSignedUniformMeasure C).real
        (positiveAchievingEvent C S B0 Geometry0 r A0)) ^
          ((Fintype.card ι : ℝ)⁻¹) := by
  have h := exists_one_sub_le_rpow_one_sub_weightedProbability_iUnion
    (fun _ : SignedHom C => (1 : ℝ)) (fun _ => zero_le_one)
    (signedUniform_sum_pos C)
    (fun hA hB => by
      simpa only [weightedProbability_one_eq_signedUniform] using
        planarSignedUniformMeasure_fkg C hA hB)
    (fun i => positiveAchievingEvent C S (B i) (Geometry i) r (A i))
    (fun i => increasing_positiveAchievingEvent C S (B i) (Geometry i) r (A i))
  rw [← hdecomp] at h
  simpa only [weightedProbability_one_eq_signedUniform] using h

/-- The same full-family selection for the negative source events.  Height
flip transports both the individual probabilities and the exact decomposition. -/
theorem exists_negativeAchieving_family_one_sub_le_rpow
    {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Set D) (A0 B0 : Set D) (Geometry0 : List D → Prop)
    (r : D → D → Prop) (A B : ι → Set D) (Geometry : ι → List D → Prop)
    (hdecomp : negativeAchievingEvent C S B0 Geometry0 r A0 =
      ⋃ i, negativeAchievingEvent C S (B i) (Geometry i) r (A i)) :
    ∃ i, 1 - (planarSignedUniformMeasure C).real
        (negativeAchievingEvent C S (B i) (Geometry i) r (A i)) ≤
      (1 - (planarSignedUniformMeasure C).real
        (negativeAchievingEvent C S B0 Geometry0 r A0)) ^
          ((Fintype.card ι : ℝ)⁻¹) := by
  have hdecompPos : positiveAchievingEvent C S B0 Geometry0 r A0 =
      ⋃ i, positiveAchievingEvent C S (B i) (Geometry i) r (A i) := by
    simp only [positiveAchievingEvent_eq_flippedNegative C hC,
      flippedNegativeAchievingEvent]
    rw [← Set.preimage_iUnion]
    exact congrArg (fun E : Set (SignedHom C) =>
      (signedHomNegEquiv C hC) ⁻¹' E) hdecomp
  simpa only [positiveAchieving_probability_eq_negative C hC] using
    exists_positiveAchieving_family_one_sub_le_rpow C S A0 B0 Geometry0 r
      A B Geometry hdecompPos

/-- An ordinary nonpositive crossing, the form of `A_i` in the bridging part
of Proposition 4.1. -/
def nonpositiveCrossingEvent {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (S A B : Set D) (r : D → D → Prop) :
    Set (SignedHom C) :=
  {h | Crossing S A B r (fun z => h.1.1 z ≤ 0)}

/-- Negative achieving paths persist when every height is decreased. -/
theorem decreasing_negativeAchievingEvent {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (S B : Set D) (Geometry : List D → Prop)
    (r : D → D → Prop) (A : Set D) :
    DecreasingEvent (negativeAchievingEvent C S B Geometry r A) := by
  intro x y hxy
  rintro ⟨γ, ⟨⟨hne, hhead, hlast, hmem, hchain⟩, hgeom⟩⟩
  refine ⟨γ, ⟨⟨hne, hhead, hlast, ?_, hchain⟩, hgeom⟩⟩
  intro z hz
  obtain ⟨hzS, hzneg⟩ := hmem z hz
  exact ⟨hzS, lt_of_le_of_lt (hxy z) hzneg⟩

/-- Nonpositive crossings are likewise downward closed. -/
theorem decreasing_nonpositiveCrossingEvent {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (S A B : Set D) (r : D → D → Prop) :
    DecreasingEvent (nonpositiveCrossingEvent C S A B r) := by
  intro x y hxy
  rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
  refine ⟨γ, hne, hhead, hlast, ?_, hchain⟩
  intro z hz
  obtain ⟨hzS, hznonpos⟩ := hmem z hz
  exact ⟨hzS, le_trans (hxy z) hznonpos⟩

/-- The exact real-power arithmetic used when a selected failure probability
is subdivided into eight further arcs. -/
theorem rpow_inv_eight_mul {p Cscale : ℝ} (hp : 0 ≤ p)
    (hCscale : 0 < Cscale) :
    (p ^ (Cscale⁻¹)) ^ ((8 : ℝ)⁻¹) = p ^ ((8 * Cscale)⁻¹) := by
  rw [← Real.rpow_mul hp]
  congr 1
  field_simp [ne_of_gt hCscale]

/-- **A single-arc consequence of DCHLRR's second square-root step.** If the
already selected achieving event `E` has failure at most `p^(1/C)`, every exact
eight-piece cover of its starting arc has a piece whose failure is at most
`p^(1/(8C))`.

The published proof needs this bound for every member of a specially chosen
ordered subdivision. The theorem does not construct that subdivision and does
not assert all eight bounds simultaneously. It proves the uniform-all-source
law estimate for the one selected member, using neither full RSW nor planar
blocking. -/
theorem exists_negativeAchieving_one_sub_le_rpow_eight
    {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    (S B : Set D) (Geometry : List D → Prop) (r : D → D → Prop)
    (A : Set D) (I : Fin 8 → Set D) (hcover : A = ⋃ i, I i)
    (p Cscale : ℝ) (hp : 0 ≤ p) (hCscale : 0 < Cscale)
    (hbase : 1 - p ^ (Cscale⁻¹) ≤ (planarSignedUniformMeasure C).real
      (negativeAchievingEvent C S B Geometry r A)) :
    ∃ i, 1 - p ^ ((8 * Cscale)⁻¹) ≤ (planarSignedUniformMeasure C).real
      (negativeAchievingEvent C S B Geometry r (I i)) := by
  obtain ⟨i, hi⟩ := exists_negativeAchieving_one_sub_le_rpow C hC
    S B Geometry r A I hcover
  have hfail : 1 - (planarSignedUniformMeasure C).real
      (negativeAchievingEvent C S B Geometry r A) ≤ p ^ (Cscale⁻¹) := by
    linarith
  have hnonneg : 0 ≤ 1 - (planarSignedUniformMeasure C).real
      (negativeAchievingEvent C S B Geometry r A) :=
    sub_nonneg.mpr measureReal_le_one
  have hraise := Real.rpow_le_rpow hnonneg hfail
    (by positivity : (0 : ℝ) ≤ (8 : ℝ)⁻¹)
  have hcard : ((Fintype.card (Fin 8) : ℝ)⁻¹) = (8 : ℝ)⁻¹ := by norm_num
  rw [hcard] at hi
  rw [rpow_inv_eight_mul hp hCscale] at hraise
  exact ⟨i, by linarith⟩

/-- The six-event intersection whose probability is estimated in (4.4). -/
def bridgePreparationEvent {α : Type*}
    (E1 E3 E5 E7 A1 A5 : Set α) : Set α :=
  E1 ∩ A1ᶜ ∩ E3 ∩ E5 ∩ A5ᶜ ∩ E7

/-- Measure subtraction in the exact form behind (3.7) and (4.4). -/
theorem measureReal_sub_two_le_preparation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (G A1 A5 : Set α) :
    μ.real G - μ.real A1 - μ.real A5 ≤
      μ.real (G ∩ A1ᶜ ∩ A5ᶜ) := by
  have hsub : G ⊆ (G ∩ A1ᶜ ∩ A5ᶜ) ∪ (A1 ∪ A5) := by
    intro x hx
    by_cases hx1 : x ∈ A1
    · exact Or.inr (Or.inl hx1)
    by_cases hx5 : x ∈ A5
    · exact Or.inr (Or.inr hx5)
    exact Or.inl ⟨⟨hx, hx1⟩, hx5⟩
  have hmono := measureReal_mono hsub (μ := μ)
  have hu := measureReal_union_le (μ := μ) (G ∩ A1ᶜ ∩ A5ᶜ) (A1 ∪ A5)
  have hA := measureReal_union_le (μ := μ) A1 A5
  linarith

/-- **The probability arithmetic in DCHLRR (4.4), printed page 23.**
`G` is `E1 ∩ E3 ∩ E5 ∩ E7`.  The hypotheses are the exact negation of the
(4.3) alternative and the separately obtained four-crossing joint lower
bound.  No conditional bridging estimate is used. -/
theorem one_third_pow_four_le_bridgePreparation
    {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C]
    (E1 E3 E5 E7 A1 A5 : Set (SignedHom C))
    (hfour : (planarSignedUniformMeasure C).real E1 ^ 4 ≤
      (planarSignedUniformMeasure C).real (E1 ∩ E3 ∩ E5 ∩ E7))
    (hnot43 : max ((planarSignedUniformMeasure C).real A1)
        ((planarSignedUniformMeasure C).real A5) ≤
      (1 / 3 : ℝ) * (planarSignedUniformMeasure C).real E1 ^ 4) :
    (1 / 3 : ℝ) * (planarSignedUniformMeasure C).real E1 ^ 4 ≤
      (planarSignedUniformMeasure C).real
        (bridgePreparationEvent E1 E3 E5 E7 A1 A5) := by
  have hA1 : (planarSignedUniformMeasure C).real A1 ≤
      (1 / 3 : ℝ) * (planarSignedUniformMeasure C).real E1 ^ 4 :=
    (le_max_left _ _).trans hnot43
  have hA5 : (planarSignedUniformMeasure C).real A5 ≤
      (1 / 3 : ℝ) * (planarSignedUniformMeasure C).real E1 ^ 4 :=
    (le_max_right _ _).trans hnot43
  have hsub := measureReal_sub_two_le_preparation
    (planarSignedUniformMeasure C) (E1 ∩ E3 ∩ E5 ∩ E7) A1 A5
  have hprep : bridgePreparationEvent E1 E3 E5 E7 A1 A5 =
      (E1 ∩ E3 ∩ E5 ∩ E7) ∩ A1ᶜ ∩ A5ᶜ := by
    ext x
    simp [bridgePreparationEvent]
    aesop
  rw [hprep]
  linarith

/-- A same-law derivation of the required four-way product bound using the
new downward signed-FKG theorem.  The paper's translated-domain comparison can
instead be supplied directly as `hfour` above. -/
theorem pow_four_le_four_inter_of_decreasing
    {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    (E1 E3 E5 E7 : Set (SignedHom C))
    (hE1 : DecreasingEvent E1) (hE3 : DecreasingEvent E3)
    (hE5 : DecreasingEvent E5) (hE7 : DecreasingEvent E7)
    (hprob3 : (planarSignedUniformMeasure C).real E1 ≤
      (planarSignedUniformMeasure C).real E3)
    (hprob5 : (planarSignedUniformMeasure C).real E1 ≤
      (planarSignedUniformMeasure C).real E5)
    (hprob7 : (planarSignedUniformMeasure C).real E1 ≤
      (planarSignedUniformMeasure C).real E7) :
    (planarSignedUniformMeasure C).real E1 ^ 4 ≤
      (planarSignedUniformMeasure C).real (E1 ∩ E3 ∩ E5 ∩ E7) := by
  let Es : Fin 4 → Set (SignedHom C) := ![E1, E3, E5, E7]
  have hEs : ∀ i ∈ (Finset.univ : Finset (Fin 4)), DecreasingEvent (Es i) := by
    intro i _
    fin_cases i <;> simp_all [Es]
  have hprod := planarSignedUniformMeasure_prod_le_inter_decreasing
    C hC Finset.univ Es hEs
  have hset : finiteInter Finset.univ Es = E1 ∩ E3 ∩ E5 ∩ E7 := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨⟨hx 0 (Finset.mem_univ 0), hx 1 (Finset.mem_univ 1)⟩,
        hx 2 (Finset.mem_univ 2)⟩, hx 3 (Finset.mem_univ 3)⟩
    · rintro ⟨⟨⟨hx0, hx1⟩, hx2⟩, hx3⟩ i _
      fin_cases i <;> simp_all [Es]
  rw [hset] at hprod
  have hprod4 : (planarSignedUniformMeasure C).real E1 *
      (planarSignedUniformMeasure C).real E3 *
      (planarSignedUniformMeasure C).real E5 *
      (planarSignedUniformMeasure C).real E7 ≤
        (planarSignedUniformMeasure C).real (E1 ∩ E3 ∩ E5 ∩ E7) := by
    simpa [Es, Fin.prod_univ_four] using hprod
  have hx : 0 ≤ (planarSignedUniformMeasure C).real E1 := measureReal_nonneg
  calc
    (planarSignedUniformMeasure C).real E1 ^ 4 =
        (planarSignedUniformMeasure C).real E1 *
        (planarSignedUniformMeasure C).real E1 *
        (planarSignedUniformMeasure C).real E1 *
        (planarSignedUniformMeasure C).real E1 := by ring
    _ ≤ (planarSignedUniformMeasure C).real E1 *
        (planarSignedUniformMeasure C).real E3 *
        (planarSignedUniformMeasure C).real E5 *
        (planarSignedUniformMeasure C).real E7 := by gcongr
    _ ≤ _ := hprod4

/-- The (4.4) conclusion with its four-way product estimate proved by downward
FKG on one actual source law. -/
theorem one_third_pow_four_le_bridgePreparation_of_decreasing
    {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    (E1 E3 E5 E7 A1 A5 : Set (SignedHom C))
    (hE1 : DecreasingEvent E1) (hE3 : DecreasingEvent E3)
    (hE5 : DecreasingEvent E5) (hE7 : DecreasingEvent E7)
    (hprob3 : (planarSignedUniformMeasure C).real E1 ≤
      (planarSignedUniformMeasure C).real E3)
    (hprob5 : (planarSignedUniformMeasure C).real E1 ≤
      (planarSignedUniformMeasure C).real E5)
    (hprob7 : (planarSignedUniformMeasure C).real E1 ≤
      (planarSignedUniformMeasure C).real E7)
    (hnot43 : max ((planarSignedUniformMeasure C).real A1)
        ((planarSignedUniformMeasure C).real A5) ≤
      (1 / 3 : ℝ) * (planarSignedUniformMeasure C).real E1 ^ 4) :
    (1 / 3 : ℝ) * (planarSignedUniformMeasure C).real E1 ^ 4 ≤
      (planarSignedUniformMeasure C).real
        (bridgePreparationEvent E1 E3 E5 E7 A1 A5) := by
  exact one_third_pow_four_le_bridgePreparation C E1 E3 E5 E7 A1 A5
    (pow_four_le_four_inter_of_decreasing C hC E1 E3 E5 E7
      hE1 hE3 hE5 hE7 hprob3 hprob5 hprob7) hnot43

end
end SquareIce.RaySpinka.DCHLRRArcSelection
