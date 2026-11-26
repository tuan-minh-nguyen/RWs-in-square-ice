import SquareIce.Probability.RaySpinkaSignedCrossingSign

/-!
# DCHLRR's sign-interlacing estimate and explicit Proposition 4.1 constant

This module proves two steps of DCHLRR Proposition 4.1 on the actual finite
uniform planar `SignedHom` law. First, if seven achieving-path events have
failure probability at most `q`, then the alternating sequence
`E, flip E, E, flip E, E, flip E, E` has probability at least `1 - 7q`.
The path predicate retains domain containment, both endpoint arcs, every
intermediate vertex, and an arbitrary geometric "achieving" condition.

Second, the last displayed inequality in the paper gives the explicit scale-free
constant `(1/172)^(8*C)`. The eight-arc selection, planar duality, and the
conditional `1/8` bridging estimate are not proved here and are not hidden in
these two declarations.

Primary source: Duminil-Copin--Harel--Laslier--Raoufi--Ray,
`1911.00092v2.pdf`, Section 4.1, printed pages 22--24, especially (4.2) and
the final inequality on page 24. Height flip is exact on `Bpos = ∅`, not an
independence assertion.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinka.DCHLRRInterlacing

open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SignedCrossingSign

noncomputable section

/-- A genuine crossing with an additional geometric predicate on the whole
path. Taking `Geometry := fun _ => True` recovers `Crossing`; taking a source
geometry index gives the achieving paths used in Proposition 4.1. -/
def IsAchievingPath {V : Type*} (S A B : Set V) (r : V → V → Prop)
    (P : V → Prop) (Geometry : List V → Prop) (γ : List V) : Prop :=
  IsCrossingPath S A B r P γ ∧ Geometry γ

/-- Existence of an achieving crossing. -/
def AchievingCrossing {V : Type*} (S A B : Set V) (r : V → V → Prop)
    (P : V → Prop) (Geometry : List V → Prop) : Prop :=
  ∃ γ : List V, IsAchievingPath S A B r P Geometry γ

/-- The event of a strict `h < 0` achieving crossing on the genuine signed
planar Hom space. -/
def negativeAchievingEvent {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (S B : Set D) (Geometry : List D → Prop)
    (r : D → D → Prop) (A : Set D) : Set (SignedHom C) :=
  {h | AchievingCrossing S A B r (fun z => h.1.1 z < 0) Geometry}

/-- The literal sign-flipped event: an achieving path on which `-h < 0`.
It is definitionally the preimage under the involution `h ↦ -h`. -/
def flippedNegativeAchievingEvent {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (hC : C.Bpos = ∅)
    (S B : Set D) (Geometry : List D → Prop)
    (r : D → D → Prop) (A : Set D) : Set (SignedHom C) :=
  (signedHomNegEquiv C hC) ⁻¹' negativeAchievingEvent C S B Geometry r A

/-- The flipped paths are precisely strict `h > 0` achieving paths. -/
theorem flippedNegativeAchievingEvent_eq_positive {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (hC : C.Bpos = ∅)
    (S B : Set D) (Geometry : List D → Prop)
    (r : D → D → Prop) (A : Set D) :
    flippedNegativeAchievingEvent C hC S B Geometry r A =
      {h | AchievingCrossing S A B r (fun z => 0 < h.1.1 z) Geometry} := by
  ext h
  simp only [flippedNegativeAchievingEvent, negativeAchievingEvent,
    Set.mem_preimage, Set.mem_ofPred_eq, AchievingCrossing, IsAchievingPath,
    IsCrossingPath]
  constructor <;> rintro ⟨γ, ⟨⟨hne, hhead, hlast, hmem, hchain⟩, hgeom⟩⟩
  · exact ⟨γ, ⟨⟨hne, hhead, hlast, fun z hz => by
      have hz' := (hmem z hz).2
      change -h.1.1 z < 0 at hz'
      exact ⟨(hmem z hz).1, by omega⟩, hchain⟩, hgeom⟩⟩
  · exact ⟨γ, ⟨⟨hne, hhead, hlast, fun z hz => by
      refine ⟨(hmem z hz).1, ?_⟩
      have hz' := (hmem z hz).2
      change -h.1.1 z < 0
      omega, hchain⟩, hgeom⟩⟩

/-- Exact equality, not just domination, of a strict crossing and its sign
flip under the source uniform Hom law. -/
theorem flippedNegativeAchieving_probability {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    (S B : Set D) (Geometry : List D → Prop)
    (r : D → D → Prop) (A : Set D) :
    (planarSignedUniformMeasure C).real
        (flippedNegativeAchievingEvent C hC S B Geometry r A) =
      (planarSignedUniformMeasure C).real
        (negativeAchievingEvent C S B Geometry r A) := by
  have hmap := map_planarSignedUniformMeasure_neg C hC
  have heq := congrArg (fun μ : Measure (SignedHom C) =>
    μ.real (negativeAchievingEvent C S B Geometry r A)) hmap
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete] at heq
  exact heq

/-- The seven alternating source events. Even zero-based indices are `h < 0`
paths and odd zero-based indices are their sign flips. -/
def SevenInterlacingEvents {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (hC : C.Bpos = ∅)
    (S B : Set D) (Geometry : List D → Prop) (r : D → D → Prop)
    (I : Fin 7 → Set D) : Fin 7 → Set (SignedHom C) :=
  fun k => if Even (k : ℕ) then
    negativeAchievingEvent C S B Geometry r (I k)
  else
    flippedNegativeAchievingEvent C hC S B Geometry r (I k)

/-- Their joint occurrence, with no independence or disjointness claim. -/
def SevenInterlacingJoint {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (hC : C.Bpos = ∅)
    (S B : Set D) (Geometry : List D → Prop) (r : D → D → Prop)
    (I : Fin 7 → Set D) : Set (SignedHom C) :=
  {h | ∀ k, h ∈ SevenInterlacingEvents C hC S B Geometry r I k}

/-- The joint event is exactly the intersection of the seven events. -/
theorem SevenInterlacingJoint_eq_iInter {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (hC : C.Bpos = ∅)
    (S B : Set D) (Geometry : List D → Prop) (r : D → D → Prop)
    (I : Fin 7 → Set D) :
    SevenInterlacingJoint C hC S B Geometry r I =
      ⋂ k, SevenInterlacingEvents C hC S B Geometry r I k := by
  ext h
  simp [SevenInterlacingJoint]

/-- Finite union bound in the `1 - card * q` form used by the paper. -/
theorem one_sub_card_mul_le_joint_probability {α ι : Type*} [Fintype ι]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (E : ι → Set α) (q : ℝ) (hmeas : ∀ k, MeasurableSet (E k))
    (hE : ∀ k, 1 - q ≤ μ.real (E k)) :
    1 - (Fintype.card ι : ℝ) * q ≤ μ.real {x | ∀ k, x ∈ E k} := by
  have hcompl : {x | ∀ k, x ∈ E k} = (⋃ k, (E k)ᶜ)ᶜ := by
    ext x
    simp
  rw [hcompl, measureReal_compl (MeasurableSet.iUnion fun k => (hmeas k).compl)]
  have hu : μ.real Set.univ = 1 := probReal_univ
  rw [hu]
  have hsum : μ.real (⋃ k, (E k)ᶜ) ≤ ∑ k, μ.real (E k)ᶜ :=
    measureReal_iUnion_fintype_le _
  have heach (k : ι) : μ.real (E k)ᶜ ≤ q := by
    rw [measureReal_compl (hmeas k), hu]
    linarith [hE k]
  have hsumq : (∑ k, μ.real (E k)ᶜ) ≤ ∑ _k : ι, q :=
    Finset.sum_le_sum (fun k _ => heach k)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsumq
  linarith

/-- **DCHLRR (4.2), exact source-law proof.** If all seven negative achieving
crossings have probability at least `1-q`, exact height-flip invariance gives
the same bound for the three interlaced positive crossings, and their joint
probability is at least `1-7q`. -/
theorem dchlrr_equation_4_2 {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    (S B : Set D) (Geometry : List D → Prop) (r : D → D → Prop)
    (I : Fin 7 → Set D) (q : ℝ)
    (hprob : ∀ k : Fin 7,
      1 - q ≤ (planarSignedUniformMeasure C).real
        (negativeAchievingEvent C S B Geometry r (I k))) :
    1 - 7 * q ≤ (planarSignedUniformMeasure C).real
      (SevenInterlacingJoint C hC S B Geometry r I) := by
  have hall (k : Fin 7) : 1 - q ≤ (planarSignedUniformMeasure C).real
      (SevenInterlacingEvents C hC S B Geometry r I k) := by
    unfold SevenInterlacingEvents
    split_ifs with hk
    · exact hprob k
    · rw [flippedNegativeAchieving_probability C hC S B Geometry r (I k)]
      exact hprob k
  simpa [SevenInterlacingJoint] using one_sub_card_mul_le_joint_probability
    (planarSignedUniformMeasure C)
    (SevenInterlacingEvents C hC S B Geometry r I) q
    (fun _ => MeasurableSet.of_discrete) hall

/-- A nonnegative horizontal `h ≥ 0` crossing, the event whose probability is
`p` in Proposition 4.1. -/
def horizontalNonnegativeEvent {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) (S A B : Set D) (r : D → D → Prop) :
    Set (SignedHom C) :=
  {h | Crossing S A B r (fun z => 0 ≤ h.1.1 z)}

/-- The polynomial consequence of the paper's final comparison.  The proof
uses the exact factorization
`(1-q)^4-(1-4q) = q^2*((q-2)^2+2)`, hence no small-`q` approximation. -/
theorem one_div_172_le_of_dchlrr_final {q : ℝ}
    (hfinal : 1 - 7 * q ≤ 1 - (1 / 24 : ℝ) * (1 - q) ^ 4) :
    (1 / 172 : ℝ) ≤ q := by
  have hfactor : 0 ≤ q ^ 2 * ((q - 2) ^ 2 + 2) :=
    mul_nonneg (sq_nonneg q) (by positivity)
  have hid : (1 - q) ^ 4 - (1 - 4 * q) = q ^ 2 * ((q - 2) ^ 2 + 2) := by
    ring
  nlinarith

/-- **Explicit scale-uniform constant for DCHLRR Proposition 4.1.**  If
`q = p^(1/(8*C))` satisfies the final inequality on printed page 24, then
`p ≥ (1/172)^(8*C)`.  This is an explicit consequence of the two inputs
above; no declaration that `n` is sufficiently large is needed. -/
theorem dchlrr_explicit_constant {p Cscale : ℝ} (hp : 0 ≤ p)
    (hCscale : 0 < Cscale)
    (hfinal : 1 - 7 * p ^ ((8 * Cscale)⁻¹) ≤
      1 - (1 / 24 : ℝ) * (1 - p ^ ((8 * Cscale)⁻¹)) ^ 4) :
    (1 / 172 : ℝ) ^ (8 * Cscale) ≤ p := by
  let q := p ^ ((8 * Cscale)⁻¹)
  have hq : (1 / 172 : ℝ) ≤ q :=
    one_div_172_le_of_dchlrr_final hfinal
  have ha : 0 < 8 * Cscale := mul_pos (by norm_num) hCscale
  have hraise := Real.rpow_le_rpow
    (by norm_num : (0 : ℝ) ≤ 1 / 172) hq ha.le
  have hqp : q ^ (8 * Cscale) = p := by
    dsimp [q]
    rw [← Real.rpow_mul hp, inv_mul_cancel₀ (ne_of_gt ha), Real.rpow_one]
  rw [hqp] at hraise
  exact hraise

/-- The explicit constant is strictly positive for every real `Cscale`. -/
theorem dchlrr_explicit_constant_pos (Cscale : ℝ) :
    0 < (1 / 172 : ℝ) ^ (8 * Cscale) :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- The source-law assembly of the two newly proved steps.  The hypotheses are
exactly the still-unproved eight-arc selection failure bound and the bridge
upper bound obtained in the paper from planar duality and the conditional
`1/8` estimate.  They are deliberately visible: this theorem does not claim
those inputs, but it does prove (4.2) and the final scale-only lower bound. -/
theorem dchlrr_proposition_4_1_of_arc_and_bridge_bounds
    {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    (S A B : Set D) (Geometry : List D → Prop) (rHorizontal rVertical : D → D → Prop)
    (I : Fin 7 → Set D) (Cscale : ℝ) (hCscale : 0 < Cscale)
    (hprob : ∀ k : Fin 7,
      1 - (planarSignedUniformMeasure C).real
          (horizontalNonnegativeEvent C S A B rHorizontal) ^ ((8 * Cscale)⁻¹) ≤
        (planarSignedUniformMeasure C).real
          (negativeAchievingEvent C S B Geometry rVertical (I k)))
    (hbridge : (planarSignedUniformMeasure C).real
        (SevenInterlacingJoint C hC S B Geometry rVertical I) ≤
      1 - (1 / 24 : ℝ) *
        (1 - (planarSignedUniformMeasure C).real
          (horizontalNonnegativeEvent C S A B rHorizontal) ^ ((8 * Cscale)⁻¹)) ^ 4) :
    (1 / 172 : ℝ) ^ (8 * Cscale) ≤
      (planarSignedUniformMeasure C).real
        (horizontalNonnegativeEvent C S A B rHorizontal) := by
  let p := (planarSignedUniformMeasure C).real
    (horizontalNonnegativeEvent C S A B rHorizontal)
  have hlower := dchlrr_equation_4_2 C hC S B Geometry rVertical I
    (p ^ ((8 * Cscale)⁻¹)) hprob
  have hfinal : 1 - 7 * p ^ ((8 * Cscale)⁻¹) ≤
      1 - (1 / 24 : ℝ) * (1 - p ^ ((8 * Cscale)⁻¹)) ^ 4 :=
    hlower.trans hbridge
  exact dchlrr_explicit_constant (measureReal_nonneg) hCscale hfinal

end
end SquareIce.RaySpinka.DCHLRRInterlacing
