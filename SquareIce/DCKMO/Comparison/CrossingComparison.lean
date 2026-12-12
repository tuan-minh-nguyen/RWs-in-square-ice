import SquareIce.DCKMO.Comparison.EnlargedBoundary

set_option warningAsError true

/-!
# Crossing comparison on the enlarged boundary

We prove the same-domain high-height crossing comparison on the finite
uniform square-ice law at reference level zero. The exact enlarged boundary
is represented in the existing planar law by translating heights and the
crossing threshold by two.

Source: Duminil-Copin, Karrila, Manolescu and Oulamara, JEMS 26 (2024),
Proposition 2.6, DOI 10.4171/jems/1436.
-/

open scoped BigOperators
open MeasureTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.AbsoluteCrossingSelection

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.NonnegativeExactBoundary

noncomputable section

variable {D : Set Lattice} [Fintype D]
variable (X : NonnegativeExactBoundary D) [Admissible X.data]

private theorem sum_eventIndicator_subtype {α : Type*} [Fintype α]
    (E A : Set α) [Fintype E] :
    (∑ x : E, eventIndicator A x.1) = ∑ x : α, eventIndicator (A ∩ E) x := by
  classical
  calc
    _ = ∑ x ∈ Finset.univ.filter (· ∈ E), eventIndicator A x :=
      (Finset.sum_subtype _ (by simp) (eventIndicator A)).symm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ E <;> simp [eventIndicator, hx]

/-- The translated signed interval law gives exactly the original
absolute-profile probability conditioned on the least absolute boundary.
Both the event count and the size of the conditioning set are transported
by the equivalence of actual signed configurations. -/
theorem translatedMinimumAbsolute_probability (hD : OddParityPropagating D)
    (B' : Set D) (hB : X.B ⊆ B') (A : Set (AbsoluteHom X.data)) :
    let C' := translatedBoundaryData X B' (fun v => |raisedValue X v|)
      (fun v => le_abs_self (raisedValue X v))
    letI : Admissible C' := translatedBoundaryData_admissible X B' hB _ _ (by
      intro v hv
      rw [raisedValue_eq_on_boundary X v hv]
      exact abs_of_nonneg (X.nonneg v hv))
    (planarSignedUniformMeasure C').real
      ((fun g => absoluteOfSignedHom X.data
        ((translatedMinimumAbsoluteEquiv X hD B' hB).symm g).1) ⁻¹' A) =
      absoluteProbability X.data (A ∩ minimumAbsoluteEvent X B') /
        absoluteProbability X.data (minimumAbsoluteEvent X B') := by
  classical
  let C' := translatedBoundaryData X B' (fun v => |raisedValue X v|)
    (fun v => le_abs_self (raisedValue X v))
  let _ : Admissible C' := translatedBoundaryData_admissible X B' hB _ _ (by
    intro v hv
    rw [raisedValue_eq_on_boundary X v hv]
    exact abs_of_nonneg (X.nonneg v hv))
  dsimp only
  rw [planarSignedUniformMeasure_real, ← signedAbsoluteProbability_eq_absoluteProbability,
    ← signedAbsoluteProbability_eq_absoluteProbability]
  let E : Set (SignedHom X.data) :=
    absoluteOfSignedHom X.data ⁻¹' minimumAbsoluteEvent X B'
  let U : Set (SignedHom X.data) := absoluteOfSignedHom X.data ⁻¹' A
  let _ : Fintype E := Fintype.ofFinite E
  let e : E ≃ SignedHom C' := translatedMinimumAbsoluteEquiv X hD B' hB
  have hsum : (∑ g : SignedHom C',
      eventIndicator A (absoluteOfSignedHom X.data (e.symm g).1)) =
      ∑ h : E, eventIndicator U h.1 := by
    apply Fintype.sum_equiv e.symm
    intro g
    exact (eventIndicator_preimage _ _ _).symm
  have hcard : (Fintype.card E : ℝ) = ∑ h : SignedHom X.data, eventIndicator E h := by
    simpa [eventIndicator] using sum_eventIndicator_subtype E (Set.univ : Set (SignedHom X.data))
  have htotal : (Fintype.card (SignedHom X.data) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [eventIndicator_preimage]
  rw [hsum, ← Fintype.card_congr e, hcard, sum_eventIndicator_subtype E U]
  change (∑ h, eventIndicator (U ∩ E) h) / (∑ h, eventIndicator E h) =
    ((∑ h, eventIndicator (U ∩ E) h) / (Fintype.card (SignedHom X.data) : ℝ)) /
      ((∑ h, eventIndicator E h) / (Fintype.card (SignedHom X.data) : ℝ))
  rw [div_div_div_cancel_right₀ htotal]

/-- Signed crossing probability for the raised minimum on the enlarged
boundary, at the original threshold. The planar law's positive boundary
data are written in the translated height variable. -/
def raisedBoundaryCrossingProbability (B' : Set D) (hB : X.B ⊆ B')
    (S A B : Set D) (r : D → D → Prop) (k : ℤ) : ℝ :=
  let C := translatedBoundaryData X B' (raisedValue X) (fun _ => le_rfl)
  letI : Admissible C :=
    translatedBoundaryData_admissible X B' hB _ _ (fun _ _ => rfl)
  (planarSignedUniformMeasure C).real
    (posCrossingEvent S A B r (fun (g : SignedHom C) (v : D) => g.1.1 v) (k + 2))

/-- The translated positive crossing is contained in the absolute crossing
of the original heights, after transporting each configuration back through
the interval-law equivalence. -/
private lemma translated_posCrossing_subset (hD : OddParityPropagating D)
    (B' : Set D) (hB : X.B ⊆ B') (S A B : Set D) (r : D → D → Prop) (k : ℤ) :
    let C' := translatedBoundaryData X B' (fun v => |raisedValue X v|)
      (fun v => le_abs_self (raisedValue X v))
    posCrossingEvent S A B r (fun (g : SignedHom C') (v : D) => g.1.1 v) (k + 2) ⊆
      (fun g => absoluteOfSignedHom X.data
        ((translatedMinimumAbsoluteEquiv X hD B' hB).symm g).1) ⁻¹'
          profileCrossingEvent X.data S A B r k := by
  dsimp only
  rintro g ⟨γ, hne, hhead, hlast, hmem, hchain⟩
  refine ⟨γ, hne, hhead, hlast, ?_, hchain⟩
  intro v hv
  have hg : k + 2 ≤ g.1.1 v := (hmem v hv).2
  have hh : k ≤ g.1.1 v + -2 := by omega
  exact ⟨(hmem v hv).1, hh.trans (le_abs_self _)⟩

/-- On the same finite domain, the signed crossing probability for the exact
enlarged boundary is bounded by the absolute crossing probability for the
original boundary. -/
theorem raisedBoundaryCrossingProbability_le_absolute
    (hD : OddParityPropagating D) (B' : Set D) (hB : X.B ⊆ B')
    (S A B : Set D) (r : D → D → Prop) (k : ℤ) :
    raisedBoundaryCrossingProbability X B' hB S A B r k ≤
      absoluteProbability X.data (profileCrossingEvent X.data S A B r k) := by
  let C' := translatedBoundaryData X B' (fun v => |raisedValue X v|)
    (fun v => le_abs_self (raisedValue X v))
  let _ : Admissible C' := translatedBoundaryData_admissible X B' hB _ _ (by
    intro v hv
    rw [raisedValue_eq_on_boundary X v hv]
    exact abs_of_nonneg (X.nonneg v hv))
  let A' := profileCrossingEvent X.data S A B r k
  let G := posCrossingEvent S A B r (fun (h : PlanarHeight D) (v : D) => h.1 v) (k + 2)
  calc
    _ ≤ (planarSignedUniformMeasure C').real
        (posCrossingEvent S A B r (fun (g : SignedHom C') (v : D) => g.1.1 v) (k + 2)) := by
      unfold raisedBoundaryCrossingProbability
      rw [planarSignedUniformMeasure_real, planarSignedUniformMeasure_real]
      simp only [show ∀ (C : PlanarBoundaryData D) (g : SignedHom C),
        eventIndicator
            (posCrossingEvent S A B r (fun (h : SignedHom C) (v : D) => h.1.1 v) (k + 2)) g =
          eventIndicator G g.1 from fun C g =>
            eventIndicator_preimage (fun h : SignedHom C => h.1) G g]
      exact translatedMinimumBoundary_compare X B' hB (eventIndicator G)
        (monotone_eventIndicator (increasing_posCrossingEvent_planarHeight S A B r (k + 2)))
    _ ≤ (planarSignedUniformMeasure C').real
        ((fun g => absoluteOfSignedHom X.data
          ((translatedMinimumAbsoluteEquiv X hD B' hB).symm g).1) ⁻¹' A') :=
      measureReal_mono (translated_posCrossing_subset X hD B' hB S A B r k)
    _ = absoluteProbability X.data (A' ∩ minimumAbsoluteEvent X B') /
        absoluteProbability X.data (minimumAbsoluteEvent X B') :=
      translatedMinimumAbsolute_probability X hD B' hB A'
    _ ≤ _ := minimumAbsoluteEvent_conditional_le X B' A'
      (increasing_profileCrossingEvent X.data S A B r k)

/-- DCKMO Proposition 2.6 for ordinary crossings, in the same finite domain
at reference level zero and with uniform square-ice weights. -/
theorem raisedBoundaryAdjacentCrossingProbability_le_two_mul_pos
    (hD : OddParityPropagating D) (B' : Set D) (hB : X.B ⊆ B')
    (S A B : Set D) (k : ℤ) (hk : 0 < k) :
    raisedBoundaryCrossingProbability X B' hB S A B (planarGraph D).Adj k ≤
      2 * (planarSignedUniformMeasure X.data).real
        (posCrossingEvent S A B (planarGraph D).Adj
          (fun (h : SignedHom X.data) (v : D) => h.1.1 v) k) := by
  refine (raisedBoundaryCrossingProbability_le_absolute
    X hD B' hB S A B (planarGraph D).Adj k).trans ?_
  rw [← signedAbsoluteProbability_eq_absoluteProbability,
    ← planarSignedUniformMeasure_real_abs]
  exact signedAbsAdjacentCrossing_measureReal_le_two_mul_pos_of_nonneg_exact X S A B k hk

/-- If every crossing path meets the original boundary, the same comparison
holds with factor one. The path hypothesis only concerns paths from `A` to
`B` in `S`. -/
theorem raisedBoundaryAdjacentCrossingProbability_le_pos_of_boundary_contact
    (hD : OddParityPropagating D) (B' : Set D) (hB : X.B ⊆ B')
    (S A B : Set D) (k : ℤ) (hk : 0 < k)
    (hcontact : ∀ γ : List D, IsCrossingPath S A B (planarGraph D).Adj (fun _ => True) γ →
      ∃ b ∈ γ, b ∈ X.B) :
    raisedBoundaryCrossingProbability X B' hB S A B (planarGraph D).Adj k ≤
      (planarSignedUniformMeasure X.data).real
        (posCrossingEvent S A B (planarGraph D).Adj
          (fun (h : SignedHom X.data) (v : D) => h.1.1 v) k) := by
  refine (raisedBoundaryCrossingProbability_le_absolute
    X hD B' hB S A B (planarGraph D).Adj k).trans ?_
  rw [← signedAbsoluteProbability_eq_absoluteProbability,
    ← planarSignedUniformMeasure_real_abs]
  apply le_of_eq
  congr 1
  ext h
  constructor
  · rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
    obtain ⟨b, hbγ, hbB⟩ := hcontact γ
      ⟨hne, hhead, hlast, fun v hv => ⟨(hmem v hv).1, trivial⟩, hchain⟩
    have hbabs : k ≤ |h.1.1 b| := (hmem b hbγ).2
    have hbval := (X.signedCondition_data_iff h.1).mp h.2 b hbB
    have hbnonneg : 0 ≤ h.1.1 b := by
      rw [hbval]
      exact X.nonneg b hbB
    have hbpos : k ≤ h.1.1 b := by
      rwa [abs_of_nonneg hbnonneg] at hbabs
    have hstep {u v : D} (huv : (planarGraph D).Adj u v) :
        |h.1.1 u - h.1.1 v| < 2 * k := by
      rw [h.1.2.1 huv]
      omega
    exact ⟨γ, isCrossingPath_pos_of_abs_of_mem hk hstep
      ⟨hne, hhead, hlast, hmem, hchain⟩ b hbγ hbpos⟩
  · rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
    exact ⟨γ, hne, hhead, hlast,
      fun v hv => ⟨(hmem v hv).1, (hmem v hv).2.trans (le_abs_self _)⟩, hchain⟩

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing.NonnegativeExactBoundary
