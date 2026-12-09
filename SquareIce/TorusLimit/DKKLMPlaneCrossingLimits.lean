import SquareIce.TorusLimit.DKKLMPlaneSpinLimit
import SquareIce.TorusLimit.PartialCircuitExploredObstruction
import SquareIce.Components.O1SpinFlipSourceInput
import SquareIce.Probability.RaySpinkaLimitCoupling

set_option autoImplicit false

/-!
# Weak limits of the oriented crossing and arm events

The events depend on heights on a finite set even when the annulus has
real radii and the paths meet its boundaries inside diagonal edges.
Weak convergence of the unpinned spin laws therefore preserves their
exact probabilities.
-/

open scoped ENNReal
open Filter MeasureTheory ProbabilityTheory Set Topology
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

open InfiniteVolume OrderedRectangleCrossings Entropy M7 DKKLMPolarExplored UnpinnedDKKLM

noncomputable section

private lemma isClopen_planeHeight_event (S : Finset Lattice) (P : (Lattice → ℤ) → Prop)
    (hP : ∀ {h g : Lattice → ℤ}, (∀ z ∈ S, h z = g z) → (P h ↔ P g)) :
    IsClopen {s : PlaneSpinState | P (planeHeight s)} := by
  classical
  let extend (a : S → ℤ) (z : Lattice) := if hz : z ∈ S then a ⟨z, hz⟩ else 0
  let restriction (s : PlaneSpinState) (z : S) := planeHeight s z
  let profiles := {a : S → ℤ | P (extend a)}
  have hc : Continuous restriction := by
    apply continuous_pi
    intro z
    exact ((continuous_normalizedHeight_int z).comp continuous_fst).add
      ((continuous_of_discreteTopology : Continuous twoGaugeOffset).comp continuous_snd)
  have hset : {s : PlaneSpinState | P (planeHeight s)} = restriction ⁻¹' profiles := by
    ext s
    apply hP
    intro z hz
    simp only [restriction, extend, dif_pos hz]
  rw [hset]
  exact (isClopen_discrete profiles).preimage hc

/-- A signed ordered crossing family is a clopen event of the unpinned law. -/
theorem isClopen_planeHasOrderedCrossings (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) :
    IsClopen {s : PlaneSpinState | HasOrderedCrossings (planeHeight s) x n d sign m} := by
  apply isClopen_planeHeight_event (centeredFaceBox x (24 * n))
    (fun h => HasOrderedCrossings h x n d sign m)
  intro h g hagree
  apply hasOrderedCrossings_congr
  intro v hv
  exact hagree v (mem_centeredFaceBox_of_mem_crossingRectangle hv)

private lemma continuousNestedCircuit_congr_on_faces {h g : Lattice → ℤ}
    (x : ℝ × ℝ) (r R : ℝ) (s t : ℤ)
    (hEq : ∀ z ∈ armObservationFaces x R, h z = g z) :
    continuousNestedCircuit h x r R s t ↔ continuousNestedCircuit g x r R s t := by
  have transfer (u v : Lattice → ℤ)
      (huv : ∀ z ∈ armObservationFaces x R, u z = v z)
      (C : continuousNestedCircuit u x r R s t) : continuousNestedCircuit v x r R s t := by
    obtain ⟨γ, δ, hγ, hδ, ho, hi, hγA, hδA, hd, hx, hn⟩ := C
    have convert {κ : ℤ} {l : List Lattice} (hl : SignedAgreementCircuit u κ l)
        (hA : (agreementCircuitPolygon hl).boundary ⊆ realSquareAnnulus x r R) :
        SignedAgreementCircuit v κ l := by
      apply (signedAgreementCircuit_congr_of_evenSpin (h := u) (g := v) ?_).mp hl
      intro z hz _
      have hdist := (hA (toReal_mem_agreementCircuitPolygon_boundary_of_mem hl hz)).2
      have hmem := mem_armObservationFaces x R z
        (show squareDistance x ((z.1 : ℝ), (z.2 : ℝ)) ≤ R + 1 by
          have he : squareDistance x ((z.1 : ℝ), (z.2 : ℝ)) =
              max |(z.1 : ℝ) - x.1| |(z.2 : ℝ) - x.2| := by rfl
          rw [he]
          exact hdist.trans (by linarith))
      rw [evenSpin, evenSpin, huv z hmem]
    exact ⟨γ, δ, hγ, hδ, convert ho hγA, convert hi hδA, hγA, hδA, hd, hx, hn⟩
  exact ⟨transfer h g hEq, transfer g h (fun z hz => (hEq z hz).symm)⟩

private lemma continuousAgreementArmPairCount_congr_on_faces {h g : Lattice → ℤ}
    (x : ℝ × ℝ) {r R : ℝ} (hrR : r ≤ R)
    (hEq : ∀ z ∈ armObservationFaces x R, h z = g z) :
    continuousAgreementArmPairCount h x r R hrR =
      continuousAgreementArmPairCount g x r R hrR := by
  have hEvent (m : ℕ) : continuousAgreementArmEvent h x r R m ↔
      continuousAgreementArmEvent g x r R m :=
    hasContinuousAlternatingArms_congr_outerSquare hrR
      (signedContinuousAgreementTrace_congr 1 x R hEq)
      (signedContinuousAgreementTrace_congr (-1) x R hEq)
  apply Nat.le_antisymm
  · exact (continuousAgreementArmEvent_iff_le g x hrR _).mp ((hEvent _).mp
      ((continuousAgreementArmEvent_iff_le h x hrR _).mpr le_rfl))
  · exact (continuousAgreementArmEvent_iff_le h x hrR _).mp ((hEvent _).mpr
      ((continuousAgreementArmEvent_iff_le g x hrR _).mpr le_rfl))

/-- The full real-radius arm threshold, including the circuit defect at
threshold one, is clopen. -/
theorem isClopen_planeSignedK_threshold (x : ℝ × ℝ) {r R : ℝ}
    (hrR : r + 1 ≤ R - 1) (s t : ℤ) (m : ℕ) :
    IsClopen {a : PlaneSpinState | m ≤ continuousSignedK (planeHeight a) x r R hrR s t} := by
  classical
  apply isClopen_planeHeight_event (armObservationFaces x R ∪ armObservationFaces x (R - 1))
    (fun h => m ≤ continuousSignedK h x r R hrR s t)
  intro h g hEq
  have hc := continuousNestedCircuit_congr_on_faces (h := h) (g := g) x r R s t
    (fun z hz => hEq z (Finset.mem_union_left _ hz))
  have ha := continuousAgreementArmPairCount_congr_on_faces (h := h) (g := g) x hrR
    (fun z hz => hEq z (Finset.mem_union_right _ hz))
  simp only [continuousSignedK, ha]
  rw [if_congr hc rfl rfl]



private lemma zeroWindingPlaneSequence_real (k : ℕ) {A : Set PlaneSpinState}
    (hA : MeasurableSet A) :
    (zeroWindingPlaneSequence k : Measure PlaneSpinState).real A =
      (zeroWindingPMF (2 * (k + 1)) 1 le_rfl).toMeasure.real
        (zeroWindingPlaneOfState ⁻¹' A) := by
  change ((zeroWindingPMF (2 * (k + 1)) 1 le_rfl).map
    zeroWindingPlaneOfState).toMeasure.real A = _
  rw [Measure.real, Measure.real, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete hA]

/-- The real masses of any fixed clopen event of the unpinned spin law
converge along the actual zero-winding auxiliary measures. -/
theorem tendsto_zeroWinding_auxiliary_event (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    {A : Set PlaneSpinState} (hA : IsClopen A) :
    Tendsto (fun k => (zeroWindingPMF (2 * (k + 1)) 1 le_rfl).toMeasure.real
      (zeroWindingPlaneOfState ⁻¹' A)) atTop (𝓝 ((planeSpinLaw H.law : Measure PlaneSpinState).real A)) :=
  (RaySpinka.LimitCoupling.tendsto_measureReal_of_isClopen
    (tendsto_zeroWindingPlaneSequence H U) hA).congr
    (fun k => zeroWindingPlaneSequence_real k hA.1.measurableSet)

/-- Ordered crossing masses with the prescribed initial sign pass from the
actual zero-winding auxiliary measures to the canonical plane spin law. -/
theorem tendsto_zeroWinding_auxiliary_orderedCrossings (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (m : ℕ) :
    Tendsto (fun k => (zeroWindingPMF (2 * (k + 1)) 1 le_rfl).toMeasure.real
      {a | HasOrderedCrossings (gaugeHeight (includeZeroWinding a).1) x n d sign m}) atTop
      (𝓝 ((planeSpinLaw H.law : Measure PlaneSpinState).real
        {s | HasOrderedCrossings (planeHeight s) x n d sign m})) := by
  apply (tendsto_zeroWinding_auxiliary_event H U
    (isClopen_planeHasOrderedCrossings x n d sign m)).congr
  intro k
  rfl

/-- The same limit for the signed real-radius counter in DKKLM
Theorem 19.7. -/
theorem tendsto_zeroWinding_auxiliary_signedK (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1) (s t : ℤ) (m : ℕ) :
    Tendsto (fun k => (zeroWindingPMF (2 * (k + 1)) 1 le_rfl).toMeasure.real
      {a | m ≤ continuousSignedK (gaugeHeight (includeZeroWinding a).1) x r R hshift s t}) atTop
      (𝓝 ((planeSpinLaw H.law : Measure PlaneSpinState).real
        {a | m ≤ continuousSignedK (planeHeight a) x r R hshift s t})) := by
  apply (tendsto_zeroWinding_auxiliary_event H U
    (isClopen_planeSignedK_threshold x hshift s t m)).congr
  intro k
  rfl

private lemma planeHeight_rep_even (s : PlaneSpinState) :
    HeightRep s.1 (planeHeight s) ∧ Even (planeHeight s 0) := by
  refine ⟨heightRep_add_const (normalizedHeight_rep s.1) (twoGaugeOffset s.2), ?_⟩
  change Even (normalizedHeight s.1 0 + twoGaugeOffset s.2)
  rw [normalizedHeight_zero, zero_add]
  cases s.2 <;> simp [twoGaugeOffset]

/-- For Proposition 3.4 it suffices to prove eventual bounds on the actual
zero-winding auxiliary measures for the positive orientation. We obtain the
plane height, its arrow marginal, and the negative orientation from the
spin limit and gauge symmetry. -/
def sourceInput_of_eventual_zeroWindingBounds
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (D : StationaryModel) (hD : (H.law : Measure Environment) = D.π)
    (beta : ℝ) (hbeta : 0 < beta) (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hrect : ∀ (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ), 32 ≤ t →
      ∀ᶠ k in atTop, (zeroWindingPMF (2 * (k + 1)) 1 le_rfl).toMeasure.real
        {a | HasOrderedCrossings (gaugeHeight (includeZeroWinding a).1) x (crossingN t) d 1 (2 * m)}
        ≤ q ^ m)
    (harm : ∀ (x : ℝ × ℝ) (R r : ℝ) (m : ℕ), 4 ≤ r → r ≤ R / 2 →
      ∀ hshift : r + 1 ≤ R - 1,
        ∀ᶠ k in atTop, (zeroWindingPMF (2 * (k + 1)) 1 le_rfl).toMeasure.real
          {a | m ≤ continuousSignedK (gaugeHeight (includeZeroWinding a).1) x r R hshift 1 (-1)}
          ≤ Real.rpow (r / R) (beta * (m : ℝ) ^ 2)) :
    SourceInput D (planeSpinLaw H.law : Measure PlaneSpinState) Prod.fst planeHeight := by
  apply SourceInput.ofSpinFlip D _ Prod.fst planeHeight measurable_fst.aemeasurable
    ((map_fst_planeSpinLaw H.law).trans hD) (ae_of_all _ planeHeight_rep_even)
    beta hbeta q hq hq1 ?_ ?_ planeGaugeFlip planeGaugeFlip_involutive
    (measurePreserving_planeGaugeFlip_planeSpinLaw H.law) evenSpin_planeGaugeFlip
  · intro x t d m ht
    have h := le_of_tendsto
      (tendsto_zeroWinding_auxiliary_orderedCrossings H U x (crossingN t) d 1 (2 * m))
      (hrect x t d m ht)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h
  · intro x R r m hr hR hshift
    have h := le_of_tendsto (tendsto_zeroWinding_auxiliary_signedK H U x hshift 1 (-1) m)
      (harm x R r m hr hR hshift)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
