import SquareIce.TorusLimit.OrderedRectangleCrossings
import SquareIce.TorusLimit.ZeroWindingFiniteDLR

/-!
# Fiberwise blocking input for the successive ordered-pair estimate

The finite both-zero-winding law is disintegrated over its actual exterior
height fibres.  A uniform blocking-mass estimate on every such fibre gives the
multiplied-through successive odd/even inequality, without dividing by a
conditional probability or assuming independence.

This is a reduction to a local partial-circuit estimate.  It does not prove
that estimate, identify the height law with the DKKLM E8 spin law, or construct
an ideal highest-path exploration.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.OrderedPairDecrement

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings

noncomputable section

/-- The ordered event read directly on a both-zero-winding torus configuration. -/
def torusOrderedCrossingEvent (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (m : ℕ) :
    Set (ZeroWindingEnvironment L) :=
  {ω | HasOrderedCrossingsOn (TorusSignedAgreementPath ω) x n d sign m}

/-- In the embedding range, the direct torus event is the literal preimage of
its full-plane ordered-event counterpart under the original periodic lift. -/
theorem torusOrderedCrossingEvent_eq_preimage {L : ℕ} [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (x : Lattice) (t : ℝ) (d : Fin 4)
    (sign : ℤ) (m : ℕ) (hL : 48 * crossingN t + 1 < L) :
    torusOrderedCrossingEvent L x (crossingN t) d sign m =
      (fun ω : ZeroWindingEnvironment L => periodicLift ω.1) ⁻¹'
        orderedCrossingEvent x t d sign m := by
  ext ω
  exact torusHasOrderedCrossings_iff ω x d sign m hL

/-- Exact total-probability normalization on exterior-height fibres.  The
weights on the right are the original atom masses, not new marginal laws. -/
theorem measureReal_zeroWinding_eq_sum_exteriorConditional (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (D : Set Lattice)
    (S : Set (ZeroWindingEnvironment L)) :
    (zeroWindingMeasure L).real S =
      ∑ ω : ZeroWindingEnvironment L,
        (zeroWindingExteriorConditionalLaw L D ω).toMeasure.real S *
          (zeroWindingMeasure L).real {ω} := by
  let μ := zeroWindingMeasure L
  let κ := fun ω : ZeroWindingEnvironment L =>
    (zeroWindingExteriorConditionalLaw L D ω).toMeasure
  have hDLR := zeroWindingMeasure_exteriorDLR L D
  have hmass : μ S = ∑ ω : ZeroWindingEnvironment L, κ ω S * μ {ω} := by
    calc
      μ S = (μ.bind κ) S := congrArg (fun ν : Measure _ => ν S) hDLR.symm
      _ = ∫⁻ ω, κ ω S ∂μ := Measure.bind_apply (by trivial) Measurable.of_discrete.aemeasurable
      _ = ∑ ω : ZeroWindingEnvironment L, κ ω S * μ {ω} := lintegral_fintype _
  rw [Measure.real, hmass, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro ω hω
    rw [ENNReal.toReal_mul]
    rfl
  · intro ω hω
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- Exact odd/even residual accounting after intersecting with an arbitrary
remote-event slot `E`. -/
theorem measureReal_odd_inter_eq_next_add_residual {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (O N E : Set α) (hNO : N ⊆ O) (hO : MeasurableSet O)
    (hN : MeasurableSet N) (hE : MeasurableSet E) :
    μ.real (O ∩ E) = μ.real (N ∩ E) + μ.real ((O ∩ E) \ N) := by
  have hdis : Disjoint (N ∩ E) ((O ∩ E) \ N) := by
    apply Set.disjoint_left.mpr
    intro a ha hb
    exact hb.2 ha.1
  have hunion : (N ∩ E) ∪ ((O ∩ E) \ N) = O ∩ E := by
    ext a
    constructor
    · rintro (ha | ha)
      · exact ⟨hNO ha.1, ha.2⟩
      · exact ha.1
    · intro ha
      by_cases h : a ∈ N
      · exact Or.inl ⟨h, ha.2⟩
      · exact Or.inr ⟨ha, h⟩
  calc
    μ.real (O ∩ E) = μ.real ((N ∩ E) ∪ ((O ∩ E) \ N)) := congrArg _ hunion.symm
    _ = μ.real (N ∩ E) + μ.real ((O ∩ E) \ N) :=
      measureReal_union hdis ((hO.inter hE).diff hN)

/-- A uniform protective-mass bound on every actual exterior-height fibre
implies the multiplied-through successive comparison.  The blocking set is
contained in the odd-prefix residual and meets the remote-event slot; it is
disjoint from the next even event.  No independence is used. -/
theorem zeroWinding_measureReal_next_le_of_fiberwise_block (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (D : Set Lattice)
    (O N E B : Set (ZeroWindingEnvironment L)) (δ : ℝ)
    (hNO : N ⊆ O) (hBE : B ⊆ O ∩ E) (hBN : Disjoint B N)
    (hlocal : ∀ ω : ZeroWindingEnvironment L,
      δ * (zeroWindingExteriorConditionalLaw L D ω).toMeasure.real (O ∩ E) ≤
        (zeroWindingExteriorConditionalLaw L D ω).toMeasure.real B) :
    (zeroWindingMeasure L).real (N ∩ E) ≤
      (1 - δ) * (zeroWindingMeasure L).real (O ∩ E) := by
  classical
  let μ := zeroWindingMeasure L
  let κ := fun ω : ZeroWindingEnvironment L =>
    (zeroWindingExteriorConditionalLaw L D ω).toMeasure
  have hglobal : δ * μ.real (O ∩ E) ≤ μ.real B := by
    calc
      δ * μ.real (O ∩ E) =
          ∑ ω : ZeroWindingEnvironment L,
            δ * (κ ω).real (O ∩ E) * μ.real {ω} := by
        rw [show μ.real (O ∩ E) = ∑ ω : ZeroWindingEnvironment L,
          (κ ω).real (O ∩ E) * μ.real {ω} from
            measureReal_zeroWinding_eq_sum_exteriorConditional L D (O ∩ E),
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ω hω
        ring
      _ ≤ ∑ ω : ZeroWindingEnvironment L, (κ ω).real B * μ.real {ω} := by
        apply Finset.sum_le_sum
        intro ω hω
        have hweight : 0 ≤ μ.real {ω} := ENNReal.toReal_nonneg
        calc
          δ * (κ ω).real (O ∩ E) * μ.real {ω} =
              μ.real {ω} * (δ * (κ ω).real (O ∩ E)) := by ring
          _ ≤ μ.real {ω} * (κ ω).real B :=
            mul_le_mul_of_nonneg_left (hlocal ω) hweight
          _ = (κ ω).real B * μ.real {ω} := by ring
      _ = μ.real B := (measureReal_zeroWinding_eq_sum_exteriorConditional L D B).symm
  have hBres : B ⊆ (O ∩ E) \ N := by
    intro ω hω
    exact ⟨hBE hω, fun hωN => Set.disjoint_left.mp hBN hω hωN⟩
  have hresidual : μ.real B ≤ μ.real ((O ∩ E) \ N) :=
    measureReal_mono hBres (measure_ne_top _ _)
  have haccounting : μ.real (O ∩ E) = μ.real (N ∩ E) + μ.real ((O ∩ E) \ N) :=
    measureReal_odd_inter_eq_next_add_residual μ O N E hNO trivial trivial trivial
  have hfinal : (1 - δ) * μ.real (O ∩ E) = μ.real (O ∩ E) - δ * μ.real (O ∩ E) := by
    ring
  rw [hfinal]
  linarith

/-- The exact successive ordered-pair reduction on the actual normalized
both-zero-winding torus law.  The sole probabilistic hypothesis is the local
blocking estimate on each exterior fibre, for a set already proved to block
the next even crossing event. -/
theorem zeroWinding_orderedPair_le_of_fiberwise_block (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (D : Set Lattice)
    (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ) (δ : ℝ)
    (E B : Set (ZeroWindingEnvironment L))
    (hL : 48 * crossingN t + 1 < L)
    (hBE : B ⊆ torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * j + 1) ∩ E)
    (hBN : Disjoint B (torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * (j + 1))))
    (hlocal : ∀ ω : ZeroWindingEnvironment L,
      δ * (zeroWindingExteriorConditionalLaw L D ω).toMeasure.real
          (torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * j + 1) ∩ E) ≤
        (zeroWindingExteriorConditionalLaw L D ω).toMeasure.real B) :
    (zeroWindingMeasure L).real
        (torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * (j + 1)) ∩ E) ≤
      (1 - δ) * (zeroWindingMeasure L).real
        (torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * j + 1) ∩ E) := by
  apply zeroWinding_measureReal_next_le_of_fiberwise_block L D _ _ E B δ _ hBE hBN hlocal
  intro ω hω
  apply (torusHasOrderedCrossings_iff ω x d 1 (2 * j + 1) hL).mpr
  apply HasOrderedCrossings.prefix (show 2 * j + 1 ≤ 2 * (j + 1) by omega)
  exact (torusHasOrderedCrossings_iff ω x d 1 (2 * (j + 1)) hL).mp hω

/-- The same reduction after the original periodic lift, for a measurable
remote event on full-plane environments. -/
theorem zeroWindingProbability_orderedPair_le_of_fiberwise_block (k : ℕ)
    (D : Set Lattice) (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ) (δ : ℝ)
    (E : Set Environment) (B : Set (ZeroWindingEnvironment (2 * (k + 1))))
    (hE : MeasurableSet E) (hL : 48 * crossingN t + 1 < 2 * (k + 1))
    (hBE : B ⊆ torusOrderedCrossingEvent (2 * (k + 1)) x (crossingN t) d 1
        (2 * j + 1) ∩ (fun ω : ZeroWindingEnvironment (2 * (k + 1)) => periodicLift ω.1) ⁻¹' E)
    (hBN : Disjoint B (torusOrderedCrossingEvent (2 * (k + 1)) x (crossingN t) d 1
        (2 * (j + 1))))
    (hlocal : ∀ ω : ZeroWindingEnvironment (2 * (k + 1)),
      δ * (zeroWindingExteriorConditionalLaw (2 * (k + 1)) D ω).toMeasure.real
          (torusOrderedCrossingEvent (2 * (k + 1)) x (crossingN t) d 1 (2 * j + 1) ∩
            (fun ω : ZeroWindingEnvironment (2 * (k + 1)) => periodicLift ω.1) ⁻¹' E) ≤
        (zeroWindingExteriorConditionalLaw (2 * (k + 1)) D ω).toMeasure.real B) :
    (zeroWindingProbability k : Measure Environment).real
        (orderedCrossingEvent x t d 1 (2 * (j + 1)) ∩ E) ≤
      (1 - δ) * (zeroWindingProbability k : Measure Environment).real
        (orderedCrossingEvent x t d 1 (2 * j + 1) ∩ E) := by
  let L := 2 * (k + 1)
  let lift := fun ω : ZeroWindingEnvironment L => periodicLift ω.1
  have hmap (m : ℕ) :
      zeroWindingFiniteVolumeMeasure L (orderedCrossingEvent x t d 1 m ∩ E) =
        zeroWindingMeasure L
          (torusOrderedCrossingEvent L x (crossingN t) d 1 m ∩ lift ⁻¹' E) := by
    unfold zeroWindingFiniteVolumeMeasure
    rw [Measure.map_apply (measurable_zeroWindingLift L)
      ((isClopen_orderedCrossingEvent x t d 1 m).2.measurableSet.inter hE)]
    rw [Set.preimage_inter]
    exact congrArg (fun S => zeroWindingMeasure L (S ∩ lift ⁻¹' E))
      (torusOrderedCrossingEvent_eq_preimage x t d 1 m hL).symm
  change (zeroWindingFiniteVolumeMeasure L).real
      (orderedCrossingEvent x t d 1 (2 * (j + 1)) ∩ E) ≤
    (1 - δ) * (zeroWindingFiniteVolumeMeasure L).real
      (orderedCrossingEvent x t d 1 (2 * j + 1) ∩ E)
  rw [Measure.real, Measure.real, hmap, hmap]
  exact zeroWinding_orderedPair_le_of_fiberwise_block L D x t d j δ
    (lift ⁻¹' E) B hL hBE hBN hlocal

end

end SquareIce.TorusLimit.OrderedPairDecrement
