import SquareIce.TorusLimit.E8PlanarHeightFibre
import SquareIce.TorusLimit.AdaptiveProtectiveCriterion
import SquareIce.TorusLimit.DKKLMCircuitBoundReduction
import SquareIce.TorusLimit.E8GeometricCircuitComparison

/-!
# Square-ice identification of adaptive height fibres and polar fibres

At square ice, the full auxiliary exterior fibre of a gauged both-zero
reference state is equivalent to the exterior-height fibre used by the
adaptive resampling kernel.  No planar-interior margin is needed: the origin
fixes the gauge and exterior even diagonals are fixed by exterior heights.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre

open SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary
open InfiniteVolume

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Direct support formula at square ice, stated for the canonical auxiliary
state with all even agreements open. -/
private theorem mem_support_zeroWindingPMF_one_iff'
    [Nonempty (ZeroWindingEnvironment L)] (b : ZeroWindingState L) :
    b ∈ (zeroWindingPMF L 1 le_rfl).support ↔ b = squareIceAuxiliaryState b.1 := by
  classical
  rw [PMF.mem_support_iff, zeroWindingPMF_one_apply]
  by_cases h : b.2 = evenAgreements b.1.1.1
  · exact iff_of_true (by
      rw [if_pos h]
      exact ENNReal.inv_ne_zero.mpr
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)))
      (Prod.ext rfl h)
  · rw [if_neg h]
    exact iff_of_false (not_not_intro rfl) (fun hb => h (congrArg Prod.snd hb))

/-- The canonical square-ice auxiliary state is charged. -/
private theorem squareIceAuxiliaryState_mem_support
    [Nonempty (ZeroWindingEnvironment L)] (ω : ZeroWindingEnvironment L) (g : Bool) :
    squareIceAuxiliaryState (ω, g) ∈ (zeroWindingPMF L 1 le_rfl).support :=
  (mem_support_zeroWindingPMF_one_iff' _).mpr rfl

/-- A full polar exterior fibre fixes the Boolean gauge, because the origin
is exterior. -/
private theorem gauge_eq_of_mem_polarExteriorFibre {D : PolarDomain L}
    {a b : ZeroWindingState L} (hb : b ∈ polarExteriorFibre D a) :
    b.1.2 = a.1.2 := by
  have h0 := hb.1 0 D.origin_outside
  rw [twoGaugeHeight_zero, twoGaugeHeight_zero] at h0
  cases hb' : b.1.2 <;> cases ha : a.1.2 <;> simp_all [twoGaugeOffset]

/-- Extending a common exterior height by the canonical square-ice auxiliary
set gives a member of the full polar exterior fibre. -/
private theorem squareIceAuxiliaryState_mem_polarExteriorFibre_of_sameExterior
    (D : PolarDomain L) (g : Bool) {ω η : ZeroWindingEnvironment L}
    (hη : SameZeroWindingExterior {x | D.Inside x} ω η) :
    squareIceAuxiliaryState (η, g) ∈
      polarExteriorFibre D (squareIceAuxiliaryState (ω, g)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x hx
    change (zeroWindingHeight η).1.1 x + twoGaugeOffset g =
      (zeroWindingHeight ω).1.1 x + twoGaugeOffset g
    rw [hη x hx]
  · intro q hq
    have hodd := oddFace_oddDiagonal (vertexRep L q)
    have hadj := oddDiagonal_adjacent_evenDiagonal (vertexRep L q)
    obtain ⟨h₁, h₂⟩ : ¬ D.Inside (evenDiagonal (vertexRep L q)).1 ∧
        ¬ D.Inside (evenDiagonal (vertexRep L q)).2 := by
      rcases not_and_or.mp hq with h | h
      · exact ⟨outside_of_adjacent_odd hadj.1.1 hodd.1 h,
          outside_of_adjacent_odd hadj.1.2 hodd.1 h⟩
      · exact ⟨outside_of_adjacent_odd hadj.2.1 hodd.2 h,
          outside_of_adjacent_odd hadj.2.2 hodd.2 h⟩
    have he (z : ZeroWindingEnvironment L) : q ∈ evenAgreements z.1 ↔
        twoGaugeHeight (z, g) (evenDiagonal (vertexRep L q)).1 =
          twoGaugeHeight (z, g) (evenDiagonal (vertexRep L q)).2 :=
      evenAgreements_iff_gaugeHeight
        (includeZeroWinding (squareIceAuxiliaryState (z, g))) q
    change q ∈ evenAgreements η.1 ↔ q ∈ evenAgreements ω.1
    rw [he η, he ω]
    simp only [twoGaugeHeight, hη _ h₁, hη _ h₂]

/-- Exact equivalence of the adaptive exterior-height fibre and the support
of a full square-ice polar exterior fibre. -/
noncomputable def zeroWindingExteriorFiberEquiv
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (g : Bool) (ω : ZeroWindingEnvironment L) :
    ZeroWindingExteriorFiber {x | D.Inside x} ω ≃
      ↥(polarExteriorFibre D (squareIceAuxiliaryState (ω, g)) ∩
        (zeroWindingPMF L 1 le_rfl).support) where
  toFun η := ⟨squareIceAuxiliaryState (η.1, g),
    squareIceAuxiliaryState_mem_polarExteriorFibre_of_sameExterior D g η.2,
    squareIceAuxiliaryState_mem_support η.1 g⟩
  invFun b := ⟨b.1.1.1, by
    intro x hx
    have hg : b.1.1.2 = g := gauge_eq_of_mem_polarExteriorFibre b.2.1
    have hp := b.2.1.1 x hx
    change (zeroWindingHeight b.1.1.1).1.1 x + twoGaugeOffset b.1.1.2 =
      (zeroWindingHeight ω).1.1 x + twoGaugeOffset g at hp
    rw [hg] at hp
    exact add_right_cancel hp⟩
  left_inv η := rfl
  right_inv b := by
    apply Subtype.ext
    have hb := (mem_support_zeroWindingPMF_one_iff' b.1).mp b.2.2
    have hg : b.1.1.2 = g := gauge_eq_of_mem_polarExteriorFibre b.2.1
    exact (congrArg (fun h => squareIceAuxiliaryState (b.1.1.1, h)) hg.symm).trans hb.symm

/-- The two fibre descriptions have exactly the same cardinality. -/
theorem card_zeroWindingExteriorFiber_eq
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (g : Bool) (ω : ZeroWindingEnvironment L) :
    Nat.card (ZeroWindingExteriorFiber {x | D.Inside x} ω) =
      Nat.card ↥(polarExteriorFibre D (squareIceAuxiliaryState (ω, g)) ∩
        (zeroWindingPMF L 1 le_rfl).support) :=
  Nat.card_congr (zeroWindingExteriorFiberEquiv D g ω)


end

end SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre

open SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary
open InfiniteVolume

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Canonical square-ice lift of an environment event at a fixed gauge. -/
def lift (g : Bool) (A : Set (ZeroWindingEnvironment L)) : Set (ZeroWindingState L) :=
  (fun η => squareIceAuxiliaryState (η, g)) '' A

/-- The fixed-gauge canonical lift is injective. -/
theorem lift_injective (g : Bool) :
    Function.Injective (fun η : ZeroWindingEnvironment L => squareIceAuxiliaryState (η, g)) := by
  intro ω η h
  exact congrArg (fun a : ZeroWindingState L => a.1.1) h

/-- Every canonically lifted state is in the square-ice support. -/
private theorem lift_subset_support [Nonempty (ZeroWindingEnvironment L)]
    (g : Bool) (A : Set (ZeroWindingEnvironment L)) :
    lift (L := L) g A ⊆ (zeroWindingPMF L 1 le_rfl).support := by
  rintro b ⟨η, hη, rfl⟩
  exact squareIceAuxiliaryState_mem_support η g

/-- Exact event-level equivalence.  The fixed-gauge lift cannot accidentally
identify environments outside the requested event with environments inside it. -/
noncomputable def zeroWindingExteriorFiberEventEquiv
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (g : Bool) (ω : ZeroWindingEnvironment L)
    (A : Set (ZeroWindingEnvironment L)) :
    {η : ZeroWindingExteriorFiber {x | D.Inside x} ω // η.1 ∈ A} ≃
      ↥((polarExteriorFibre D (squareIceAuxiliaryState (ω, g)) ∩
        (zeroWindingPMF L 1 le_rfl).support) ∩ lift g A) := by
  let e := zeroWindingExteriorFiberEquiv D g ω
  refine (e.subtypeEquiv fun η => ?_).trans
    (Equiv.Set.sep (polarExteriorFibre D (squareIceAuxiliaryState (ω, g)) ∩
      (zeroWindingPMF L 1 le_rfl).support) (fun b => b ∈ lift g A)).symm
  constructor
  · intro hη
    exact ⟨η.1, hη, rfl⟩
  · rintro ⟨ζ, hζA, hζ⟩
    have h := lift_injective g hζ
    simpa [h] using hζA

/-- Cardinality of an event on an adaptive fibre equals that of its canonical
lift intersected with the full polar support fibre. -/
theorem card_zeroWindingExteriorFiber_event_eq
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (g : Bool) (ω : ZeroWindingEnvironment L)
    (A : Set (ZeroWindingEnvironment L)) :
    Nat.card {η : ZeroWindingExteriorFiber {x | D.Inside x} ω // η.1 ∈ A} =
      Nat.card ↥((polarExteriorFibre D (squareIceAuxiliaryState (ω, g)) ∩
        (zeroWindingPMF L 1 le_rfl).support) ∩ lift g A) :=
  Nat.card_congr (zeroWindingExteriorFiberEventEquiv D g ω A)

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre

open SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary
open InfiniteVolume

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Every subset of the square-ice support has its actual cardinality times
one common atom mass. -/
private theorem zeroWindingPMF_one_outerMeasure_of_subset_support
    [Nonempty (ZeroWindingEnvironment L)] (A : Set (ZeroWindingState L))
    (hA : A ⊆ (zeroWindingPMF L 1 le_rfl).support) :
    (zeroWindingPMF L 1 le_rfl).toOuterMeasure A =
      (Nat.card A : ℝ≥0∞) * (2 * (Fintype.card (ZeroWindingEnvironment L) : ℝ≥0∞))⁻¹ := by
  classical
  let inst : Fintype A := Fintype.ofFinite _
  have h (b : A) : zeroWindingPMF L 1 le_rfl b.1 =
      (2 * (Fintype.card (ZeroWindingEnvironment L) : ℝ≥0∞))⁻¹ := by
    rw [zeroWindingPMF_one_apply, if_pos]
    exact congrArg Prod.snd ((mem_support_zeroWindingPMF_one_iff' _).mp (hA b.2))
  rw [PMF.toOuterMeasure_apply, ← tsum_subtype, tsum_fintype, Nat.card_eq_fintype_card]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact probability formula transporting an arbitrary event from the actual
adaptive exterior-height kernel to the normalized square-ice polar fibre. -/
theorem zeroWindingExteriorConditionalLaw_measureReal_eq
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (g : Bool) (ω : ZeroWindingEnvironment L)
    (A : Set (ZeroWindingEnvironment L)) :
    (zeroWindingExteriorConditionalLaw L {x | D.Inside x} ω).toMeasure.real A =
      (zeroWindingPMF L 1 le_rfl).toMeasure.real
          (polarExteriorFibre D (squareIceAuxiliaryState (ω, g)) ∩ lift g A) /
        (zeroWindingPMF L 1 le_rfl).toMeasure.real
          (polarExteriorFibre D (squareIceAuxiliaryState (ω, g))) := by
  classical
  let p := zeroWindingPMF L 1 le_rfl
  let F := polarExteriorFibre D (squareIceAuxiliaryState (ω, g))
  let K := ZeroWindingExteriorFiber {x | D.Inside x} ω
  let a : ℝ := ((2 * (Fintype.card (ZeroWindingEnvironment L) : ℝ≥0∞))⁻¹).toReal
  have hmeasureReal (S : Set (ZeroWindingState L)) :
      p.toMeasure.real S = (p.toOuterMeasure S).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (Set.toFinite S).measurableSet]
  have hF : p.toOuterMeasure F = p.toOuterMeasure (F ∩ p.support) := by
    apply p.toOuterMeasure_apply_eq_of_inter_support_eq
    rw [Set.inter_assoc, Set.inter_self]
  have hset : (F ∩ p.support) ∩ lift g A = F ∩ lift g A := by
    ext b
    constructor
    · exact fun hb => ⟨hb.1.1, hb.2⟩
    · intro hb
      exact ⟨⟨hb.1, lift_subset_support g A hb.2⟩, hb.2⟩
  have hnum : p.toMeasure.real (F ∩ lift g A) =
      (Nat.card {η : K // η.1 ∈ A} : ℝ) * a := by
    rw [hmeasureReal, ← hset,
      zeroWindingPMF_one_outerMeasure_of_subset_support _
        (Set.inter_subset_right.trans (lift_subset_support g A)),
      ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ← card_zeroWindingExteriorFiber_event_eq D g ω A]
  have hden : p.toMeasure.real F = (Nat.card K : ℝ) * a := by
    rw [hmeasureReal, hF,
      zeroWindingPMF_one_outerMeasure_of_subset_support _ Set.inter_subset_right,
      ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ← card_zeroWindingExteriorFiber_eq D g ω]
  have ha : 0 < a := by
    apply ENNReal.toReal_pos
    · exact ENNReal.inv_ne_zero.mpr
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))
    · exact ENNReal.inv_ne_top.mpr (mul_ne_zero (by norm_num) (by
        have h := Fintype.card_pos_iff.mpr
          (show Nonempty (ZeroWindingEnvironment L) from inferInstance)
        exact_mod_cast h.ne'))
  rw [zeroWindingExteriorConditionalLaw,
    SquareIce.TorusLimit.AdaptiveProtectiveCriterion.uniformRelationFiberLaw_measureReal_apply]
  change (Nat.card {η : K // η.1 ∈ A} : ℝ) / (Nat.card K : ℝ) = _
  rw [hnum, hden, mul_div_mul_right _ _ ha.ne']

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre

open SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary
open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.OrderedPairDecrement
open SquareIce.TorusLimit.AdaptiveStartSideBlocking

noncomputable section

variable {L : ℕ} [NeZero L]

/-- On any one actual adaptive fibre, the division-free protective inequality
is exactly the corresponding normalized mass inequality on the full square-ice
polar fibre. -/
theorem zeroWindingExterior_blocking_iff_squareIcePolar
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (g : Bool) (ω : ZeroWindingEnvironment L)
    (O E B : Set (ZeroWindingEnvironment L)) (δ : ℝ) :
    δ * (zeroWindingExteriorConditionalLaw L {x | D.Inside x} ω).toMeasure.real
        (O ∩ E) ≤
      (zeroWindingExteriorConditionalLaw L {x | D.Inside x} ω).toMeasure.real B ↔
    δ * (zeroWindingPMF L 1 le_rfl).toMeasure.real
        (polarExteriorFibre D (squareIceAuxiliaryState (ω, g)) ∩ lift g (O ∩ E)) ≤
      (zeroWindingPMF L 1 le_rfl).toMeasure.real
        (polarExteriorFibre D (squareIceAuxiliaryState (ω, g)) ∩ lift g B) := by
  classical
  let p := zeroWindingPMF L 1 le_rfl
  let F := polarExteriorFibre D (squareIceAuxiliaryState (ω, g))
  have hFpos : 0 < p.toMeasure.real F :=
    CircuitBoundReduction.pmf_measureReal_pos_of_toOuterMeasure_pos p F
      (zeroWindingPMF_one_exteriorFibre_pos D (ω, g))
  rw [zeroWindingExteriorConditionalLaw_measureReal_eq,
    zeroWindingExteriorConditionalLaw_measureReal_eq]
  change δ * (p.toMeasure.real (F ∩ lift g (O ∩ E)) / p.toMeasure.real F) ≤
    p.toMeasure.real (F ∩ lift g B) / p.toMeasure.real F ↔ _
  rw [← mul_div_assoc]
  exact div_le_div_iff_of_pos_right hFpos

/-- Canonical lifting preserves intersections, so the numerator for `O ∩ E`
can also be written using the two separately lifted events. -/
theorem lift_inter (g : Bool) (O E : Set (ZeroWindingEnvironment L)) :
    lift (L := L) g (O ∩ E) = lift g O ∩ lift g E := by
  ext b
  constructor
  · rintro ⟨ω, ⟨hωO, hωE⟩, rfl⟩
    exact ⟨⟨ω, hωO, rfl⟩, ⟨ω, hωE, rfl⟩⟩
  · rintro ⟨⟨ω, hωO, hω⟩, ⟨η, hηE, hη⟩⟩
    have hωη : ω = η := lift_injective g (hω.trans hη.symm)
    refine ⟨ω, ⟨hωO, ?_⟩, hω⟩
    simpa [hωη] using hηE

/-- Final consumer of the actual stable-adaptive ordered-pair decrement.  Its
remaining local hypothesis is stated wholly on the supplied full polar
fibres; the theorem performs the exact square-ice transport and supplies the
result to `AdaptiveOrderedPairDecrement`, with both windings still zero. -/
theorem zeroWinding_orderedPair_le_of_stableAdaptive_squareIcePolar
    [Nonempty (ZeroWindingEnvironment L)] {ι : Type*}
    (summary : ZeroWindingEnvironment L → ι) (domain : ι → Set Lattice)
    (hτ : AdaptiveZeroWindingObservationRule summary domain)
    (D : ZeroWindingEnvironment L → PolarDomain L) (g : Bool)
    (hD : ∀ ω, domain (summary ω) = {x | (D ω).Inside x})
    (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ) (δ : ℝ)
    (E B : Set (ZeroWindingEnvironment L))
    (hL : 48 * crossingN t + 1 < L)
    (hBE : B ⊆ torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * j + 1) ∩ E)
    (hBN : Disjoint B (torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * (j + 1))))
    (hlocal : ∀ ω : ZeroWindingEnvironment L,
      δ * (zeroWindingPMF L 1 le_rfl).toMeasure.real
          (polarExteriorFibre (D ω) (squareIceAuxiliaryState (ω, g)) ∩
            lift g (torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * j + 1) ∩ E)) ≤
        (zeroWindingPMF L 1 le_rfl).toMeasure.real
          (polarExteriorFibre (D ω) (squareIceAuxiliaryState (ω, g)) ∩ lift g B)) :
    (zeroWindingMeasure L).real
        (torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * (j + 1)) ∩ E) ≤
      (1 - δ) * (zeroWindingMeasure L).real
        (torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * j + 1) ∩ E) := by
  apply SquareIce.TorusLimit.AdaptiveOrderedPairDecrement.zeroWinding_orderedPair_le_of_stableAdaptive_fiberwise_block
    summary domain hτ x t d j δ E B hL hBE hBN
  intro ω
  have h := (zeroWindingExterior_blocking_iff_squareIcePolar
    (D ω) g ω _ E B δ).mpr (hlocal ω)
  rwa [← hD ω] at h

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre

open scoped NNReal
open SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary
open InfiniteVolume
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit

noncomputable section

/-- Convert an `ENNReal` conditional lower bound with a nonnegative real
constant to the division-free real inequality used by the decrement. -/
theorem mul_measureReal_le_of_coe_nnreal_le_toOuterMeasure_div
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF α) (C P : Set α) (δ : ℝ≥0)
    (hC : 0 < μ.toOuterMeasure C)
    (hbound : (δ : ℝ≥0∞) ≤ μ.toOuterMeasure P / μ.toOuterMeasure C) :
    (δ : ℝ) * μ.toMeasure.real C ≤ μ.toMeasure.real P := by
  classical
  have hCreal : 0 < μ.toMeasure.real C :=
    CircuitBoundReduction.pmf_measureReal_pos_of_toOuterMeasure_pos μ C hC
  apply (le_div_iff₀ hCreal).mp
  have hfinite : μ.toOuterMeasure P / μ.toOuterMeasure C ≠ ∞ :=
    ENNReal.div_ne_top (CircuitBoundReduction.pmf_toOuterMeasure_ne_top μ P) hC.ne'
  have hreal := ENNReal.toReal_mono hfinite hbound
  have hmeasureReal (S : Set α) : μ.toMeasure.real S = (μ.toOuterMeasure S).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (Set.toFinite S).measurableSet]
  rw [hmeasureReal, hmeasureReal]
  simpa only [ENNReal.coe_toReal, ENNReal.toReal_div] using hreal

variable {L : ℕ} [NeZero L]

/-- Direct consumer of the supplied geometric full-exterior-fibre comparison.
The input `hcircuit` is precisely the remaining homogeneous-boundary circuit
lower bound from (331), now at square ice and with an `ℝ≥0` constant. -/
theorem zeroWindingPMF_one_partialNegativeCircuit_fibre_mul_le_of_homogeneous_bound
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L} {γ : List Lattice}
    (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (G : CircuitBoundaryGeometry D γ) (seed : Lattice) (r R : ℕ)
    (S J : Set (Vertex L))
    (hS : ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q)
    (hJ : ∀ (q : Vertex L) (u v : Lattice), u ∈ centeredFaceBox seed R →
      v ∈ centeredFaceBox seed R → ObservationEdge q u v → q ∉ J →
        D.InsideSquare q ∨ D.CrossingSquare q)
    (a : ZeroWindingState L) (δ : ℝ≥0) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let U := negativeCircuitPreimage D seed r R
    let V := partialNegativeCircuitPreimage seed r R J
    let B := negativeBoundaryPreimage S
    let F := polarExteriorFibre D a
    (δ : ℝ≥0∞) ≤ p (Q ∩ U) / p Q →
      0 < p (Q ∩ (B ∩ F)) →
        (δ : ℝ) * (zeroWindingPMF L 1 le_rfl).toMeasure.real (Q ∩ (B ∩ F)) ≤
          (zeroWindingPMF L 1 le_rfl).toMeasure.real (Q ∩ ((V ∩ B) ∩ F)) := by
  dsimp only
  intro hcircuit hpos
  apply mul_measureReal_le_of_coe_nnreal_le_toOuterMeasure_div _ _ _ δ hpos
  exact hcircuit.trans
    (zeroWindingPMF_positiveBoundary_partialNegativeCircuit_fibre_comparison
      hL hD G 1 le_rfl seed r R S J hS hJ a hpos)

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre

open scoped NNReal
open SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary
open InfiniteVolume
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Checked composition of the supplied geometric circuit comparison with the
actual adaptive exterior kernel.  `hconditioning` and `hprotective` are the
precise event identifications still to be supplied by the highest-crossing
construction; neither an unsupported fibre nor an unproved (331) is inserted. -/
theorem zeroWindingExterior_blocking_of_partialNegativeCircuit_fibre
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L} {γ : List Lattice}
    (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (G : CircuitBoundaryGeometry D γ) (seed : Lattice) (r R : ℕ)
    (S J : Set (Vertex L))
    (hS : ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q)
    (hJ : ∀ (q : Vertex L) (u v : Lattice), u ∈ centeredFaceBox seed R →
      v ∈ centeredFaceBox seed R → ObservationEdge q u v → q ∉ J →
        D.InsideSquare q ∨ D.CrossingSquare q)
    (g : Bool) (ω : ZeroWindingEnvironment L)
    (O E P : Set (ZeroWindingEnvironment L)) (δ : ℝ≥0) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let U := negativeCircuitPreimage D seed r R
    let V := partialNegativeCircuitPreimage seed r R J
    let B := negativeBoundaryPreimage S
    let F := polarExteriorFibre D (squareIceAuxiliaryState (ω, g))
    (δ : ℝ≥0∞) ≤ p (Q ∩ U) / p Q →
      0 < p (Q ∩ (B ∩ F)) →
      Q ∩ (B ∩ F) = F ∩ lift g (O ∩ E) →
      Q ∩ ((V ∩ B) ∩ F) = F ∩ lift g P →
        (δ : ℝ) *
            (zeroWindingExteriorConditionalLaw L {x | D.Inside x} ω).toMeasure.real
              (O ∩ E) ≤
          (zeroWindingExteriorConditionalLaw L {x | D.Inside x} ω).toMeasure.real P := by
  dsimp only
  intro hcircuit hpos hconditioning hprotective
  apply (zeroWindingExterior_blocking_iff_squareIcePolar D g ω O E P (δ : ℝ)).mpr
  have h :=
    zeroWindingPMF_one_partialNegativeCircuit_fibre_mul_le_of_homogeneous_bound
      hL hD G seed r R S J hS hJ (squareIceAuxiliaryState (ω, g)) δ hcircuit hpos
  rwa [hconditioning, hprotective] at h

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre
