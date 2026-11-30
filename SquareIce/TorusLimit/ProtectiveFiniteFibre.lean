import SquareIce.TorusLimit.E8PlanarConditionalTransport
import SquareIce.TorusLimit.AdaptivePolarFibre

set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# A nondegenerate finite protective-fibre count

This module constructs an actual period-32 square-ice state with a revealed
positive radius-twelve contour and a separate negative radius-eight circuit around
the same centre.  It proves the actual centre-surrounding, annulus, and
interior-support conditions and obtains a nonzero one-fibre ratio.  It is a
finite base case, not the uniform DKKLM (331) theorem.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre

open InfiniteVolume DKKLMPolarExplored GeometricPartialCircuit ProjectedSignedLaw
open SquareIce.PartialCircuitBlocking
open SquareIce.TorusLimit.AdaptiveStartSideBlocking
open SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary

noncomputable section

/-- Common centre of the explicit annulus and of the two diamonds. -/
def finiteSeed : Lattice := (16, 16)

/-- The radius-twelve selected-face diamond, closed by repeating its head. -/
def outerCircuit : List Lattice :=
  [(28, 16), (27, 17), (26, 18), (25, 19),
    (24, 20), (23, 21), (22, 22), (21, 23),
    (20, 24), (19, 25), (18, 26), (17, 27),
    (16, 28), (15, 27), (14, 26), (13, 25),
    (12, 24), (11, 23), (10, 22), (9, 21),
    (8, 20), (7, 19), (6, 18), (5, 17),
    (4, 16), (5, 15), (6, 14), (7, 13),
    (8, 12), (9, 11), (10, 10), (11, 9),
    (12, 8), (13, 7), (14, 6), (15, 5),
    (16, 4), (17, 5), (18, 6), (19, 7),
    (20, 8), (21, 9), (22, 10), (23, 11),
    (24, 12), (25, 13), (26, 14), (27, 15), (28, 16)]

/-- The concentric radius-eight selected-face diamond. -/
def innerCircuit : List Lattice :=
  [(24, 16), (23, 17), (22, 18), (21, 19),
    (20, 20), (19, 21), (18, 22), (17, 23),
    (16, 24), (15, 23), (14, 22), (13, 21),
    (12, 20), (11, 19), (10, 18), (9, 17),
    (8, 16), (9, 15), (10, 14), (11, 13),
    (12, 12), (13, 11), (14, 10), (15, 9),
    (16, 8), (17, 9), (18, 10), (19, 11),
    (20, 12), (21, 13), (22, 14), (23, 15), (24, 16)]

lemma outerCircuit_length : 5 ≤ outerCircuit.length := by
  norm_num [outerCircuit]

lemma innerCircuit_length : 5 ≤ innerCircuit.length := by
  norm_num [innerCircuit]

/-- All coordinates of both circuits have the margin required by the
canonical fundamental-square constructors. -/
lemma outerCircuit_mem_window : ∀ w ∈ outerCircuit,
    1 ≤ w.1 ∧ w.1 ≤ (32 : ℤ) - 2 ∧ 1 ≤ w.2 ∧ w.2 ≤ (32 : ℤ) - 2 := by
  intro w hw
  norm_num [outerCircuit] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma innerCircuit_mem_window : ∀ w ∈ innerCircuit,
    1 ≤ w.1 ∧ w.1 ≤ (32 : ℤ) - 2 ∧ 1 ≤ w.2 ∧ w.2 ≤ (32 : ℤ) - 2 := by
  intro w hw
  norm_num [innerCircuit] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma innerCircuit_annulus : CircuitInAnnulus finiteSeed 4 8 innerCircuit := by
  rw [CircuitInAnnulus, List.forall_iff_forall_mem]
  intro z hz
  norm_num [innerCircuit] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [mem_centeredFaceBox, finiteSeed, latticeRadius]

lemma outerCircuit_flatOdd :
    SignedAgreementCircuit flatOddHeight 1 outerCircuit := by
  norm_num [SignedAgreementCircuit, SignedAgreementPath, outerCircuit,
    AgreementDiagonal, flatOddHeight_apply, evenSpin, signPow,
    DiagonalAdjacent, EvenFace, Int.even_iff]

lemma innerCircuit_flatOdd :
    SignedAgreementCircuit flatOddHeight 1 innerCircuit := by
  norm_num [SignedAgreementCircuit, SignedAgreementPath, innerCircuit,
    AgreementDiagonal, flatOddHeight_apply, evenSpin, signPow,
    DiagonalAdjacent, EvenFace, Int.even_iff]

/-- One distinguished geometric plus label; the remaining outer vertices are
minus labels.  These are polar bookkeeping labels, not signed path premises. -/
def outerPlus : List Lattice := [(28, 16)]
def outerMinus : List Lattice := outerCircuit.drop 1

lemma outerPlus_subset : outerPlus ⊆ outerCircuit := by
  intro z hz
  norm_num [outerPlus] at hz
  subst z
  norm_num [outerCircuit]

lemma outerMinus_subset : outerMinus ⊆ outerCircuit := by
  intro z hz
  exact List.mem_of_mem_drop hz

lemma outerLabels_cover : ∀ z ∈ outerCircuit, z ∈ outerPlus ∨ z ∈ outerMinus := by
  intro z hz
  simp_all [outerPlus, outerMinus, outerCircuit]

lemma outerPlus_head : (28, 16) ∈ outerPlus := by simp [outerPlus]
lemma outerMinus_second : (27, 17) ∈ outerMinus := by
  norm_num [outerMinus, outerCircuit]
lemma outerSecond_not_plus : (27, 17) ∉ outerPlus := by
  norm_num [outerPlus]

/-- The canonical explored polar domain inside the outer radius-twelve contour. -/
noncomputable def outerDomain : PolarDomain 32 :=
  geometricPolarDomainOfCircuitWindow 32 (by decide) outerCircuit_flatOdd
    outerPlus outerMinus outerPlus_subset outerMinus_subset outerLabels_cover
    (28, 16) (27, 17) outerPlus_head outerMinus_second outerSecond_not_plus
    outerCircuit_mem_window

lemma outerDomain_interiorMargin : InteriorInFundamentalSquare outerDomain :=
  (circuitBoundaryGeometry_geometricPolarDomainOfCircuitWindow (L := 32) (by decide)
    outerCircuit_flatOdd outerPlus_subset outerMinus_subset outerLabels_cover
    (28, 16) (27, 17) outerPlus_head outerMinus_second outerSecond_not_plus
    outerCircuit_mem_window).1

lemma outerDomain_circuitBoundaryGeometry : CircuitBoundaryGeometry outerDomain outerCircuit :=
  (circuitBoundaryGeometry_geometricPolarDomainOfCircuitWindow (L := 32) (by decide)
    outerCircuit_flatOdd outerPlus_subset outerMinus_subset outerLabels_cover
    (28, 16) (27, 17) outerPlus_head outerMinus_second outerSecond_not_plus
    outerCircuit_mem_window).2

/-- Numerically indexed presentation of the outer Jordan polygon. -/
def outerPolygon : Pick.LatticePolygon where
  n := 48
  pos := by norm_num
  vert := fun i : ZMod 48 => outerCircuit.dropLast.get
    ⟨i.val, by simpa [outerCircuit] using i.val_lt⟩

/-- Numerically indexed presentation of the inner Jordan polygon. -/
def innerPolygon : Pick.LatticePolygon where
  n := 32
  pos := by norm_num
  vert := fun i : ZMod 32 => innerCircuit.dropLast.get
    ⟨i.val, by simpa [innerCircuit] using i.val_lt⟩

lemma outerPolygon_eq_circuit :
    outerPolygon = agreementCircuitPolygon outerCircuit_flatOdd := by
  have hlen : outerCircuit.dropLast.length = 48 := by norm_num [outerCircuit]
  unfold outerPolygon agreementCircuitPolygon closedListPolygon
  cases hlen
  rfl

lemma innerPolygon_eq_circuit :
    innerPolygon = agreementCircuitPolygon innerCircuit_flatOdd := by
  have hlen : innerCircuit.dropLast.length = 32 := by norm_num [innerCircuit]
  unfold innerPolygon agreementCircuitPolygon closedListPolygon
  cases hlen
  rfl

private lemma sum_zmod_eq_sum_fin (n : ℕ) [NeZero n] (f : ZMod n → ℤ) :
    (∑ j, f j) = ∑ i : Fin n, f (ZMod.finEquiv n i) :=
  (Equiv.sum_comp (ZMod.finEquiv n).toEquiv f).symm

lemma innerPolygon_winding_seed :
    innerPolygon.winding (Pick.toReal finiteSeed) = 1 := by
  rw [Pick.winding_toReal_eq, sum_zmod_eq_sum_fin]
  unfold innerPolygon
  dsimp only
  decide

lemma inner_seed_not_boundary :
    Pick.toReal finiteSeed ∉ innerPolygon.boundary := by
  apply Pick.not_mem_boundary_of_crossZ_ne
  intro j
  unfold innerPolygon
  dsimp only
  fin_cases j <;> decide

lemma inner_seed_inside :
    Pick.toReal finiteSeed ∈
      boundedComplementInterior (agreementCircuitPolygon innerCircuit_flatOdd) := by
  rw [mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple _)]
  rw [← innerPolygon_eq_circuit]
  exact ⟨inner_seed_not_boundary, by rw [innerPolygon_winding_seed]; norm_num⟩

/-- Every inner-circuit vertex is strictly inside the outer contour.  The
finite checks are the actual winding and off-boundary certificates, not a
coordinate-box proxy for the Jordan interior. -/
lemma innerCircuit_inside_outerDomain : ∀ z ∈ innerCircuit, outerDomain.Inside z := by
  intro z hz
  have hw := innerCircuit_mem_window z hz
  change Pick.toReal (vertexRep 32 (vertexMod 32 z)) ∈
    boundedComplementInterior (agreementCircuitPolygon outerCircuit_flatOdd)
  rw [vertexRep_vertexMod_of_coords 32 (by omega) (by omega) (by omega) (by omega)]
  rw [mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple _)]
  rw [← outerPolygon_eq_circuit]
  norm_num [innerCircuit] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · apply Pick.not_mem_boundary_of_crossZ_ne
      intro j
      unfold outerPolygon
      dsimp only
      fin_cases j <;> decide
    · rw [Pick.winding_toReal_eq, sum_zmod_eq_sum_fin]
      unfold outerPolygon
      dsimp only
      decide

lemma innerCircuit_support :
    InteriorObservationCircuitSupport outerDomain innerCircuit :=
  interiorObservationCircuitSupport_iff_inside.mpr innerCircuit_inside_outerDomain

/-- Positive spins everywhere except on the inner diamond's residue classes. -/
def finiteSpin (v : Vertex 32) : Bool := decide (vertexRep 32 v ∉ innerCircuit)

/-- The canonical one-Lipschitz height of that spin prescription. -/
noncomputable def finiteHeight : Lattice → ℤ := evenSpinHeight finiteSpin

lemma finiteHeight_zero : finiteHeight 0 = 0 := by
  simp [finiteHeight, evenSpinHeight, finiteSpin, innerCircuit, EvenFace, vertexMod,
    vertexRep, Prod.ext_iff]

lemma finiteHeight_add_horizontal (x : Lattice) :
    finiteHeight (x + (((32 : ℕ) : ℤ), 0)) = finiteHeight x := by
  have hn₁ : Even (((32 : ℕ) : ℤ)) := ⟨16, by norm_num⟩
  have hn₀ : Even (0 : ℤ) := ⟨0, by simp⟩
  have hmod : vertexMod 32 (x + (((32 : ℕ) : ℤ), 0)) = vertexMod 32 x := by
    norm_num [vertexMod]
    decide
  simp only [finiteHeight, evenSpinHeight]
  rw [evenFace_add_even_displacement hn₁ hn₀, hmod]

lemma finiteHeight_add_vertical (x : Lattice) :
    finiteHeight (x + (0, ((32 : ℕ) : ℤ))) = finiteHeight x := by
  have hn₁ : Even (((32 : ℕ) : ℤ)) := ⟨16, by norm_num⟩
  have hn₀ : Even (0 : ℤ) := ⟨0, by simp⟩
  have hmod : vertexMod 32 (x + (0, ((32 : ℕ) : ℤ))) = vertexMod 32 x := by
    norm_num [vertexMod]
    decide
  simp only [finiteHeight, evenSpinHeight]
  rw [evenFace_add_even_displacement hn₀ hn₁, hmod]

noncomputable def finiteTorusHeight : TorusHeight 32 where
  val := ⟨finiteHeight, finiteHeight_zero, evenSpinHeight_oneLipschitz finiteSpin⟩
  property x := ⟨finiteHeight_add_horizontal x, finiteHeight_add_vertical x⟩

noncomputable def finiteEnvironment : ZeroWindingEnvironment 32 :=
  zeroWindingEnvironmentOfHeight 32 finiteTorusHeight

noncomputable instance finiteEnvironmentNonempty : Nonempty (ZeroWindingEnvironment 32) :=
  ⟨finiteEnvironment⟩

/-- The actual square-ice auxiliary completion with all even agreements open. -/
noncomputable def finiteState : ZeroWindingState 32 :=
  squareIceAuxiliaryState (finiteEnvironment, false)

lemma twoGaugeHeight_finiteState : twoGaugeHeight finiteState.1 = finiteHeight := by
  change twoGaugeHeight (finiteEnvironment, false) = finiteHeight
  rw [twoGaugeHeight_false]
  unfold finiteEnvironment
  rw [zeroWindingHeight_environmentOfHeight]
  rfl

lemma inner_outer_disjoint : innerCircuit.Disjoint outerCircuit := by
  rw [List.disjoint_left]
  intro a ha hb
  norm_num [innerCircuit] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [outerCircuit] at hb

lemma finiteSpin_of_mem_outer (z : Lattice) (hz : z ∈ outerCircuit) :
    finiteSpin (vertexMod 32 z) = true := by
  simp only [finiteSpin, decide_eq_true_eq]
  rw [vertexRep_vertexMod_of_mem_window 32 hz outerCircuit_mem_window]
  exact fun hzi => List.disjoint_left.mp inner_outer_disjoint hzi hz

lemma finiteSpin_of_mem_inner (z : Lattice) (hz : z ∈ innerCircuit) :
    finiteSpin (vertexMod 32 z) = false := by
  simp [finiteSpin, vertexRep_vertexMod_of_mem_window 32 hz innerCircuit_mem_window, hz]

lemma evenSpin_finiteHeight_of_even {z : Lattice} (hz : EvenFace z) :
    evenSpin finiteHeight z = if finiteSpin (vertexMod 32 z) then 1 else -1 := by
  cases h : finiteSpin (vertexMod 32 z) <;>
    simp [finiteHeight, evenSpinHeight, hz, h, evenSpin, signPow]

lemma finiteState_outerCircuit :
    SignedAgreementCircuit (twoGaugeHeight finiteState.1) 1 outerCircuit := by
  rw [twoGaugeHeight_finiteState]
  apply (signedAgreementCircuit_congr_of_evenSpin
    (h := flatOddHeight) (g := finiteHeight) (fun z hz he => ?_)).mp outerCircuit_flatOdd
  rw [flatOdd_evenSpin_apply, evenSpin_finiteHeight_of_even he, finiteSpin_of_mem_outer z hz]
  rfl

lemma finiteState_innerCircuit :
    SignedAgreementCircuit (twoGaugeHeight finiteState.1) (-1) innerCircuit := by
  rw [twoGaugeHeight_finiteState]
  have hneg : SignedAgreementCircuit (fun z => flatOddHeight z + 2) (-1) innerCircuit :=
    SurroundingCircuitBridge.signedAgreementCircuit_add_two_neg innerCircuit_flatOdd
  apply (signedAgreementCircuit_congr_of_evenSpin
    (h := fun z => flatOddHeight z + 2) (g := finiteHeight) (fun z hz he => ?_)).mp hneg
  rw [evenSpin_add_two, flatOdd_evenSpin_apply, evenSpin_finiteHeight_of_even he,
    finiteSpin_of_mem_inner z hz]
  rfl

lemma finiteState_mem_support : finiteState ∈ (zeroWindingPMF 32 1 le_rfl).support := by
  rw [PMF.mem_support_iff, zeroWindingPMF_one_apply]
  rw [if_pos (show finiteState.2 = evenAgreements finiteState.1.1.1 from rfl)]
  exact ENNReal.inv_ne_zero.mpr
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))

lemma finiteState_mem_positiveBoundary :
    finiteState ∈ positiveBoundaryPreimage (L := 32) outerCircuit := by
  rw [positiveBoundaryPreimage_eq_actual]
  apply actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges
    (a := finiteState) (s := true) (γ := outerCircuit) (by decide)
  · simpa only [observationSign] using finiteState_outerCircuit
  · rfl

lemma finiteState_mem_negativeCircuit :
    finiteState ∈ negativeCircuitPreimage outerDomain finiteSeed 4 8 := by
  have hopen : actualOpenObservationCircuit finiteState false innerCircuit := by
    apply actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges
      (a := finiteState) (s := false) (γ := innerCircuit) (by decide)
    · simpa only [observationSign] using finiteState_innerCircuit
    · rfl
  have hroot : Pick.toReal finiteSeed ∈ boundedComplementInterior
      (signedCircuitPolygon innerCircuit innerCircuit_length) := by
    change Pick.toReal finiteSeed ∈
      boundedComplementInterior (agreementCircuitPolygon innerCircuit_flatOdd)
    exact inner_seed_inside
  exact ⟨innerCircuit, innerCircuit_length, hopen, innerCircuit_annulus,
    hroot, innerCircuit_support⟩

lemma finiteState_mem_polarFibre : finiteState ∈ polarExteriorFibre outerDomain finiteState :=
  ⟨fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- One supported atom simultaneously satisfies the positive conditioning and
centred negative-circuit events. -/
lemma finiteState_mem_both :
    finiteState ∈ positiveBoundaryPreimage (L := 32) outerCircuit ∩
      negativeCircuitPreimage outerDomain finiteSeed 4 8 :=
  ⟨finiteState_mem_positiveBoundary, finiteState_mem_negativeCircuit⟩

/-- A charged atom in two events bounds their normalized finite PMF ratio
from below.  This is a counting argument, with no artificial lower-bound
parameter supplied as a hypothesis. -/
theorem pmf_atom_le_event_ratio {α : Type*} [Fintype α]
    (μ : PMF α) (C K : Set α) (a : α) (haC : a ∈ C) (_haK : a ∈ K) :
    μ a ≤ μ.toOuterMeasure C / μ.toOuterMeasure K := by
  classical
  have hnum : μ a ≤ μ.toOuterMeasure C := by
    calc
      μ a = μ.toOuterMeasure {a} := (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ μ.toOuterMeasure C := measure_mono (Set.singleton_subset_iff.mpr haC)
  have hden : μ.toOuterMeasure K ≤ 1 := by
    calc
      μ.toOuterMeasure K ≤ μ.toOuterMeasure Set.univ := measure_mono (Set.subset_univ _)
      _ = ∑' x, μ x := by simp
      _ = 1 := μ.tsum_coe
  simpa using ENNReal.div_le_div hnum hden

/-- The explicit nonzero constant obtained from the supported witness. -/
noncomputable def finiteDelta : ℝ≥0∞ := zeroWindingPMF 32 1 le_rfl finiteState

lemma finiteDelta_eq_inverse_two_mul_card :
    finiteDelta = (2 * (Fintype.card (ZeroWindingEnvironment 32) : ℝ≥0∞))⁻¹ := by
  rw [finiteDelta, zeroWindingPMF_one_apply,
    if_pos (show finiteState.2 = evenAgreements finiteState.1.1.1 from rfl)]

lemma finiteDelta_pos : 0 < finiteDelta := by
  exact lt_of_le_of_ne bot_le (Ne.symm ((PMF.mem_support_iff _ _).mp finiteState_mem_support))

lemma finiteDelta_ne_top : finiteDelta ≠ ∞ := by
  exact PMF.apply_ne_top _ _

/-- The actual homogeneous-contour ratio is nonzero on this nondegenerate
finite geometry. -/
theorem finite_homogeneous_circuit_ratio_lower_bound :
    finiteDelta ≤
      (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
        (positiveBoundaryPreimage outerCircuit ∩
          negativeCircuitPreimage outerDomain finiteSeed 4 8) /
      (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
        (positiveBoundaryPreimage outerCircuit) :=
  pmf_atom_le_event_ratio _ _ _ finiteState finiteState_mem_both
    finiteState_mem_positiveBoundary

/-- The same count on the full exterior fibre of the reference state. -/
theorem finite_exterior_fibre_circuit_ratio_lower_bound :
    finiteDelta ≤
      (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
        (positiveBoundaryPreimage outerCircuit ∩
          (negativeCircuitPreimage outerDomain finiteSeed 4 8 ∩
            polarExteriorFibre outerDomain finiteState)) /
      (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
        (positiveBoundaryPreimage outerCircuit ∩ polarExteriorFibre outerDomain finiteState) := by
  apply pmf_atom_le_event_ratio
  · exact ⟨finiteState_mem_positiveBoundary,
      finiteState_mem_negativeCircuit, finiteState_mem_polarFibre⟩
  · exact ⟨finiteState_mem_positiveBoundary, finiteState_mem_polarFibre⟩

/-- The same positive lower bound as an exact finite `Nat.card` ratio on the
canonical planar fibre. -/
theorem finite_planar_count_ratio_lower_bound :
    finiteDelta ≤
      (Nat.card (PlanarConditionalTransport.squareIcePlanarState outerDomain_interiorMargin
        (finiteEnvironment, false) ⁻¹'
          (positiveBoundaryPreimage outerCircuit ∩
            negativeCircuitPreimage outerDomain finiteSeed 4 8)) : ℝ≥0∞) /
      (Nat.card (PlanarConditionalTransport.squareIcePlanarState outerDomain_interiorMargin
        (finiteEnvironment, false) ⁻¹' positiveBoundaryPreimage outerCircuit) : ℝ≥0∞) := by
  rw [← PlanarConditionalTransport.zeroWindingPMF_one_positiveBoundary_negativeCircuit_fibre_planar_probability
    outerDomain_interiorMargin (finiteEnvironment, false) outerCircuit finiteSeed 4 8]
  exact finite_exterior_fibre_circuit_ratio_lower_bound

lemma finite_exterior_fibre_conditioning_pos :
    0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
      (positiveBoundaryPreimage outerCircuit ∩ polarExteriorFibre outerDomain finiteState) := by
  have hatom : 0 < zeroWindingPMF 32 1 le_rfl finiteState := finiteDelta_pos
  have hsingle : zeroWindingPMF 32 1 le_rfl finiteState ≤
      (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
        (positiveBoundaryPreimage outerCircuit ∩ polarExteriorFibre outerDomain finiteState) := by
    calc
      zeroWindingPMF 32 1 le_rfl finiteState =
          (zeroWindingPMF 32 1 le_rfl).toOuterMeasure {finiteState} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ _ := measure_mono (Set.singleton_subset_iff.mpr
        (show finiteState ∈ positiveBoundaryPreimage (L := 32) outerCircuit ∩
          polarExteriorFibre outerDomain finiteState from
          ⟨finiteState_mem_positiveBoundary, finiteState_mem_polarFibre⟩))
  exact hatom.trans_le hsingle

/-- The positive atom as a nonnegative real for the adaptive consumers. -/
noncomputable def finiteDeltaNN : ℝ≥0 := finiteDelta.toNNReal

lemma coe_finiteDeltaNN : (finiteDeltaNN : ℝ≥0∞) = finiteDelta := by
  exact ENNReal.coe_toNNReal finiteDelta_ne_top

lemma finiteDeltaNN_pos : 0 < finiteDeltaNN := by
  rw [← ENNReal.coe_pos, coe_finiteDeltaNN]
  exact finiteDelta_pos

/-- Division-free real form of the exact full-exterior-fibre count. -/
theorem finite_exterior_fibre_circuit_mul_le :
    (finiteDeltaNN : ℝ) *
        (zeroWindingPMF 32 1 le_rfl).toMeasure.real
          (positiveBoundaryPreimage outerCircuit ∩ polarExteriorFibre outerDomain finiteState) ≤
      (zeroWindingPMF 32 1 le_rfl).toMeasure.real
        (positiveBoundaryPreimage outerCircuit ∩
          (negativeCircuitPreimage outerDomain finiteSeed 4 8 ∩
            polarExteriorFibre outerDomain finiteState)) := by
  apply SquareIceAdaptivePolarFibre.mul_measureReal_le_of_coe_nnreal_le_toOuterMeasure_div
    _ _ _ finiteDeltaNN finite_exterior_fibre_conditioning_pos
  rw [coe_finiteDeltaNN]
  exact finite_exterior_fibre_circuit_ratio_lower_bound

/-- The unread-edge prescription consisting exactly of squares which are
neither interior nor crossing. The remaining-edge hypothesis of (330) is
therefore satisfied by construction, rather than asserted. -/
def outerPrescribed : Set (Vertex 32) :=
  {q | ¬ (outerDomain.InsideSquare q ∨ outerDomain.CrossingSquare q)}

/-- Positive actual partial-circuit mass on the reference fibre. This is the
local protective numerator after the (329)--(330) comparison, with the
homogeneous input discharged above. No highest-crossing identification is
claimed for this particular exterior prescription. -/
theorem finite_partialNegativeCircuit_fibre_mul_le :
    (finiteDeltaNN : ℝ) *
        (zeroWindingPMF 32 1 le_rfl).toMeasure.real
          (positiveBoundaryPreimage outerCircuit ∩ polarExteriorFibre outerDomain finiteState) ≤
      (zeroWindingPMF 32 1 le_rfl).toMeasure.real
        (positiveBoundaryPreimage outerCircuit ∩
          (partialNegativeCircuitPreimage finiteSeed 4 8 outerPrescribed ∩
            polarExteriorFibre outerDomain finiteState)) := by
  have hS : ∀ q ∈ (∅ : Set (Vertex 32)),
      outerDomain.InsideSquare q ∨ outerDomain.CrossingSquare q := by
    intro q hq
    simp at hq
  have hJ : ∀ (q : Vertex 32) (u v : Lattice), u ∈ centeredFaceBox finiteSeed 8 →
      v ∈ centeredFaceBox finiteSeed 8 → ObservationEdge q u v → q ∉ outerPrescribed →
        outerDomain.InsideSquare q ∨ outerDomain.CrossingSquare q := by
    intro q u v _ _ _ hq
    exact not_not.mp hq
  have hc : (finiteDeltaNN : ℝ≥0∞) ≤
      (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
        (positiveBoundaryPreimage outerCircuit ∩
          negativeCircuitPreimage outerDomain finiteSeed 4 8) /
      (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
        (positiveBoundaryPreimage outerCircuit) := by
    rw [coe_finiteDeltaNN]
    exact finite_homogeneous_circuit_ratio_lower_bound
  have hpos : 0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
      (positiveBoundaryPreimage outerCircuit ∩
        (negativeBoundaryPreimage (∅ : Set (Vertex 32)) ∩
          polarExteriorFibre outerDomain finiteState)) := by
    simpa only [negativeBoundaryPreimage_empty, Set.univ_inter] using
      finite_exterior_fibre_conditioning_pos
  have h :=
    SquareIceAdaptivePolarFibre.zeroWindingPMF_one_partialNegativeCircuit_fibre_mul_le_of_homogeneous_bound
      (show Even 32 by decide) outerDomain_interiorMargin outerDomain_circuitBoundaryGeometry
      finiteSeed 4 8 (∅ : Set (Vertex 32)) outerPrescribed hS hJ finiteState finiteDeltaNN hc hpos
  simpa only [negativeBoundaryPreimage_empty, Set.univ_inter, Set.inter_univ] using h
end

end SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre
