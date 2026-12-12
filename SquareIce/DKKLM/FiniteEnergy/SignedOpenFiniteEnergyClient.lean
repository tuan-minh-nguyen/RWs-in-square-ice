import SquareIce.DKKLM.FiniteEnergy.SignedOpenFiniteEnergy
import SquareIce.TorusLimit.ProjectedSignedLaw

/-!
# Fixed-coordinate finite-energy clients for the signed E8 projection

This module instantiates the finite-cylinder dual-Ising bound on the actual
canonical signed joint weight and on its duplicate-free projected version.
The opening parameters are the literal negative signed couplings.  They may
be zero, the global inverse weight, or one after revealing edges; no constant
is substituted on an incompatible sign fibre.

The conclusions are fixed-even-spin and fixed-positive-coordinate bounds.
They are not a both-zero-winding, full-plane, or scale-uniform circuit
probability theorem.  Summing those bounds over the changing exterior and
constructing the required circuit remains separate work.
-/

set_option warningAsError true

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw

variable {L : ℕ} [NeZero L]

/-- The signed-joint mass on one fixed even-spin/positive-coordinate fibre
whose negative coordinates are open on every edge of `K`. -/
noncomputable def jointNegativeOpenFibreMass (hL : Even L) (c : ℝ)
    (R : EvenSpinReveal L) (Qplus Qminus : Finset (Vertex L))
    (τ bp : Vertex L → Bool) (K : Finset (Vertex L)) : ℝ := by
  classical
  exact ∑ bm ∈ allOpen K, torusSignedJointWeight hL c R.spinSupport R.edgeSupport
    Qplus Qminus R.spinValue (τ, bp, bm)

/-- The duplicate-free projected mass on the same fixed-coordinate fibre. -/
noncomputable def projectedNegativeOpenFibreMass (hL : Even L) (c : ℝ)
    (R : EvenSpinReveal L) (τ bp : Vertex L → Bool) (K : Finset (Vertex L)) : ℝ := by
  classical
  exact ∑ bm ∈ allOpen K, projectedTorusSignedJointWeight hL c R (τ, bp, bm)

/-- Exact finite-cylinder lower bound on one fixed-coordinate signed-joint
fibre.  Its constant is the product of the literal negative couplings. -/
theorem prod_negativeCoupling_mul_jointMass_zero_le_jointMass
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (Qplus Qminus : Finset (Vertex L))
    (τ bp : Vertex L → Bool) (K : Finset (Vertex L)) :
    (∏ q ∈ K, torusSignedCoupling false R.edgeSupport Qminus c⁻¹ τ q) *
        jointNegativeOpenFibreMass hL c R Qplus Qminus τ bp ∅ ≤
      jointNegativeOpenFibreMass hL c R Qplus Qminus τ bp K := by
  classical
  let u := fun x => (torusOddDiagonal hL x).1
  let v := fun x => (torusOddDiagonal hL x).2
  let a := torusSignedCoupling false R.edgeSupport Qminus c⁻¹ τ
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hr : c⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr hc0, inv_le_one_of_one_le₀ hc⟩
  have ha₀ (e : Vertex L) : 0 ≤ a e :=
    (torusSignedCoupling_mem_Icc false R.edgeSupport Qminus c⁻¹ hr τ).1 e
  have ha₁ (e : Vertex L) : a e ≤ 1 :=
    (torusSignedCoupling_mem_Icc false R.edgeSupport Qminus c⁻¹ hr τ).2 e
  have hbase := prod_coupling_mul_partition_le_openWeight u v a ha₀ ha₁ K
  have hplus : 0 ≤ torusPlusDualIsingWeight hL c R.edgeSupport Qplus τ bp :=
    torusPlusDualIsingWeight_nonneg hL hc R.edgeSupport Qplus τ bp
  have hscale : 0 ≤ c ^ (spinEvenAgreements τ).card *
      torusPlusDualIsingWeight hL c R.edgeSupport Qplus τ bp :=
    mul_nonneg (pow_nonneg hc0 _) hplus
  have hscaled := mul_le_mul_of_nonneg_left hbase hscale
  by_cases hτ : ∀ x ∈ R.spinSupport, τ x = R.spinValue x
  · change (∏ q ∈ K, a q) * jointNegativeOpenFibreMass hL c R Qplus Qminus τ bp ∅ ≤
      jointNegativeOpenFibreMass hL c R Qplus Qminus τ bp K
    simp only [jointNegativeOpenFibreMass, allOpen_empty]
    simp_rw [torusSignedJointWeight, if_pos hτ, signedProductWeight]
    simp only [openWeight] at hscaled
    rw [isingPartition_eq_sum_dualIsingWeight] at hscaled
    simp only [torusMinusDualIsingWeight]
    simp only [Finset.mul_sum] at hscaled ⊢
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hscaled
  · simp only [jointNegativeOpenFibreMass, allOpen_empty]
    simp_rw [torusSignedJointWeight, if_neg hτ]
    simp

/-- The same bound on the exact range of the projected signed E8 law. -/
theorem prod_negativeCoupling_mul_projectedMass_zero_le_projectedMass
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (τ bp : Vertex L → Bool) (K : Finset (Vertex L)) :
    (∏ q ∈ K, torusSignedCoupling false R.edgeSupport R.negativeEdges c⁻¹ τ q) *
        projectedNegativeOpenFibreMass hL c R τ bp ∅ ≤
      projectedNegativeOpenFibreMass hL c R τ bp K := by
  classical
  by_cases hτ : evenSpinRepresentative τ = τ
  · have h := prod_negativeCoupling_mul_jointMass_zero_le_jointMass hL hc R
      R.positiveEdges R.negativeEdges τ bp K
    simpa only [projectedNegativeOpenFibreMass, jointNegativeOpenFibreMass,
      projectedTorusSignedJointWeight, hτ, if_pos] using h
  · simp [projectedNegativeOpenFibreMass, projectedTorusSignedJointWeight, hτ]

/-- Conditional fixed-coordinate opening bound on the actual projected
weight.  The positive-mass premise is on the same fibre, so no empty or
incompatible denominator is hidden. -/
theorem prod_negativeCoupling_le_projectedConditionalMass
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (τ bp : Vertex L → Bool) (K : Finset (Vertex L))
    (hpos : 0 < projectedNegativeOpenFibreMass hL c R τ bp ∅) :
    (∏ q ∈ K, torusSignedCoupling false R.edgeSupport R.negativeEdges c⁻¹ τ q) ≤
      projectedNegativeOpenFibreMass hL c R τ bp K /
        projectedNegativeOpenFibreMass hL c R τ bp ∅ := by
  exact (le_div_iff₀ hpos).mpr
    (prod_negativeCoupling_mul_projectedMass_zero_le_projectedMass hL hc R τ bp K)

/-- The fixed-coordinate event with every negative edge in `K` open. -/
def fixedNegativeOpenEvent (τ bp : Vertex L → Bool) (K : Finset (Vertex L)) :
    Set (TorusSignedState L) :=
  {z | z.1 = τ ∧ z.2.1 = bp ∧ ∀ q ∈ K, z.2.2 q = true}

/-- Real atoms of the normalized projected law are the canonical projected
weights divided by their total mass. -/
theorem normalizedProjected_apply_toReal [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) (z : TorusSignedState L) :
    (normalizedProjectedTorusSignedPMF L hL c hc R h z).toReal =
      projectedTorusSignedJointWeight hL (c : ℝ) R z /
        totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) := by
  classical
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hT : 0 < totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) :=
    totalMass_projectedTorusSignedJointWeight_pos L hL c hc R h
  have hW : 0 ≤ projectedTorusSignedJointWeight hL (c : ℝ) R z :=
    projectedTorusSignedJointWeight_nonneg hL hc' R z
  unfold normalizedProjectedTorusSignedPMF
  rw [PMF.normalize_apply, tsum_ofReal_projectedTorusSignedJointWeight hL hc' R]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hW, ENNReal.toReal_ofReal hT.le]
  rfl

/-- Reindex a weighted sum on one fixed-coordinate event as a sum over only
its negative coordinate. -/
theorem sum_fixedNegativeOpenEvent_indicator [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (R : EvenSpinReveal L)
    (τ bp : Vertex L → Bool) (K : Finset (Vertex L)) :
    (∑ z : TorusSignedState L,
      (fixedNegativeOpenEvent τ bp K).indicator
        (fun z => projectedTorusSignedJointWeight hL (c : ℝ) R z /
          totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R)) z) =
      ∑ bm ∈ allOpen K, projectedTorusSignedJointWeight hL (c : ℝ) R (τ, bp, bm) /
        totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) := by
  classical
  let W := projectedTorusSignedJointWeight hL (c : ℝ) R
  let T := totalMass W
  change (∑ z : TorusSignedState L,
      (fixedNegativeOpenEvent τ bp K).indicator (fun z => W z / T) z) = _
  simp only [Set.indicator_apply, fixedNegativeOpenEvent, Set.mem_ofPred_eq]
  rw [Fintype.sum_prod_type]
  apply (Finset.sum_eq_single τ ?_ ?_).trans
  · rw [Fintype.sum_prod_type]
    apply (Finset.sum_eq_single bp ?_ ?_).trans
    · simp only [true_and]
      rw [allOpen, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [W, T]
      split_ifs <;> rfl
    · intro bp' _ hne
      apply Finset.sum_eq_zero
      intro bm _
      simp [hne]
    · simp
  · intro τ' _ hne
    apply Finset.sum_eq_zero
    intro z _
    simp [hne]
  · simp

/-- The real mass of every fixed-coordinate negative-opening event on the
actual normalized projected E8 law. -/
theorem normalizedProjected_measureReal_fixedNegativeOpenEvent
    [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (τ bp : Vertex L → Bool) (K : Finset (Vertex L)) :
    (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
        (fixedNegativeOpenEvent τ bp K) =
      projectedNegativeOpenFibreMass hL (c : ℝ) R τ bp K /
        totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) := by
  classical
  have hmeasure : (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
        (fixedNegativeOpenEvent τ bp K) =
      ((normalizedProjectedTorusSignedPMF L hL c hc R h).toOuterMeasure
        (fixedNegativeOpenEvent τ bp K)).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (Set.toFinite _).measurableSet]
  rw [hmeasure, PMF.toOuterMeasure_apply_fintype]
  have hne (z : TorusSignedState L) (_ : z ∈ (Finset.univ : Finset (TorusSignedState L))) :
      (fixedNegativeOpenEvent τ bp K).indicator
        (normalizedProjectedTorusSignedPMF L hL c hc R h) z ≠ ∞ := by
    by_cases hz : z ∈ fixedNegativeOpenEvent τ bp K <;>
      simp [hz, PMF.apply_ne_top]
  rw [ENNReal.toReal_sum hne]
  simp only [Set.indicator_apply, apply_ite,
    normalizedProjected_apply_toReal hL c hc R h, ENNReal.toReal_zero]
  change (∑ z : TorusSignedState L,
      (fixedNegativeOpenEvent τ bp K).indicator
        (fun z => projectedTorusSignedJointWeight hL (c : ℝ) R z /
          totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R)) z) = _
  rw [sum_fixedNegativeOpenEvent_indicator hL c R τ bp K]
  rw [projectedNegativeOpenFibreMass, ← Finset.sum_div]

/-- Actual conditional-probability form on the normalized projected E8 law.
The conditioning event is the fixed even-spin/positive-coordinate fibre and
is positive exactly by `hpos`. -/
theorem prod_negativeCoupling_le_normalizedProjectedConditionalProbability
    [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (τ bp : Vertex L → Bool) (K : Finset (Vertex L))
    (hpos : 0 < projectedNegativeOpenFibreMass hL (c : ℝ) R τ bp ∅) :
    (∏ q ∈ K, torusSignedCoupling false R.edgeSupport R.negativeEdges (c : ℝ)⁻¹ τ q) ≤
      (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
          (fixedNegativeOpenEvent τ bp K) /
        (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
          (fixedNegativeOpenEvent τ bp ∅) := by
  rw [normalizedProjected_measureReal_fixedNegativeOpenEvent hL c hc R h,
    normalizedProjected_measureReal_fixedNegativeOpenEvent hL c hc R h]
  have hT : 0 < totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) :=
    totalMass_projectedTorusSignedJointWeight_pos L hL c hc R h
  have hratio : (projectedNegativeOpenFibreMass hL (c : ℝ) R τ bp K /
        totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R)) /
      (projectedNegativeOpenFibreMass hL (c : ℝ) R τ bp ∅ /
        totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R)) =
      projectedNegativeOpenFibreMass hL (c : ℝ) R τ bp K /
        projectedNegativeOpenFibreMass hL (c : ℝ) R τ bp ∅ := by
    field_simp [hT.ne', hpos.ne']
  rw [hratio]
  exact prod_negativeCoupling_le_projectedConditionalMass hL
    (by exact_mod_cast hc) R τ bp K hpos

/-- Scale-budget form of the actual finite-energy bound.  Any explicit
per-edge lower bound supplies a power with exponent exactly `K.card`. -/
theorem pow_card_le_normalizedProjectedConditionalProbability_of_coupling_lower
    [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (τ bp : Vertex L → Bool) (K : Finset (Vertex L)) (η : ℝ) (hη : 0 ≤ η)
    (hlower : ∀ q ∈ K, η ≤
      torusSignedCoupling false R.edgeSupport R.negativeEdges (c : ℝ)⁻¹ τ q)
    (hpos : 0 < projectedNegativeOpenFibreMass hL (c : ℝ) R τ bp ∅) :
    η ^ K.card ≤
      (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
          (fixedNegativeOpenEvent τ bp K) /
        (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
          (fixedNegativeOpenEvent τ bp ∅) := by
  have hprod : η ^ K.card ≤
      ∏ q ∈ K, torusSignedCoupling false R.edgeSupport R.negativeEdges (c : ℝ)⁻¹ τ q := by
    calc
      η ^ K.card = ∏ q ∈ K, η := by simp
      _ ≤ _ := Finset.prod_le_prod (fun q _ => hη) hlower
  exact hprod.trans
    (prod_negativeCoupling_le_normalizedProjectedConditionalProbability hL c hc R h
      τ bp K hpos)

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
