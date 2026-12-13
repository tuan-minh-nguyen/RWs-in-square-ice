import SquareIce.DKKLM.Plane.GaugeSymmetry
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.MeasuredSets

set_option autoImplicit false
set_option warningAsError true

/-!
# Finite energy for prescribed even spins

Using the all-plus estimate and gauge symmetry, we prove an insertion bound
for any prescribed pattern on a finite set of even faces. The estimate is
expressed in terms of event masses and passes to the plane limit by
convergence on clopen sets.
-/

open scoped Classical ENNReal NNReal Topology symmDiff
open Filter MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

open InfiniteVolume SignedEdgeLaws ProjectedSignedLaw Client

noncomputable section

private def planeAllMinusEvent (S : Finset Lattice) : Set PlaneSpinState :=
  planePatternCell S (fun _ => false)

private lemma mem_planeAllMinusEvent_iff {S : Finset Lattice} {s : PlaneSpinState} :
    s ∈ planeAllMinusEvent S ↔ ∀ z ∈ S, planeSpin s z = false := by
  change finitePlaneObservation S s = (fun _ => false) ↔ _
  rw [funext_iff]
  exact ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z.1 z.2⟩

private lemma preimage_planeGaugeFlip_planePatternEvent (J : Finset Lattice)
    (F : Set (J → Bool)) :
    planeGaugeFlip ⁻¹' planePatternEvent J F =
      planePatternEvent J ((fun f z => !f z) ⁻¹' F) := by
  ext s
  change finitePlaneObservation J (planeGaugeFlip s) ∈ F ↔
    (fun z => !finitePlaneObservation J s z) ∈ F
  have h : finitePlaneObservation J (planeGaugeFlip s) =
      (fun z => !finitePlaneObservation J s z) := by
    funext z
    exact planeSpin_planeGaugeFlip s z.1
  rw [h]

private lemma preimage_planeGaugeFlip_planeAllMinusEvent (S : Finset Lattice) :
    planeGaugeFlip ⁻¹' planeAllMinusEvent S = planeAllPlusEvent S := by
  ext s
  change planeGaugeFlip s ∈ planeAllMinusEvent S ↔ ∀ z ∈ S, planeSpin s z = true
  simp only [mem_planeAllMinusEvent_iff, planeSpin_planeGaugeFlip, Bool.not_eq_false']

private theorem inv_pow_mul_le_e8Plane_allPlus
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (J S : Finset Lattice)
    (hJ : ∀ z ∈ J, EvenFace z) (hS : ∀ z ∈ S, EvenFace z)
    (hdis : Disjoint (planeResidues L J) (planeResidues L S))
    (F : Set (J → Bool)) :
    ((32 : ℝ) ^ S.card)⁻¹ *
      (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real
        (planePatternEvent J F) ≤
      (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real
        (planePatternEvent J F ∩ planeAllPlusEvent S) := by
  let μ : Measure PlaneSpinState := e8PlaneProbability L 1 le_rfl
  change ((32 : ℝ) ^ S.card)⁻¹ * μ.real (planePatternEvent J F) ≤
    μ.real (planePatternEvent J F ∩ planeAllPlusEvent S)
  by_cases hpos : 0 < μ.real (planePatternEvent J F)
  · have hF := hpos
    change 0 < (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real
      (planePatternEvent J F) at hF
    rw [e8Plane_measureReal 1 le_rfl _ (isClopen_planePatternEvent J F).1.measurableSet,
      ← planeOfState_preimage_residueEvent hL J hJ F] at hF
    have hratio := inv_mul_le_e8Plane_patternEvent_positiveSpinConditionalProbability
      hL 1 le_rfl J S hJ hS hdis F hF
    have hbound := (le_div_iff₀ hpos).mp hratio
    simpa only [NNReal.coe_one, one_pow, mul_one] using hbound
  · have hnull : μ.real (planePatternEvent J F) = 0 :=
      le_antisymm (le_of_not_gt hpos) measureReal_nonneg
    rw [hnull, mul_zero]
    exact measureReal_nonneg

private theorem inv_pow_mul_le_e8Plane_allMinus
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (J S : Finset Lattice)
    (hJ : ∀ z ∈ J, EvenFace z) (hS : ∀ z ∈ S, EvenFace z)
    (hdis : Disjoint (planeResidues L J) (planeResidues L S))
    (F : Set (J → Bool)) :
    ((32 : ℝ) ^ S.card)⁻¹ *
      (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real
        (planePatternEvent J F) ≤
      (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real
        (planePatternEvent J F ∩ planeAllMinusEvent S) := by
  have hflip := measurePreserving_planeGaugeFlip_e8Plane (L := L) 1 le_rfl
  have hF := (isClopen_planePatternEvent J F).1.measurableSet
  have hminus : MeasurableSet (planeAllMinusEvent S) :=
    (isClopen_planePatternCell S (fun _ => false)).1.measurableSet
  rw [← hflip.measureReal_preimage hF.nullMeasurableSet,
    ← hflip.measureReal_preimage (hF.inter hminus).nullMeasurableSet,
    Set.preimage_inter, preimage_planeGaugeFlip_planePatternEvent,
    preimage_planeGaugeFlip_planeAllMinusEvent]
  exact inv_pow_mul_le_e8Plane_allPlus hL J S hJ hS hdis _

private def plusCondition (J P : Finset Lattice) (F : Set (J → Bool)) :
    Set ((J ∪ P : Finset Lattice) → Bool) :=
  {f | (fun z : J => f ⟨z.1, Finset.mem_union_left P z.2⟩) ∈ F ∧
    ∀ z : P, f ⟨z.1, Finset.mem_union_right J z.2⟩ = true}

private lemma planePatternEvent_plusCondition (J P : Finset Lattice) (F : Set (J → Bool)) :
    planePatternEvent (J ∪ P) (plusCondition J P F) =
      planePatternEvent J F ∩ planeAllPlusEvent P := by
  ext s
  change (finitePlaneObservation J s ∈ F ∧ ∀ z : P, planeSpin s z.1 = true) ↔
    (finitePlaneObservation J s ∈ F ∧ ∀ z ∈ P, planeSpin s z = true)
  exact and_congr_right (fun _ => ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z.1 z.2⟩)

/-- At period `L`, prescribing all spins on `S` costs at most a factor
`32 ^ S.card` when the observed and prescribed residues are disjoint and
the residue map is injective on the prescribed faces. -/
theorem inv_pow_mul_le_e8Plane_planePatternCell
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (J S : Finset Lattice)
    (hJ : ∀ z ∈ J, EvenFace z) (hS : ∀ z ∈ S, EvenFace z)
    (hdis : Disjoint (planeResidues L J) (planeResidues L S))
    (hinj : Set.InjOn (vertexMod L) (↑S : Set Lattice))
    (F : Set (J → Bool)) (ξ : S → Bool) :
    ((32 : ℝ) ^ S.card)⁻¹ *
      (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real
        (planePatternEvent J F) ≤
      (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real
        (planePatternEvent J F ∩ planePatternCell S ξ) := by
  let σ (z : Lattice) : Bool := if hz : z ∈ S then ξ ⟨z, hz⟩ else false
  let P := S.filter (fun z => σ z = true)
  let N := S.filter (fun z => ¬ σ z = true)
  have hPS : P ⊆ S := Finset.filter_subset _ _
  have hNS : N ⊆ S := Finset.filter_subset _ _
  have hcard : P.card + N.card = S.card := Finset.card_filter_add_card_filter_not
    (s := S) (fun z => σ z = true)
  have hdisP : Disjoint (planeResidues L J) (planeResidues L P) :=
    hdis.mono_right (Finset.image_subset_image hPS)
  have hdisN : Disjoint (planeResidues L (J ∪ P)) (planeResidues L N) := by
    rw [Finset.disjoint_left]
    intro v hv hvN
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w, hw, hzw⟩ := Finset.mem_image.mp hvN
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Finset.disjoint_left.mp hdis (mem_planeResidues L hz)
        (hzw ▸ mem_planeResidues L (hNS hw))
    · have hEq := hinj (hNS hw) (hPS hz) hzw
      subst w
      exact (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hz).2
  have hJP : ∀ z ∈ J ∪ P, EvenFace z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hJ z hz
    · exact hS z (hPS hz)
  have hp := inv_pow_mul_le_e8Plane_allPlus hL J P hJ (fun z hz => hS z (hPS hz)) hdisP F
  have hn := inv_pow_mul_le_e8Plane_allMinus hL (J ∪ P) N hJP (fun z hz => hS z (hNS hz))
    hdisN (plusCondition J P F)
  rw [planePatternEvent_plusCondition] at hn
  have hevent : planeAllPlusEvent P ∩ planeAllMinusEvent N = planePatternCell S ξ := by
    ext s
    change (_ ∧ s ∈ planeAllMinusEvent N) ↔ finitePlaneObservation S s = ξ
    rw [mem_planeAllMinusEvent_iff, funext_iff]
    change ((∀ z ∈ P, planeSpin s z = true) ∧ ∀ z ∈ N, planeSpin s z = false) ↔
      ∀ z : S, planeSpin s z.1 = ξ z
    constructor
    · rintro ⟨hp', hn'⟩ z
      cases hz : ξ z
      · apply hn'
        exact Finset.mem_filter.mpr ⟨z.2, by simp [σ, z.2, hz]⟩
      · apply hp'
        exact Finset.mem_filter.mpr ⟨z.2, by simp [σ, z.2, hz]⟩
    · intro hs
      constructor
      · intro z hz
        have hzS := hPS hz
        exact (hs ⟨z, hzS⟩).trans (by simpa [σ, hzS] using (Finset.mem_filter.mp hz).2)
      · intro z hz
        have hzS := hNS hz
        have hσ : ¬ ξ ⟨z, hzS⟩ = true := by
          simpa [σ, hzS] using (Finset.mem_filter.mp hz).2
        exact (hs ⟨z, hzS⟩).trans (Bool.eq_false_iff.mpr hσ)
  have h := (mul_le_mul_of_nonneg_left hp
    (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 32) N.card))).trans hn
  rw [Set.inter_assoc, hevent] at h
  rw [← hcard, pow_add, mul_inv_rev, mul_assoc]
  exact h

/-- A fixed finite set embeds in every sufficiently large even torus. -/
lemma eventually_vertexMod_injOn (D : Finset Lattice) :
    ∀ᶠ k : ℕ in atTop, Set.InjOn (vertexMod (2 * (k + 1))) (↑D : Set Lattice) := by
  have hevent : ∀ᶠ k : ℕ in atTop, ∀ x ∈ D, ∀ y ∈ D,
      x ≠ y → vertexMod (2 * (k + 1)) x ≠ vertexMod (2 * (k + 1)) y := by
    apply D.eventually_all.mpr
    intro x _
    apply D.eventually_all.mpr
    intro y _
    by_cases hxy : x = y
    · exact Filter.Eventually.of_forall (fun _ h => (h hxy).elim)
    · exact (FlatStar.eventually_vertexMod_ne x y hxy).mono (fun _ h _ => h)
  filter_upwards [hevent] with k hk
  intro x hx y hy hxy
  exact not_ne_iff.mp (fun h => hk x hx y hy h hxy)

/-- Every cofinal weak limit of the even E8 laws at `c = 1` has finite energy
for all even spin patterns against disjoint finite even spin observations. -/
theorem inv_pow_mul_le_planePatternCell_of_tendsto_e8Sequence
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {π : ProbabilityMeasure PlaneSpinState}
    (hπ : Tendsto (e8Sequence ∘ φ) atTop (𝓝 π))
    (J S : Finset Lattice) (hJ : ∀ z ∈ J, EvenFace z) (hS : ∀ z ∈ S, EvenFace z)
    (hdis : Disjoint J S) (F : Set (J → Bool)) (ξ : S → Bool) :
    ((32 : ℝ) ^ S.card)⁻¹ * (π : Measure PlaneSpinState).real (planePatternEvent J F) ≤
      (π : Measure PlaneSpinState).real (planePatternEvent J F ∩ planePatternCell S ξ) := by
  have hF := isClopen_planePatternEvent J F
  have hξ := isClopen_planePatternCell S ξ
  have hK := SquareIce.RaySpinka.LimitCoupling.tendsto_measureReal_of_isClopen hπ hF
  have hN := SquareIce.RaySpinka.LimitCoupling.tendsto_measureReal_of_isClopen hπ (hF.inter hξ)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hK) hN
  filter_upwards [hφ.eventually (eventually_vertexMod_injOn (J ∪ S))] with k hk
  have hmod : Disjoint (planeResidues (2 * (φ k + 1)) J) (planeResidues (2 * (φ k + 1)) S) := by
    rw [Finset.disjoint_left]
    intro v hvJ hvS
    obtain ⟨z, hz, heqz⟩ := Finset.mem_image.mp hvJ
    obtain ⟨w, hw, heqw⟩ := Finset.mem_image.mp hvS
    have hEq := hk (Finset.mem_union_left S hz) (Finset.mem_union_right J hw)
      (heqz.trans heqw.symm)
    exact Finset.disjoint_left.mp hdis hz (hEq.symm ▸ hw)
  exact inv_pow_mul_le_e8Plane_planePatternCell ⟨φ k + 1, by omega⟩ J S hJ hS hmod
    (by
      intro x hx y hy heq
      exact hk (Finset.mem_union_right J hx) (Finset.mem_union_right J hy) heq)
    F ξ

/-- The even spins at all faces outside the prescribed set. -/
def exteriorEvenSpinField (S : Finset Lattice) (s : PlaneSpinState)
    (z : {z : Lattice // EvenFace z ∧ z ∉ S}) : Bool :=
  planeSpin s z.1

lemma continuous_exteriorEvenSpinField (S : Finset Lattice) :
    Continuous (exteriorEvenSpinField S) :=
  continuous_pi fun z => continuous_planeSpin z.1

lemma measurable_exteriorEvenSpinField (S : Finset Lattice) :
    Measurable (exteriorEvenSpinField S) :=
  (continuous_exteriorEvenSpinField S).measurable

/-- A lower bound on the mass of an event tested against exterior spin
cylinders extends to every measurable event of the exterior spins. -/
theorem mul_measureReal_exterior_le_inter_of_cylinders
    (μ : Measure PlaneSpinState) [IsFiniteMeasure μ] (S : Finset Lattice)
    {T : Set PlaneSpinState} (hT : MeasurableSet T) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hCylinder : ∀ (I : Finset {z : Lattice // EvenFace z ∧ z ∉ S}) (F : Set (I → Bool)),
      δ * μ.real (exteriorEvenSpinField S ⁻¹' cylinder I F) ≤
        μ.real (exteriorEvenSpinField S ⁻¹' cylinder I F ∩ T))
    {B : Set ({z : Lattice // EvenFace z ∧ z ∉ S} → Bool)} (hB : MeasurableSet B) :
    δ * μ.real (exteriorEvenSpinField S ⁻¹' B) ≤ μ.real (exteriorEvenSpinField S ⁻¹' B ∩ T) := by
  let U := {z : Lattice // EvenFace z ∧ z ∉ S}
  let f := exteriorEvenSpinField S
  let ν : Measure (U → Bool) := μ.map f
  have hf := measurable_exteriorEvenSpinField S
  have : IsFiniteMeasure ν := μ.isFiniteMeasure_map f
  change δ * μ.real (f ⁻¹' B) ≤ μ.real (f ⁻¹' B ∩ T)
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨C, hC, hCB⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := ν) isSetRing_measurableCylinders
    (by
      refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
      intro A hA
      rw [Set.mem_singleton_iff] at hA
      subst A
      exact univ_mem_measurableCylinders _)
    generateFrom_measurableCylinders.symm hB
    (show 0 < ENNReal.ofReal (ε / 2) from ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨I, F, hF, rfl⟩ := (mem_measurableCylinders C).mp hC
  let A := f ⁻¹' cylinder I F
  have hA : MeasurableSet A := hf (MeasurableSet.cylinder I hF)
  have hAB : μ.real (A ∆ (f ⁻¹' B)) < ε / 2 := by
    apply ENNReal.toReal_lt_of_lt_ofReal
    change μ ((f ⁻¹' cylinder I F) ∆ (f ⁻¹' B)) < _
    rw [← Set.preimage_symmDiff,
      ← Measure.map_apply hf ((MeasurableSet.cylinder I hF).symmDiff hB)]
    exact hCB
  have hbound : δ * μ.real A ≤ μ.real (A ∩ T) := hCylinder I F
  have hB' := hf hB
  have hA₁ := abs_measureReal_sub_le_measureReal_symmDiff
    (μ := μ) hA.nullMeasurableSet hB'.nullMeasurableSet
  have hA₂ := abs_measureReal_sub_le_measureReal_symmDiff
    (μ := μ) (hA.inter hT).nullMeasurableSet (hB'.inter hT).nullMeasurableSet
  rw [← Set.inter_symmDiff_distrib_right] at hA₂
  have hsmall := measureReal_mono (μ := μ) (Set.inter_subset_left
    (s := A ∆ (f ⁻¹' B)) (t := T)) (measure_ne_top _ _)
  have hleft : μ.real (f ⁻¹' B) ≤ μ.real A + ε / 2 := by
    have := neg_abs_le (μ.real A - μ.real (f ⁻¹' B))
    linarith
  have hright : μ.real (A ∩ T) ≤ μ.real (f ⁻¹' B ∩ T) + ε / 2 := by
    have := le_abs_self (μ.real (A ∩ T) - μ.real (f ⁻¹' B ∩ T))
    linarith
  have hmul := mul_le_mul_of_nonneg_left hleft hδ
  have herr := mul_le_mul_of_nonneg_right hδ₁ (show 0 ≤ ε / 2 by positivity)
  linarith

/-- It suffices to prove the exterior bound for a single finite pattern.
Each cylinder is a finite disjoint union of such pattern cells. -/
theorem mul_measureReal_exterior_le_inter_of_patternCells
    (μ : Measure PlaneSpinState) [IsFiniteMeasure μ] (S : Finset Lattice)
    {T : Set PlaneSpinState} (hT : MeasurableSet T) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hCell : ∀ (J : Finset Lattice), (∀ z ∈ J, EvenFace z) → Disjoint J S → ∀ ξ : J → Bool,
      δ * μ.real (planePatternCell J ξ) ≤ μ.real (planePatternCell J ξ ∩ T))
    {B : Set ({z : Lattice // EvenFace z ∧ z ∉ S} → Bool)} (hB : MeasurableSet B) :
    δ * μ.real (exteriorEvenSpinField S ⁻¹' B) ≤ μ.real (exteriorEvenSpinField S ⁻¹' B ∩ T) := by
  apply mul_measureReal_exterior_le_inter_of_cylinders μ S hT hδ hδ₁ _ hB
  intro I F
  let J : Finset Lattice := I.image Subtype.val
  let e : I ≃ J := Equiv.ofBijective
    (fun z : I => ⟨z.1.1, Finset.mem_image_of_mem _ z.2⟩)
    ⟨by
      intro v w h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : J => z.1) h, by
      intro z
      obtain ⟨v, hv, hvz⟩ := Finset.mem_image.mp z.2
      exact ⟨⟨v, hv⟩, Subtype.ext hvz⟩⟩
  have hJ (z : Lattice) (hz : z ∈ J) : EvenFace z ∧ z ∉ S := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
    exact v.2
  let C (ξ : I → Bool) : Set PlaneSpinState := exteriorEvenSpinField S ⁻¹' cylinder I {ξ}
  have hC (ξ : I → Bool) : MeasurableSet (C ξ) :=
    measurable_exteriorEvenSpinField S (MeasurableSet.cylinder _ MeasurableSet.of_discrete)
  have hcell (ξ : I → Bool) : C ξ = planePatternCell J (ξ ∘ e.symm) := by
    ext ω
    change I.restrict (exteriorEvenSpinField S ω) = ξ ↔ finitePlaneObservation J ω = ξ ∘ e.symm
    rw [funext_iff, funext_iff]
    constructor
    · intro h z
      have hz := h (e.symm z)
      have he := congrArg Subtype.val (e.apply_symm_apply z)
      change (e.symm z).1.1 = z.1 at he
      simpa only [finitePlaneObservation, Function.comp_apply, Finset.restrict, exteriorEvenSpinField,
        he] using hz
    · intro h z
      change planeSpin ω z.1.1 = ξ z
      have he : (e z).1 = z.1.1 := rfl
      simpa only [finitePlaneObservation, Function.comp_apply, Equiv.symm_apply_apply, he] using h (e z)
  let f := F.toFinite.toFinset
  have hu : exteriorEvenSpinField S ⁻¹' cylinder I F = ⋃ ξ ∈ f, C ξ := by
    ext ω
    simp [C, f, cylinder]
  have hdis : PairwiseDisjoint (↑f) C := by
    intro ξ _ ζ _ hne
    apply disjoint_left.mpr
    intro ω hω hω'
    apply hne
    have h1 := show (I.restrict (exteriorEvenSpinField S ω)) = ξ by simpa [C, cylinder] using hω
    have h2 := show (I.restrict (exteriorEvenSpinField S ω)) = ζ by simpa [C, cylinder] using hω'
    exact h1.symm.trans h2
  have hdis' : PairwiseDisjoint (↑f) (fun ξ => C ξ ∩ T) :=
    fun i hi j hj hij => (hdis hi hj hij).mono inter_subset_left inter_subset_left
  rw [hu]
  simp_rw [iUnion_inter]
  rw [measureReal_biUnion_finset hdis (fun ξ _ => hC ξ),
    measureReal_biUnion_finset hdis' (fun ξ _ => (hC ξ).inter hT), Finset.mul_sum]
  refine Finset.sum_le_sum fun ξ _ => ?_
  rw [hcell ξ]
  exact hCell J (fun z hz => (hJ z hz).1) (Finset.disjoint_left.mpr fun z hz => (hJ z hz).2) _

/-- A pattern on even faces disjoint from the prescribed set is an
exterior-measurable event. -/
theorem measurableSet_planePatternCell_comap_exterior (S J : Finset Lattice)
    (hJ : ∀ z ∈ J, EvenFace z) (hdis : Disjoint J S) (ξ : J → Bool) :
    MeasurableSet[MeasurableSpace.comap (exteriorEvenSpinField S) inferInstance] (planePatternCell J ξ) := by
  let j (z : J) : {z : Lattice // EvenFace z ∧ z ∉ S} :=
    ⟨z.1, hJ z.1 z.2, Finset.disjoint_left.mp hdis z.2⟩
  refine MeasurableSpace.measurableSet_comap.mpr ⟨⋂ z : J, (fun f => f (j z)) ⁻¹' {ξ z},
    MeasurableSet.iInter (fun z => measurable_pi_apply (j z) (measurableSet_singleton _)), ?_⟩
  ext ω
  simp only [mem_preimage, mem_iInter, mem_singleton_iff, planePatternCell, mem_ofPred_eq, funext_iff]
  rfl

/-- In an even E8 plane limit at `c = 1`, the probability of any prescribed
finite even-spin pattern, given any event measurable in the exterior even
spins, is bounded below in terms of the size of the prescribed set. -/
theorem inv_pow_mul_le_planePatternCell_inter_exterior_of_tendsto_e8Sequence
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {π : ProbabilityMeasure PlaneSpinState}
    (hπ : Tendsto (e8Sequence ∘ φ) atTop (𝓝 π))
    (S : Finset Lattice) (hS : ∀ z ∈ S, EvenFace z) (ξ : S → Bool)
    {B : Set ({z : Lattice // EvenFace z ∧ z ∉ S} → Bool)} (hB : MeasurableSet B) :
    ((32 : ℝ) ^ S.card)⁻¹ * (π : Measure PlaneSpinState).real (exteriorEvenSpinField S ⁻¹' B) ≤
      (π : Measure PlaneSpinState).real (exteriorEvenSpinField S ⁻¹' B ∩ planePatternCell S ξ) := by
  refine mul_measureReal_exterior_le_inter_of_cylinders _ S
    (isClopen_planePatternCell S ξ).1.measurableSet (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) ?_ hB
  intro I F
  let J : Finset Lattice := I.image Subtype.val
  let G : Set (J → Bool) :=
    (fun g (z : I) => g ⟨z.1.1, Finset.mem_image_of_mem _ z.2⟩) ⁻¹' F
  have hJ : ∀ z ∈ J, EvenFace z := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    exact w.2.1
  have hdis : Disjoint J S := by
    rw [Finset.disjoint_left]
    intro z hz hzS
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    exact w.2.2 hzS
  exact inv_pow_mul_le_planePatternCell_of_tendsto_e8Sequence hφ hπ J S hJ hS hdis G ξ

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
