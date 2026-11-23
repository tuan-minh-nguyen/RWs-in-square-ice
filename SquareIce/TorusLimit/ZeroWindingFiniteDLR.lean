import SquareIce.TorusLimit.TorusHeightHolley

/-!
# Finite-volume DLR kernels for zero-winding square ice

For a finite periodic domain `D`, freeze every value of the actual normalized
periodic height outside `D`.  The uniform zero-winding square-ice law then
disintegrates into normalized uniform laws on the corresponding environment
fibres.  We prove this in kernel-composition form, both on the finite torus
and after the original periodic lift to full-plane environments.

This is an exact finite-volume domain-Markov theorem.  It does not prove that
a weak cluster point satisfies the infinite-volume DLR equations, and it does
not prove uniqueness of the DKKLM limit.  The final limit theorem keeps the
required convergence of the resampled lifts explicit.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

local instance finiteDLRPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-! ### Uniform fibres of an equivalence relation -/

/-- The fibre of a relation, viewed as a finite subtype. -/
abbrev RelationFiber {α : Type*} (r : α → α → Prop) (x : α) := {y : α // r x y}

noncomputable instance relationFiberFintype {α : Type*} [Fintype α]
    (r : α → α → Prop) (x : α) : Fintype (RelationFiber r x) :=
  Subtype.fintype _

/-- Uniform sampling on a relation fibre, embedded in the original type. -/
noncomputable def uniformRelationFiberLaw {α : Type*} [Fintype α]
    (r : α → α → Prop) (hrefl : ∀ x, r x x) (x : α) : PMF α := by
  classical
  letI : Nonempty (RelationFiber r x) := ⟨⟨x, hrefl x⟩⟩
  exact (PMF.uniformOfFintype (RelationFiber r x)).map Subtype.val

/-- Reveal a point and resample uniformly in its relation fibre. -/
noncomputable def uniformRelationResamplingLaw {α : Type*} [Fintype α] [Nonempty α]
    (r : α → α → Prop) (hrefl : ∀ x, r x x) : PMF α :=
  (PMF.uniformOfFintype α).bind (uniformRelationFiberLaw r hrefl)

lemma uniformRelationFiberLaw_apply_of_related {α : Type*} [Fintype α]
    {r : α → α → Prop} (hrefl : ∀ x, r x x) {x z : α} (hxz : r x z) :
    uniformRelationFiberLaw r hrefl x z =
      (Fintype.card (RelationFiber r x) : ℝ≥0∞)⁻¹ := by
  classical
  letI : Nonempty (RelationFiber r x) := ⟨⟨x, hrefl x⟩⟩
  let zz : RelationFiber r x := ⟨z, hxz⟩
  rw [uniformRelationFiberLaw]
  change (PMF.map Subtype.val (PMF.uniformOfFintype (RelationFiber r x))) z = _
  rw [PMF.map_apply, tsum_eq_single zz]
  · rw [if_pos rfl]
    exact PMF.uniformOfFintype_apply zz
  · intro b hb
    have hne : z ≠ b.1 := by
      intro h
      apply hb
      apply Subtype.ext
      exact h.symm
    simp [hne]

lemma uniformRelationFiberLaw_apply_of_not_related {α : Type*} [Fintype α]
    {r : α → α → Prop} (hrefl : ∀ x, r x x) {x z : α} (hxz : ¬ r x z) :
    uniformRelationFiberLaw r hrefl x z = 0 := by
  classical
  letI : Nonempty (RelationFiber r x) := ⟨⟨x, hrefl x⟩⟩
  rw [uniformRelationFiberLaw]
  change (PMF.map Subtype.val (PMF.uniformOfFintype (RelationFiber r x))) z = 0
  rw [PMF.map_apply]
  have hne (b : RelationFiber r x) : z ≠ b.1 := fun h => hxz (h ▸ b.2)
  simp [hne]

/-- Related points have canonically equivalent relation fibres. -/
def relationFiberEquiv {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ {x y}, r x y → r y x) (htrans : ∀ {x y z}, r x y → r y z → r x z)
    {x z : α} (hxz : r x z) : RelationFiber r x ≃ RelationFiber r z :=
  Equiv.subtypeEquivRight fun y =>
    ⟨fun hxy => htrans (hsymm hxz) hxy, fun hzy => htrans hxz hzy⟩

/-- Exact point mass of a fibre kernel, normalized at the target fibre. -/
theorem uniformRelationFiberLaw_apply {α : Type*} [Fintype α]
    {r : α → α → Prop} (hrefl : ∀ x, r x x)
    (hsymm : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z) (x z : α) :
    uniformRelationFiberLaw r hrefl x z =
      if r z x then (Fintype.card (RelationFiber r z) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  by_cases hzx : r z x
  · rw [if_pos hzx]
    have H := uniformRelationFiberLaw_apply_of_related hrefl (hsymm hzx)
    rw [H]
    have hcard : Fintype.card (RelationFiber r x) = Fintype.card (RelationFiber r z) :=
      Fintype.card_congr (relationFiberEquiv (r := r) hsymm htrans (hsymm hzx))
    exact congrArg (fun N : ℕ => (N : ℝ≥0∞)⁻¹) hcard
  · rw [if_neg hzx]
    exact uniformRelationFiberLaw_apply_of_not_related hrefl (fun hxz => hzx (hsymm hxz))

/-- The kernel is consistent on each equivalence class. -/
theorem uniformRelationFiberLaw_eq_of_related {α : Type*} [Fintype α]
    {r : α → α → Prop} (hrefl : ∀ x, r x x)
    (hsymm : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    {x y : α} (hxy : r x y) :
    uniformRelationFiberLaw r hrefl x = uniformRelationFiberLaw r hrefl y := by
  classical
  apply PMF.ext
  intro z
  rw [uniformRelationFiberLaw_apply hrefl hsymm htrans,
    uniformRelationFiberLaw_apply hrefl hsymm htrans]
  have hrel : r z x ↔ r z y :=
    ⟨fun hzx => htrans hzx hxy, fun hzy => htrans hzy (hsymm hxy)⟩
  rw [if_congr hrel rfl rfl]

/-- **Finite uniform DLR identity.**  Resampling a uniform sample uniformly
in its equivalence fibre returns the original uniform law. -/
theorem uniformRelationResamplingLaw_eq_uniform {α : Type*} [Fintype α] [Nonempty α]
    {r : α → α → Prop} (hrefl : ∀ x, r x x)
    (hsymm : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z) :
    uniformRelationResamplingLaw r hrefl = PMF.uniformOfFintype α := by
  classical
  apply PMF.ext
  intro z
  rw [uniformRelationResamplingLaw, PMF.bind_apply, tsum_fintype]
  simp_rw [uniformRelationFiberLaw_apply hrefl hsymm htrans]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero]
  simp_rw [PMF.uniformOfFintype_apply]
  simp only [Finset.sum_const, nsmul_eq_mul]
  let E := Fintype.card (RelationFiber r z)
  have hcard : (Finset.univ.filter fun x : α => r z x).card = E := by
    dsimp [E]
    rw [← Fintype.card_subtype]
  rw [hcard]
  have hEpos : 0 < E := by
    dsimp [E]
    exact Fintype.card_pos_iff.mpr ⟨⟨z, hrefl z⟩⟩
  have hE0 : (E : ℝ≥0∞) ≠ 0 := by exact_mod_cast hEpos.ne'
  have hEtop : (E : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top E
  calc
    (E : ℝ≥0∞) * ((Fintype.card α : ℝ≥0∞)⁻¹ * (E : ℝ≥0∞)⁻¹) =
        (Fintype.card α : ℝ≥0∞)⁻¹ * ((E : ℝ≥0∞) * (E : ℝ≥0∞)⁻¹) := by
      ac_rfl
    _ = (Fintype.card α : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.mul_inv_cancel hE0 hEtop, mul_one]

/-! ### The literal zero-winding exterior-height specification -/

/-- Two actual zero-winding environments have the same exterior height datum. -/
def SameZeroWindingExterior {n : ℕ} [NeZero n] (D : Set Lattice)
    (ω η : ZeroWindingEnvironment n) : Prop :=
  ExteriorBoundary D (zeroWindingHeight ω).1.1 (zeroWindingHeight η)

lemma sameZeroWindingExterior_refl {n : ℕ} [NeZero n] (D : Set Lattice)
    (ω : ZeroWindingEnvironment n) : SameZeroWindingExterior D ω ω :=
  fun _ _ => rfl

lemma sameZeroWindingExterior_symm {n : ℕ} [NeZero n] {D : Set Lattice}
    {ω η : ZeroWindingEnvironment n} (h : SameZeroWindingExterior D ω η) :
    SameZeroWindingExterior D η ω :=
  fun x hx => (h x hx).symm

lemma sameZeroWindingExterior_trans {n : ℕ} [NeZero n] {D : Set Lattice}
    {ω η ζ : ZeroWindingEnvironment n}
    (hωη : SameZeroWindingExterior D ω η) (hηζ : SameZeroWindingExterior D η ζ) :
    SameZeroWindingExterior D ω ζ :=
  fun x hx => (hηζ x hx).trans (hωη x hx)

/-- The actual zero-winding environment fibre over one exterior height datum. -/
abbrev ZeroWindingExteriorFiber {n : ℕ} [NeZero n] (D : Set Lattice)
    (ω : ZeroWindingEnvironment n) := RelationFiber (SameZeroWindingExterior D) ω

/-- The finite-volume Gibbs kernel: uniform on the actual exterior fibre. -/
noncomputable def zeroWindingExteriorConditionalLaw (n : ℕ) [NeZero n]
    (D : Set Lattice) (ω : ZeroWindingEnvironment n) : PMF (ZeroWindingEnvironment n) :=
  uniformRelationFiberLaw (SameZeroWindingExterior D) (sameZeroWindingExterior_refl D) ω

/-- Exact conditional point mass.  It is nonzero precisely on the common
exterior fibre and its normalization is the actual fibre cardinality. -/
theorem zeroWindingExteriorConditionalLaw_apply (n : ℕ) [NeZero n]
    (D : Set Lattice) (ω η : ZeroWindingEnvironment n) :
    zeroWindingExteriorConditionalLaw n D ω η =
      if SameZeroWindingExterior D η ω then
        (Fintype.card (ZeroWindingExteriorFiber D η) : ℝ≥0∞)⁻¹ else 0 := by
  exact uniformRelationFiberLaw_apply (sameZeroWindingExterior_refl D)
    sameZeroWindingExterior_symm sameZeroWindingExterior_trans ω η

/-- Environments charged by the conditional kernel have the frozen exterior. -/
theorem sameZeroWindingExterior_of_mem_support_conditionalLaw (n : ℕ) [NeZero n]
    (D : Set Lattice) (ω η : ZeroWindingEnvironment n)
    (hη : η ∈ (zeroWindingExteriorConditionalLaw n D ω).support) :
    SameZeroWindingExterior D ω η := by
  by_contra h
  exact hη (uniformRelationFiberLaw_apply_of_not_related
    (sameZeroWindingExterior_refl D) h)

/-- Properness/consistency: the kernel depends only on the exterior datum. -/
theorem zeroWindingExteriorConditionalLaw_eq_of_sameExterior (n : ℕ) [NeZero n]
    (D : Set Lattice) {ω η : ZeroWindingEnvironment n}
    (h : SameZeroWindingExterior D ω η) :
    zeroWindingExteriorConditionalLaw n D ω = zeroWindingExteriorConditionalLaw n D η := by
  exact uniformRelationFiberLaw_eq_of_related (sameZeroWindingExterior_refl D)
    sameZeroWindingExterior_symm sameZeroWindingExterior_trans h

/-- The original zero-winding uniform law is preserved by resampling uniformly
in the revealed exterior-height fibre. -/
theorem zeroWindingMeasure_bind_exteriorConditionalLaw (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (D : Set Lattice) :
    (PMF.uniformOfFintype (ZeroWindingEnvironment n)).bind
        (zeroWindingExteriorConditionalLaw n D) =
      PMF.uniformOfFintype (ZeroWindingEnvironment n) := by
  exact uniformRelationResamplingLaw_eq_uniform (sameZeroWindingExterior_refl D)
    sameZeroWindingExterior_symm sameZeroWindingExterior_trans

/-- The measure monad bind of finite PMF measures is the PMF bind. -/
lemma pmf_toMeasure_bind {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [MeasurableSpace β]
    (p : PMF α) (f : α → PMF β) :
    p.toMeasure.bind (fun a => (f a).toMeasure) = (p.bind f).toMeasure := by
  ext s hs
  rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
    PMF.toMeasure_bind_apply p f s hs, lintegral_fintype, tsum_fintype]
  apply Finset.sum_congr rfl
  intro a ha
  rw [PMF.toMeasure_apply_singleton]
  · ac_rfl
  · exact MeasurableSet.singleton a

/-- Measure form of the finite-torus DLR equation. -/
theorem zeroWindingMeasure_exteriorDLR (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (D : Set Lattice) :
    (zeroWindingMeasure n).bind
        (fun ω => (zeroWindingExteriorConditionalLaw n D ω).toMeasure) =
      zeroWindingMeasure n := by
  calc
    (zeroWindingMeasure n).bind
        (fun ω => (zeroWindingExteriorConditionalLaw n D ω).toMeasure) =
        ((PMF.uniformOfFintype (ZeroWindingEnvironment n)).bind
          (zeroWindingExteriorConditionalLaw n D)).toMeasure :=
      pmf_toMeasure_bind _ _
    _ = (PMF.uniformOfFintype (ZeroWindingEnvironment n)).toMeasure :=
      congrArg PMF.toMeasure (zeroWindingMeasure_bind_exteriorConditionalLaw n D)
    _ = zeroWindingMeasure n := rfl

/-- The resampled law after the original periodic lift to full-plane environments. -/
noncomputable def zeroWindingExteriorResamplingFiniteVolumeMeasure (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (D : Set Lattice) : Measure Environment :=
  Measure.map (fun ω : ZeroWindingEnvironment n => periodicLift ω.1)
    ((PMF.uniformOfFintype (ZeroWindingEnvironment n)).bind
      (zeroWindingExteriorConditionalLaw n D)).toMeasure

/-- **DLR invariance of the actual sampled torus lifts.**  No dihedral or other
averaging is applied to the environment law. -/
theorem zeroWindingExteriorResamplingFiniteVolumeMeasure_eq (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (D : Set Lattice) :
    zeroWindingExteriorResamplingFiniteVolumeMeasure n D =
      zeroWindingFiniteVolumeMeasure n := by
  rw [zeroWindingExteriorResamplingFiniteVolumeMeasure,
    zeroWindingMeasure_bind_exteriorConditionalLaw]
  rfl

/-- Probability-measure packaging of the resampled original torus lifts. -/
noncomputable def zeroWindingExteriorResamplingProbability (k : ℕ) (D : Set Lattice) :
    ProbabilityMeasure Environment :=
  ⟨zeroWindingExteriorResamplingFiniteVolumeMeasure (2 * (k + 1)) D,
    Measure.isProbabilityMeasure_map (measurable_zeroWindingLift _).aemeasurable⟩

@[simp] theorem zeroWindingExteriorResamplingProbability_eq (k : ℕ) (D : Set Lattice) :
    zeroWindingExteriorResamplingProbability k D = zeroWindingProbability k := by
  apply ProbabilityMeasure.toMeasure_injective
  exact zeroWindingExteriorResamplingFiniteVolumeMeasure_eq (2 * (k + 1)) D

/-- **Finite-to-full-plane compatibility bridge.**  If the resampled original
lifts are proved to converge weakly along the same subsequence, their limit is
necessarily the original zero-winding cluster.  This isolates the analytic
input for a limiting DLR argument; it does not assert that input. -/
theorem zeroWinding_cluster_eq_of_exteriorResampling_tendsto
    {π ν : ProbabilityMeasure Environment} {φ : ℕ → ℕ} (D : Set Lattice)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (hresampling : Tendsto
      (zeroWindingExteriorResamplingProbability (D := D) ∘ φ) atTop (𝓝 ν)) :
    π = ν := by
  apply tendsto_nhds_unique hlim
  simpa only [Function.comp_def, zeroWindingExteriorResamplingProbability_eq] using
    hresampling

end
end SquareIce.TorusLimit
