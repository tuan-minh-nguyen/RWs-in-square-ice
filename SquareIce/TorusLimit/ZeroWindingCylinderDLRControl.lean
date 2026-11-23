import SquareIce.TorusLimit.ZeroWindingNestedDLR
import SquareIce.TorusLimit.FiniteExpectation

/-!
# Fixed-cylinder control for zero-winding DLR fibre averages

This module adds the conditional second-moment content omitted by the bare
nested-kernel identity. Two nested exterior fibres give an orthogonal
decomposition of the smaller-domain fibre average, with the larger-domain
average and the exact nonnegative squared-error defect.

For a weak cluster limit we use only fixed bounded continuous observables on
full-plane environment space. A single fixed observable must represent the
finite-torus fibre average after periodic lifting. No convergence of
resampled measures is inferred or assumed.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

local instance cylinderDLRPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Integration of a real observable against a finite PMF bind is iterated
integration. This finite form avoids any implicit integrability limit. -/
theorem integral_pmf_bind {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    ∫ z, f z ∂(p.bind q).toMeasure =
      ∫ x, (∫ z, f z ∂(q x).toMeasure) ∂p.toMeasure := by
  classical
  have hbind (z : β) : ((p.bind q) z).toReal =
      ∑ x, (p x).toReal * (q x z).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp_rw [ENNReal.toReal_mul]
    · intro x hx
      exact ENNReal.mul_ne_top (p.apply_ne_top x) ((q x).apply_ne_top z)
  rw [PMF.integral_eq_sum (p.bind q) f, PMF.integral_eq_sum p]
  simp_rw [PMF.integral_eq_sum, smul_eq_mul, hbind, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro z hz
  ring

/-- The exact conditional expectation on a uniform relation fibre. -/
noncomputable def relationFiberExpectation {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (r : α → α → Prop) (hrefl : ∀ x, r x x) (f : α → ℝ) (x : α) : ℝ :=
  ∫ y, f y ∂(uniformRelationFiberLaw r hrefl x).toMeasure

lemma relationFiberExpectation_eq_of_related {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {r : α → α → Prop} (hrefl : ∀ x, r x x)
    (hsymm : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    {x y : α} (hxy : r x y) (f : α → ℝ) :
    relationFiberExpectation r hrefl f x = relationFiberExpectation r hrefl f y := by
  unfold relationFiberExpectation
  rw [uniformRelationFiberLaw_eq_of_related hrefl hsymm htrans hxy]

lemma relationFiberExpectation_const {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (r : α → α → Prop) (hrefl : ∀ x, r x x) (c : ℝ) (x : α) :
    relationFiberExpectation r hrefl (fun _ => c) x = c := by
  unfold relationFiberExpectation
  simp

/-- A function constant on the fibres can be pulled out of the fibre integral. -/
lemma relationFiberExpectation_mul_left_of_constOnFiber {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {s : α → α → Prop} (hs_refl : ∀ x, s x x)
    (f g : α → ℝ) (x : α) (hf : ∀ {y}, s x y → f y = f x) :
    relationFiberExpectation s hs_refl (fun y => f y * g y) x =
      f x * relationFiberExpectation s hs_refl g x := by
  classical
  unfold relationFiberExpectation
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : s x y
  · rw [hf hxy]
    simp only [smul_eq_mul]
    ring
  · have hzero : uniformRelationFiberLaw s hs_refl x y = 0 :=
      uniformRelationFiberLaw_apply_of_not_related hs_refl hxy
    simp [hzero]

lemma relationFiberExpectation_mul_right_of_constOnFiber {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {s : α → α → Prop} (hs_refl : ∀ x, s x x)
    (f g : α → ℝ) (x : α) (hg : ∀ {y}, s x y → g y = g x) :
    relationFiberExpectation s hs_refl (fun y => f y * g y) x =
      relationFiberExpectation s hs_refl f x * g x := by
  have h := relationFiberExpectation_mul_left_of_constOnFiber hs_refl g f x hg
  simpa only [mul_comm] using h

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

lemma relationFiberExpectation_of_constOnFiber {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {s : α → α → Prop} (hs_refl : ∀ x, s x x)
    (f : α → ℝ) (x : α) (hf : ∀ {y}, s x y → f y = f x) :
    relationFiberExpectation s hs_refl f x = f x := by
  have h := relationFiberExpectation_mul_left_of_constOnFiber hs_refl f (fun _ => 1) x hf
  simpa only [mul_one, relationFiberExpectation_const] using h

lemma relationFiberExpectation_bind_of_refinement {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {r s : α → α → Prop}
    (hr_refl : ∀ x, r x x)
    (hr_symm : ∀ {x y}, r x y → r y x)
    (hr_trans : ∀ {x y z}, r x y → r y z → r x z)
    (hs_refl : ∀ x, s x x)
    (hs_symm : ∀ {x y}, s x y → s y x)
    (hs_trans : ∀ {x y z}, s x y → s y z → s x z)
    (hrefine : ∀ {x y}, s x y → r x y) (f : α → ℝ) (x : α) :
    relationFiberExpectation r hr_refl (relationFiberExpectation s hs_refl f) x =
      relationFiberExpectation r hr_refl f x := by
  unfold relationFiberExpectation
  rw [← integral_pmf_bind (uniformRelationFiberLaw r hr_refl x)
    (uniformRelationFiberLaw s hs_refl) f]
  rw [uniformRelationFiberLaw_bind_of_refinement hr_refl hr_symm hr_trans
    hs_refl hs_symm hs_trans hrefine]

/-- Exact orthogonality between the refinement increment and the coarse fibre
average. This is a pointwise identity on each coarse fibre. -/
lemma relationFiberExpectation_refinement_orthogonal {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {r s : α → α → Prop}
    (hr_refl : ∀ x, r x x)
    (hr_symm : ∀ {x y}, r x y → r y x)
    (hr_trans : ∀ {x y z}, r x y → r y z → r x z)
    (hs_refl : ∀ x, s x x)
    (hs_symm : ∀ {x y}, s x y → s y x)
    (hs_trans : ∀ {x y z}, s x y → s y z → s x z)
    (hrefine : ∀ {x y}, s x y → r x y) (f : α → ℝ) (x : α) :
    relationFiberExpectation r hr_refl
      (fun y => (relationFiberExpectation s hs_refl f y -
        relationFiberExpectation r hr_refl f y) *
          relationFiberExpectation r hr_refl f y) x = 0 := by
  let A := relationFiberExpectation r hr_refl f
  let B := relationFiberExpectation s hs_refl f
  have hA {y : α} (hxy : r x y) : A y = A x :=
    (relationFiberExpectation_eq_of_related hr_refl hr_symm hr_trans hxy f).symm
  have hEA : relationFiberExpectation r hr_refl A x = A x :=
    relationFiberExpectation_of_constOnFiber hr_refl A x (fun h => hA h)
  have hEB : relationFiberExpectation r hr_refl B x = A x :=
    relationFiberExpectation_bind_of_refinement hr_refl hr_symm hr_trans
      hs_refl hs_symm hs_trans hrefine f x
  have hBA : relationFiberExpectation r hr_refl (fun y => B y * A y) x = A x * A x := by
    rw [relationFiberExpectation_mul_right_of_constOnFiber hr_refl B A x
      (fun h => hA h), hEB]
  have hAA : relationFiberExpectation r hr_refl (fun y => A y * A y) x = A x * A x := by
    rw [relationFiberExpectation_mul_left_of_constOnFiber hr_refl A A x
      (fun h => hA h), hEA]
  change relationFiberExpectation r hr_refl (fun y => (B y - A y) * A y) x = 0
  have hlin : relationFiberExpectation r hr_refl (fun y => (B y - A y) * A y) x =
      relationFiberExpectation r hr_refl (fun y => B y * A y) x -
        relationFiberExpectation r hr_refl (fun y => A y * A y) x := by
    unfold relationFiberExpectation
    simp_rw [sub_mul]
    exact integral_sub Integrable.of_finite Integrable.of_finite
  rw [hlin, hBA, hAA, sub_self]

/-- Transport of a global expectation through a stationary coarse fibre
kernel. -/
lemma integral_relationFiberExpectation_of_bind {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) {r : α → α → Prop} (hr_refl : ∀ x, r x x)
    (hp : p.bind (uniformRelationFiberLaw r hr_refl) = p) (g : α → ℝ) :
    ∫ x, relationFiberExpectation r hr_refl g x ∂p.toMeasure =
      ∫ x, g x ∂p.toMeasure := by
  unfold relationFiberExpectation
  rw [← integral_pmf_bind p (uniformRelationFiberLaw r hr_refl) g, hp]

/-- **Nested uniform-fibre Pythagorean identity.** The smaller-domain fibre
average has the coarse second moment plus the exact squared refinement
error. All probabilities and sums are finite; no limiting martingale theorem
is used. -/
theorem uniformRelation_refinement_pythagoras {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) {r s : α → α → Prop}
    (hr_refl : ∀ x, r x x)
    (hr_symm : ∀ {x y}, r x y → r y x)
    (hr_trans : ∀ {x y z}, r x y → r y z → r x z)
    (hs_refl : ∀ x, s x x)
    (hs_symm : ∀ {x y}, s x y → s y x)
    (hs_trans : ∀ {x y z}, s x y → s y z → s x z)
    (hrefine : ∀ {x y}, s x y → r x y)
    (hp : p.bind (uniformRelationFiberLaw r hr_refl) = p) (f : α → ℝ) :
    ∫ x, (relationFiberExpectation s hs_refl f x) ^ 2 ∂p.toMeasure =
      (∫ x, (relationFiberExpectation r hr_refl f x) ^ 2 ∂p.toMeasure) +
        ∫ x, (relationFiberExpectation s hs_refl f x -
          relationFiberExpectation r hr_refl f x) ^ 2 ∂p.toMeasure := by
  let A := relationFiberExpectation r hr_refl f
  let B := relationFiberExpectation s hs_refl f
  have hcross : ∫ x, (B x - A x) * A x ∂p.toMeasure = 0 := by
    rw [← integral_relationFiberExpectation_of_bind p hr_refl hp
      (fun x => (B x - A x) * A x)]
    have hzero (x : α) : relationFiberExpectation r hr_refl
        (fun y => (B y - A y) * A y) x = 0 :=
      relationFiberExpectation_refinement_orthogonal hr_refl hr_symm hr_trans
        hs_refl hs_symm hs_trans hrefine f x
    simp_rw [hzero]
    simp
  change (∫ x, (B x) ^ 2 ∂p.toMeasure) =
    (∫ x, (A x) ^ 2 ∂p.toMeasure) + ∫ x, (B x - A x) ^ 2 ∂p.toMeasure
  have halg (x : α) : B x ^ 2 =
      A x ^ 2 + (B x - A x) ^ 2 + 2 * ((B x - A x) * A x) := by ring
  have hsumInt : Integrable (fun x => A x ^ 2 + (B x - A x) ^ 2) p.toMeasure :=
    Integrable.of_finite
  have hcrossInt : Integrable (fun x => 2 * ((B x - A x) * A x)) p.toMeasure :=
    Integrable.of_finite
  calc
    (∫ x, (B x) ^ 2 ∂p.toMeasure) =
        ∫ x, (A x ^ 2 + (B x - A x) ^ 2 + 2 * ((B x - A x) * A x)) ∂p.toMeasure :=
      integral_congr_ae (ae_of_all _ halg)
    _ = (∫ x, A x ^ 2 ∂p.toMeasure) + (∫ x, (B x - A x) ^ 2 ∂p.toMeasure) +
        2 * ∫ x, (B x - A x) * A x ∂p.toMeasure := by
      rw [integral_add hsumInt hcrossInt,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul]
    _ = (∫ x, (A x) ^ 2 ∂p.toMeasure) + ∫ x, (B x - A x) ^ 2 ∂p.toMeasure := by
      rw [hcross]
      ring

/-- The coarse conditional second moment is dominated by the fine one, with
no loss and no irritating positive-defect hypothesis. -/
theorem uniformRelation_refinement_secondMoment_le {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) {r s : α → α → Prop}
    (hr_refl : ∀ x, r x x)
    (hr_symm : ∀ {x y}, r x y → r y x)
    (hr_trans : ∀ {x y z}, r x y → r y z → r x z)
    (hs_refl : ∀ x, s x x)
    (hs_symm : ∀ {x y}, s x y → s y x)
    (hs_trans : ∀ {x y z}, s x y → s y z → s x z)
    (hrefine : ∀ {x y}, s x y → r x y)
    (hp : p.bind (uniformRelationFiberLaw r hr_refl) = p) (f : α → ℝ) :
    (∫ x, (relationFiberExpectation r hr_refl f x) ^ 2 ∂p.toMeasure) ≤
      ∫ x, (relationFiberExpectation s hs_refl f x) ^ 2 ∂p.toMeasure := by
  rw [uniformRelation_refinement_pythagoras p hr_refl hr_symm hr_trans
    hs_refl hs_symm hs_trans hrefine hp f]
  have hnonneg : 0 ≤ ∫ x, (relationFiberExpectation s hs_refl f x -
      relationFiberExpectation r hr_refl f x) ^ 2 ∂p.toMeasure :=
    integral_nonneg (fun x => sq_nonneg _)
  linarith

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Canonical expectation of a real observable on an actual zero-winding
exterior-height fibre. -/
noncomputable def zeroWindingExteriorExpectation (n : ℕ) [NeZero n]
    (D : Set Lattice) (f : ZeroWindingEnvironment n → ℝ)
    (ω : ZeroWindingEnvironment n) : ℝ :=
  relationFiberExpectation (SameZeroWindingExterior D)
    (sameZeroWindingExterior_refl D) f ω

/-- **Original zero-winding fixed-domain Pythagorean identity.** For `Δ ⊆ D`,
the `Δ`-exterior fibre expectation is resolved into the coarser `D`-exterior
expectation and its exact squared refinement error. -/
theorem zeroWindingExterior_refinement_pythagoras (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] {D Δ : Set Lattice} (hΔD : Δ ⊆ D)
    (f : ZeroWindingEnvironment n → ℝ) :
    ∫ ω, (zeroWindingExteriorExpectation n Δ f ω) ^ 2 ∂zeroWindingMeasure n =
      (∫ ω, (zeroWindingExteriorExpectation n D f ω) ^ 2 ∂zeroWindingMeasure n) +
        ∫ ω, (zeroWindingExteriorExpectation n Δ f ω -
          zeroWindingExteriorExpectation n D f ω) ^ 2 ∂zeroWindingMeasure n := by
  exact uniformRelation_refinement_pythagoras
    (PMF.uniformOfFintype (ZeroWindingEnvironment n))
    (sameZeroWindingExterior_refl D) sameZeroWindingExterior_symm
    sameZeroWindingExterior_trans (sameZeroWindingExterior_refl Δ)
    sameZeroWindingExterior_symm sameZeroWindingExterior_trans
    (fun h => sameZeroWindingExterior_mono hΔD h)
    (zeroWindingMeasure_bind_exteriorConditionalLaw n D) f

/-- A measurable fixed-cylinder observable is constant on the `Δ`-exterior
fibres. Its second moment then has the exact coarse-conditional decomposition. -/
theorem zeroWindingExterior_fixedCylinder_pythagoras (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] {D Δ : Set Lattice} (hΔD : Δ ⊆ D)
    (f : ZeroWindingEnvironment n → ℝ)
    (hf : ∀ ω {η}, SameZeroWindingExterior Δ ω η → f η = f ω) :
    ∫ ω, (f ω) ^ 2 ∂zeroWindingMeasure n =
      (∫ ω, (zeroWindingExteriorExpectation n D f ω) ^ 2 ∂zeroWindingMeasure n) +
        ∫ ω, (f ω - zeroWindingExteriorExpectation n D f ω) ^ 2
          ∂zeroWindingMeasure n := by
  have hfine (ω : ZeroWindingEnvironment n) :
      zeroWindingExteriorExpectation n Δ f ω = f ω :=
    relationFiberExpectation_of_constOnFiber (sameZeroWindingExterior_refl Δ)
      f ω (fun h => hf ω h)
  simpa only [hfine] using zeroWindingExterior_refinement_pythagoras n hΔD f

/-- The second moment of the coarse conditional expectation of a fixed
measurable cylinder is controlled by the original cylinder second moment. -/
theorem zeroWindingExterior_fixedCylinder_secondMoment_le (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] {D Δ : Set Lattice} (hΔD : Δ ⊆ D)
    (f : ZeroWindingEnvironment n → ℝ)
    (hf : ∀ ω {η}, SameZeroWindingExterior Δ ω η → f η = f ω) :
    (∫ ω, (zeroWindingExteriorExpectation n D f ω) ^ 2 ∂zeroWindingMeasure n) ≤
      ∫ ω, (f ω) ^ 2 ∂zeroWindingMeasure n := by
  rw [zeroWindingExterior_fixedCylinder_pythagoras n hΔD f hf]
  have hnonneg : 0 ≤ ∫ ω, (f ω - zeroWindingExteriorExpectation n D f ω) ^ 2
      ∂zeroWindingMeasure n := integral_nonneg (fun ω => sq_nonneg _)
  linarith

/-- Global conditional Jensen, obtained by taking singleton fibres in the
Pythagorean theorem. -/
theorem uniformRelation_secondMoment_le {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) {r : α → α → Prop}
    (hr_refl : ∀ x, r x x)
    (hr_symm : ∀ {x y}, r x y → r y x)
    (hr_trans : ∀ {x y z}, r x y → r y z → r x z)
    (hp : p.bind (uniformRelationFiberLaw r hr_refl) = p) (f : α → ℝ) :
    (∫ x, (relationFiberExpectation r hr_refl f x) ^ 2 ∂p.toMeasure) ≤
      ∫ x, (f x) ^ 2 ∂p.toMeasure := by
  let s : α → α → Prop := fun x y => x = y
  have hsingle (g : α → ℝ) (x : α) :
      relationFiberExpectation s (fun _ => rfl) g x = g x :=
    relationFiberExpectation_of_constOnFiber (fun _ => rfl) g x
      (fun h => by cases h; rfl)
  have hmono := uniformRelation_refinement_secondMoment_le p
    (r := r) (s := s) hr_refl hr_symm hr_trans (fun _ => rfl)
    (fun h => h.symm) (fun h₁ h₂ => h₁.trans h₂)
    (fun h => h ▸ hr_refl _) hp f
  simpa only [hsingle] using hmono

/-- Conditional Jensen for the actual normalized zero-winding exterior
fibres. Unlike the fixed-cylinder formula, this needs no measurability or
invariance assumption on the real observable. -/
theorem zeroWindingExterior_secondMoment_le (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (D : Set Lattice)
    (f : ZeroWindingEnvironment n → ℝ) :
    (∫ ω, (zeroWindingExteriorExpectation n D f ω) ^ 2 ∂zeroWindingMeasure n) ≤
      ∫ ω, (f ω) ^ 2 ∂zeroWindingMeasure n := by
  exact uniformRelation_secondMoment_le
    (PMF.uniformOfFintype (ZeroWindingEnvironment n))
    (sameZeroWindingExterior_refl D) sameZeroWindingExterior_symm
    sameZeroWindingExterior_trans (zeroWindingMeasure_bind_exteriorConditionalLaw n D) f

lemma integral_zeroWindingMeasure_lift_sq (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (G : Environment →ᵇ ℝ) :
    (∫ ω, (G (periodicLift ω.1)) ^ 2 ∂zeroWindingMeasure n) =
      ∫ x, (G x) ^ 2 ∂zeroWindingFiniteVolumeMeasure n := by
  unfold zeroWindingFiniteVolumeMeasure
  symm
  exact integral_map (μ := zeroWindingMeasure n)
    (φ := fun ω : ZeroWindingEnvironment n => periodicLift ω.1)
    (f := fun x => (G x) ^ 2)
    (measurable_zeroWindingLift n).aemeasurable
    (G.continuous.pow 2).aestronglyMeasurable

/-- **Fixed-cylinder weak-limit transfer.** Let `f` be any bounded continuous
cylinder observable and `F` one fixed bounded continuous observable that, on
*every* positive even torus, is exactly the `D`-exterior fibre expectation of
`f` after the original periodic lift. Its cluster second moment is bounded by
that of `f`. The only limiting inputs are weak integrals of `F²` and `f²`;
there is no blind resampled-measure limit. -/
theorem zeroWinding_cluster_conditional_secondMoment_le
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (D : Set Lattice) (f F : Environment →ᵇ ℝ)
    (hF : ∀ (k : ℕ) (ω : ZeroWindingEnvironment (2 * (k + 1))),
      F (periodicLift ω.1) =
        zeroWindingExteriorExpectation (2 * (k + 1)) D
          (fun η => f (periodicLift η.1)) ω) :
    (∫ x, (F x) ^ 2 ∂(π : Measure Environment)) ≤
      ∫ x, (f x) ^ 2 ∂(π : Measure Environment) := by
  have hfinite (k : ℕ) :
      (∫ x, (F x) ^ 2 ∂zeroWindingFiniteVolumeMeasure (2 * (k + 1))) ≤
        ∫ x, (f x) ^ 2 ∂zeroWindingFiniteVolumeMeasure (2 * (k + 1)) := by
    rw [← integral_zeroWindingMeasure_lift_sq (2 * (k + 1)) F,
      ← integral_zeroWindingMeasure_lift_sq (2 * (k + 1)) f]
    have hmono := zeroWindingExterior_secondMoment_le
      (2 * (k + 1)) D (fun ω => f (periodicLift ω.1))
    simp_rw [hF k]
    exact hmono
  have hFlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (F ^ 2)
  have hflim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (f ^ 2)
  have hFlim' : Tendsto
      (fun k => ∫ x, (F x) ^ 2
        ∂zeroWindingFiniteVolumeMeasure (2 * (φ k + 1))) atTop
      (𝓝 (∫ x, (F x) ^ 2 ∂(π : Measure Environment))) := by
    change Tendsto (fun k => ∫ x, (F x) ^ 2
      ∂zeroWindingFiniteVolumeMeasure (2 * (φ k + 1))) atTop
      (𝓝 (∫ x, (F x) ^ 2 ∂(π : Measure Environment))) at hFlim
    exact hFlim
  have hflim' : Tendsto
      (fun k => ∫ x, (f x) ^ 2
        ∂zeroWindingFiniteVolumeMeasure (2 * (φ k + 1))) atTop
      (𝓝 (∫ x, (f x) ^ 2 ∂(π : Measure Environment))) := by
    change Tendsto (fun k => ∫ x, (f x) ^ 2
      ∂zeroWindingFiniteVolumeMeasure (2 * (φ k + 1))) atTop
      (𝓝 (∫ x, (f x) ^ 2 ∂(π : Measure Environment))) at hflim
    exact hflim
  exact le_of_tendsto_of_tendsto' hFlim' hflim' (fun k => hfinite (φ k))

end
end SquareIce.TorusLimit
