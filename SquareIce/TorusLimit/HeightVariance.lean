import SquareIce.TorusLimit.TorusWeakLimit

/-!
# Local height observables and passage of logarithmic bounds to torus limits

A fixed normalized-height evaluation is a finite sum of arrow evaluations, so
height differences and their squares are bounded continuous observables on the
compact cylinder configuration space.  Consequently any eventual uniform
finite-volume second-moment bounds pass to every weak torus cluster point.

The last theorem is a precise reduction, not a proof of DCHLRR.  The latter's
finite zero-winding torus estimate, together with DKKLM's comparison of the
balanced and unconditioned limits, remains an external probability input.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Continuity of an integer signed finite sum whose summands are continuous. -/
lemma continuous_intSum_family (a : ℤ → Environment → ℤ)
    (ha : ∀ k, Continuous (a k)) (n : ℤ) :
    Continuous (fun ω => intSum (fun k => a k ω) n) := by
  cases n with
  | ofNat n =>
      change Continuous (fun ω => ∑ k ∈ Finset.range n, a (k : ℤ) ω)
      exact continuous_finsetSum _ (fun k hk => ha (k : ℤ))
  | negSucc n =>
      change Continuous (-(fun ω => ∑ k ∈ Finset.range (n + 1), a (-(k + 1 : ℤ)) ω))
      exact (continuous_finsetSum (Finset.range (n + 1))
        (fun k hk => ha (-((k : ℤ) + 1)))).neg

lemma continuous_vertical_segment (x : ℤ) :
    Continuous (fun ω => intSum (fun j => verticalForm ω (0, j)) x) := by
  apply continuous_intSum_family
  intro j
  exact continuous_arrow 0 ((0, j) + (0, 1))

lemma continuous_horizontal_segment (y x : ℤ) :
    Continuous (fun ω => intSum (fun i => horizontalForm ω (i, y)) x) := by
  apply continuous_intSum_family
  intro i
  exact (continuous_arrow 1 ((i, y) + (1, 0))).neg

/-- Every fixed normalized-height evaluation is continuous in cylinder
policies, despite the height function itself being unbounded globally. -/
theorem continuous_normalizedHeight_int (x : Lattice) :
    Continuous (fun ω => normalizedHeight ω x) := by
  change Continuous (fun ω => intSum (fun j => verticalForm ω (0, j)) x.2 +
    intSum (fun i => horizontalForm ω (i, x.2)) x.1)
  exact (continuous_vertical_segment x.2).add (continuous_horizontal_segment x.2 x.1)

/-- A normalized-height evaluation cast to the reals. -/
theorem continuous_normalizedHeight_real (x : Lattice) :
    Continuous (fun ω => (normalizedHeight ω x : ℝ)) :=
  Int.cast_continuous.comp (continuous_normalizedHeight_int x)

/-- The real difference of two normalized heights. -/
def heightDifferenceFunction (x y : Lattice) (ω : Environment) : ℝ :=
  (normalizedHeight ω x : ℝ) - normalizedHeight ω y

/-- The square of a fixed height difference. -/
def heightSecondFunction (x y : Lattice) (ω : Environment) : ℝ :=
  (heightDifferenceFunction x y ω) ^ 2

lemma continuous_heightDifferenceFunction (x y : Lattice) :
    Continuous (heightDifferenceFunction x y) :=
  (continuous_normalizedHeight_real x).sub (continuous_normalizedHeight_real y)

lemma continuous_heightSecondFunction (x y : Lattice) :
    Continuous (heightSecondFunction x y) :=
  (continuous_heightDifferenceFunction x y).pow 2

/-- A fixed height difference as a continuous map. -/
def heightSecondContinuous (x y : Lattice) : C(Environment, ℝ) where
  toFun := heightSecondFunction x y
  continuous_toFun := continuous_heightSecondFunction x y

/-- A fixed squared height difference as a bounded continuous observable.
Boundedness follows from compactness of the arrow configuration space. -/
def heightSecondObservable (x y : Lattice) : Environment →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact (heightSecondContinuous x y)

@[simp] lemma heightSecondObservable_apply (x y : Lattice) (ω : Environment) :
    heightSecondObservable x y ω = heightSecondFunction x y ω := rfl

/-- Second moment of a fixed height difference under an arbitrary law. -/
noncomputable def heightSecondMoment (μ : Measure Environment) (x y : Lattice) : ℝ :=
  ∫ ω, heightSecondFunction x y ω ∂μ

/-- The corresponding finite-volume moment under the actual uniform torus law
on side `n+1`, pushed forward by periodic lifting. -/
noncomputable def torusHeightSecondMoment (n : ℕ) (x y : Lattice) : ℝ :=
  heightSecondMoment (torusProbability n : Measure Environment) x y

/-- Weak convergence of the torus subsequence identifies the limiting value of
every fixed height-difference second moment. -/
theorem tendsto_torusHeightSecondMoment
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (torusProbability ∘ φ) atTop (𝓝 π)) (x y : Lattice) :
    Tendsto (fun k => torusHeightSecondMoment (φ k) x y) atTop
      (𝓝 (heightSecondMoment (π : Measure Environment) x y)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (heightSecondObservable x y)
  simpa only [Function.comp_def, torusHeightSecondMoment, heightSecondMoment,
    heightSecondObservable_apply] using h

/-- Exact transfer of eventual finite-volume second-moment bounds to any weak
cluster point.  Only the subsequence's convergence and eventual bounds are
used; no stationarity assumption is hidden here. -/
theorem heightSecondMoment_bounds_of_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (torusProbability ∘ φ) atTop (𝓝 π))
    (x y : Lattice) (A B : ℝ)
    (hA : ∀ᶠ n in atTop, A ≤ torusHeightSecondMoment n x y)
    (hB : ∀ᶠ n in atTop, torusHeightSecondMoment n x y ≤ B) :
    A ≤ heightSecondMoment (π : Measure Environment) x y ∧
      heightSecondMoment (π : Measure Environment) x y ≤ B := by
  have ht := tendsto_torusHeightSecondMoment hlim x y
  exact ⟨ge_of_tendsto ht (hφ.tendsto_atTop.eventually hA),
    le_of_tendsto ht (hφ.tendsto_atTop.eventually hB)⟩

/-- Manhattan distance on the full plane. -/
def l1Distance (x y : Lattice) : ℕ :=
  (x.1 - y.1).natAbs + (x.2 - y.2).natAbs

/-- The logarithmic scale in `prop:height.variance`. -/
noncomputable def logL1Distance (x y : Lattice) : ℝ :=
  Real.log (1 + (l1Distance x y : ℝ))

/-- Faithful reduction of `prop:height.variance` to eventual uniform
finite-volume bounds for the actual pushed-forward uniform torus marginals.
The constants and logarithmic factor pass unchanged. -/
theorem log_height_variance_of_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (torusProbability ∘ φ) atTop (𝓝 π))
    (C : ℝ)
    (hbounds : ∀ x y : Lattice, ∀ᶠ n in atTop,
      C⁻¹ * logL1Distance x y ≤ torusHeightSecondMoment n x y ∧
        torusHeightSecondMoment n x y ≤ C * logL1Distance x y) :
    ∀ x y : Lattice,
      C⁻¹ * logL1Distance x y ≤ heightSecondMoment (π : Measure Environment) x y ∧
        heightSecondMoment (π : Measure Environment) x y ≤ C * logL1Distance x y := by
  intro x y
  have ht := tendsto_torusHeightSecondMoment hlim x y
  have he : ∀ᶠ n in atTop,
      C⁻¹ * logL1Distance x y ≤ torusHeightSecondMoment (φ n) x y ∧
        torusHeightSecondMoment (φ n) x y ≤ C * logL1Distance x y :=
    hφ.tendsto_atTop.eventually (hbounds x y)
  have hyUpper : heightSecondMoment (π : Measure Environment) x y ≤
      C * logL1Distance x y := by
    apply le_of_tendsto ht
    filter_upwards [he] with n hn
    exact hn.2
  have hyLower : C⁻¹ * logL1Distance x y ≤ heightSecondMoment (π : Measure Environment) x y := by
    apply ge_of_tendsto ht
    filter_upwards [he] with n hn
    exact hn.1
  exact ⟨hyLower, hyUpper⟩

/-- Reversal symmetry makes a fixed height difference centered, so its second
moment is its variance in the probabilistic sense. -/
theorem integral_heightDifference_eq_zero {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ) (x y : Lattice) :
    ∫ ω, heightDifferenceFunction x y ω ∂μ = 0 := by
  have hchange :
      (∫ ω, heightDifferenceFunction x y (SquareIce.reverse ω) ∂μ) =
        ∫ ω, heightDifferenceFunction x y ω ∂μ := by
    exact MeasurePreserving.integral_comp' (f := InfiniteVolume.reverseEquiv) hrev _
  have hneg : (∫ ω, heightDifferenceFunction x y (SquareIce.reverse ω) ∂μ) =
      -∫ ω, heightDifferenceFunction x y ω ∂μ := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with ω
    simp [heightDifferenceFunction, normalizedHeight_reverse]
    ring
  have hz := hchange.symm.trans hneg
  linarith

end
end SquareIce.TorusLimit
