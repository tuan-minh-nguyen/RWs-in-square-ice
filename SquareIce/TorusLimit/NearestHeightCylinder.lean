import SquareIce.TorusLimit.HeightCylinderIdentification
import SquareIce.TorusLimit.BalancedWeakLimit

/-!
# Exact nearest-neighbour normalized-height cylinders

Arrow reversal fixes the law of every uniform, balanced, or zero-winding torus.
At the two nearest-neighbour probes below, normalized height *is* an arrow, so
its values are exactly `1` and `-1`.  Consequently both values have mass
`1/2`, already in finite volume and hence at every weak cluster point.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- The exact-value cylinder of the actual full-plane normalized height. -/
def heightValueCylinder (x : Lattice) (a : ℤ) : Set Environment :=
  {ω | normalizedHeightField ω x = a}

lemma measurableSet_heightValueCylinder (x : Lattice) (a : ℤ) :
    MeasurableSet (heightValueCylinder x a) := by
  exact measurableSet_singleton a |>.preimage
    ((measurable_pi_apply x).comp measurable_normalizedHeightField)

lemma heightValueCylinder_mem_finiteHeightCylinders (x : Lattice) (a : ℤ) :
    heightValueCylinder x a ∈ finiteHeightCylinders := by
  let s : Finset Lattice := {x}
  let f : (↥s → ℤ) := fun _ => a
  have h := heightCylinder_mem_finiteHeightCylinders s f
  convert h using 1
  ext ω
  simp [heightValueCylinder, ComponentBandBridge.heightCylinder,
    normalizedHeightField, s, f]

/-- A nearest-neighbour face point, in either coordinate direction. -/
def nearestHeightPoint : Axis → Lattice
  | 0 => (0, 1)
  | 1 => (-1, 0)

/-- The arrow whose value is the normalized height at `nearestHeightPoint`. -/
def nearestHeightArrowPoint : Axis → Lattice
  | 0 => (0, 1)
  | 1 => 0

@[simp] lemma normalizedHeight_nearestHeightPoint (i : Axis) (ω : Environment) :
    normalizedHeightField ω (nearestHeightPoint i) =
      arrow i ω (nearestHeightArrowPoint i) := by
  fin_cases i
  · simpa [nearestHeightPoint, nearestHeightArrowPoint, normalizedHeightField]
      using (normalizedHeight_rep ω (0, 1)).1.symm
  · simpa [nearestHeightPoint, nearestHeightArrowPoint, normalizedHeightField]
      using (normalizedHeight_rep ω 0).2.symm

lemma nearestHeight_pm (i : Axis) (ω : Environment) :
    normalizedHeightField ω (nearestHeightPoint i) = 1 ∨
      normalizedHeightField ω (nearestHeightPoint i) = -1 := by
  rw [normalizedHeight_nearestHeightPoint]
  exact arrow_pm i ω (nearestHeightArrowPoint i)

/-- Reversal identifies an exact-height cylinder with the cylinder at the
opposite value. -/
lemma measureReal_heightValueCylinder_neg_of_reverse
    (μ : Measure Environment)
    (hrev : Measure.map SquareIce.reverse μ = μ) (x : Lattice) (a : ℤ) :
    μ.real (heightValueCylinder x a) = μ.real (heightValueCylinder x (-a)) := by
  have hpre : SquareIce.reverse ⁻¹' heightValueCylinder x a =
      heightValueCylinder x (-a) := by
    ext ω
    simp [heightValueCylinder, normalizedHeightField,
      normalizedHeight_reverse, neg_eq_iff_eq_neg]
  calc
    μ.real (heightValueCylinder x a) =
        (Measure.map SquareIce.reverse μ).real (heightValueCylinder x a) := by
      rw [hrev]
    _ = μ.real (SquareIce.reverse ⁻¹' heightValueCylinder x a) := by
      rw [Measure.real_def, Measure.real_def,
        Measure.map_apply InfiniteVolume.measurable_reverse
          (measurableSet_heightValueCylinder x a)]
    _ = μ.real (heightValueCylinder x (-a)) := by rw [hpre]

/-- Unconditional fair nearest-height cylinder law for any reversal-invariant
probability measure.  No stationarity, uniqueness, or Gibbs input is used. -/
theorem measureReal_nearestHeight_one_of_reverse
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    (hrev : Measure.map SquareIce.reverse μ = μ) (i : Axis) :
    μ.real (heightValueCylinder (nearestHeightPoint i) 1) = 1 / 2 := by
  let A := heightValueCylinder (nearestHeightPoint i) (1 : ℤ)
  let B := heightValueCylinder (nearestHeightPoint i) (-1 : ℤ)
  have hsymm : μ.real A = μ.real B := by
    simpa [A, B] using measureReal_heightValueCylinder_neg_of_reverse μ hrev
      (nearestHeightPoint i) (1 : ℤ)
  have hdisjoint : Disjoint A B := by
    rw [Set.disjoint_left]
    intro ω hA hB
    simp only [A, B, heightValueCylinder, Set.mem_ofPred_eq] at hA hB
    omega
  have hcover : A ∪ B = Set.univ := by
    ext ω
    simp only [A, B, heightValueCylinder, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true]
    exact nearestHeight_pm i ω
  have hsum : μ.real A + μ.real B = 1 := by
    rw [← measureReal_union hdisjoint (measurableSet_heightValueCylinder _ _),
      hcover]
    simp
  linarith

/-- The complementary nearest-height cylinder also has mass one half. -/
theorem measureReal_nearestHeight_neg_one_of_reverse
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    (hrev : Measure.map SquareIce.reverse μ = μ) (i : Axis) :
    μ.real (heightValueCylinder (nearestHeightPoint i) (-1)) = 1 / 2 := by
  rw [← measureReal_heightValueCylinder_neg_of_reverse μ hrev]
  exact measureReal_nearestHeight_one_of_reverse μ hrev i

/-! Specializations to the actual finite-volume square-ice laws. -/

theorem torus_nearestHeight_one (n : ℕ) (i : Axis) :
    (torusProbability n : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) 1) = 1 / 2 :=
  measureReal_nearestHeight_one_of_reverse _
    (finiteVolumeMeasure_reverse (n + 1)) i

theorem torus_nearestHeight_neg_one (n : ℕ) (i : Axis) :
    (torusProbability n : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) (-1)) = 1 / 2 :=
  measureReal_nearestHeight_neg_one_of_reverse _
    (finiteVolumeMeasure_reverse (n + 1)) i

theorem balanced_nearestHeight_one (k : ℕ) (i : Axis) :
    (balancedProbability k : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) 1) = 1 / 2 :=
  measureReal_nearestHeight_one_of_reverse _
    (balancedFiniteVolumeMeasure_reverse (2 * (k + 1))) i

theorem balanced_nearestHeight_neg_one (k : ℕ) (i : Axis) :
    (balancedProbability k : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) (-1)) = 1 / 2 :=
  measureReal_nearestHeight_neg_one_of_reverse _
    (balancedFiniteVolumeMeasure_reverse (2 * (k + 1))) i

theorem zeroWinding_nearestHeight_one (k : ℕ) (i : Axis) :
    (zeroWindingProbability k : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) 1) = 1 / 2 :=
  measureReal_nearestHeight_one_of_reverse _
    (zeroWindingFiniteVolumeMeasure_reverse (2 * (k + 1))) i

theorem zeroWinding_nearestHeight_neg_one (k : ℕ) (i : Axis) :
    (zeroWindingProbability k : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) (-1)) = 1 / 2 :=
  measureReal_nearestHeight_neg_one_of_reverse _
    (zeroWindingFiniteVolumeMeasure_reverse (2 * (k + 1))) i

/-- Any balanced weak cluster has the same exact fair nearest-height law. -/
theorem balanced_cluster_nearestHeight_one
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π)) (i : Axis) :
    (π : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) 1) = 1 / 2 :=
  measureReal_nearestHeight_one_of_reverse _
    (measurePreserving_reverse_of_balanced_cluster hlim).map_eq i

/-- Any both-zero-winding weak cluster has the same exact fair law. -/
theorem zeroWinding_cluster_nearestHeight_one
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π)) (i : Axis) :
    (π : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) 1) = 1 / 2 :=
  measureReal_nearestHeight_one_of_reverse _
    (measurePreserving_reverse_of_zeroWinding_cluster hlim).map_eq i

/-- These particular fixed height-cylinder probabilities are constant, so
they converge to `1/2` along every subsequence (without a cluster premise). -/
theorem tendsto_balanced_nearestHeight_one (φ : ℕ → ℕ) (i : Axis) :
    Tendsto (fun n => (balancedProbability (φ n) : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
  simpa only [balanced_nearestHeight_one] using (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)))

/-- The negative-value nearest-height cylinder at a balanced cluster. -/
theorem balanced_cluster_nearestHeight_neg_one
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π)) (i : Axis) :
    (π : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) (-1)) = 1 / 2 :=
  measureReal_nearestHeight_neg_one_of_reverse _
    (measurePreserving_reverse_of_balanced_cluster hlim).map_eq i

/-- The negative-value nearest-height cylinder at a zero-winding cluster. -/
theorem zeroWinding_cluster_nearestHeight_neg_one
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π)) (i : Axis) :
    (π : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) (-1)) = 1 / 2 :=
  measureReal_nearestHeight_neg_one_of_reverse _
    (measurePreserving_reverse_of_zeroWinding_cluster hlim).map_eq i

/-- Every unconditional torus weak cluster has the fair nearest-height law. -/
theorem torus_cluster_nearestHeight_one
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (torusProbability ∘ φ) atTop (𝓝 π)) (i : Axis) :
    (π : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) 1) = 1 / 2 :=
  measureReal_nearestHeight_one_of_reverse _
    (measurePreserving_reverse_of_torus_cluster hlim).map_eq i

/-- The negative-value nearest-height cylinder at an unconditional cluster. -/
theorem torus_cluster_nearestHeight_neg_one
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (torusProbability ∘ φ) atTop (𝓝 π)) (i : Axis) :
    (π : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) (-1)) = 1 / 2 :=
  measureReal_nearestHeight_neg_one_of_reverse _
    (measurePreserving_reverse_of_torus_cluster hlim).map_eq i

/-- The zero-winding nearest-height probabilities are constant along every
subsequence as well. -/
theorem tendsto_zeroWinding_nearestHeight_one (φ : ℕ → ℕ) (i : Axis) :
    Tendsto (fun n => (zeroWindingProbability (φ n) : Measure Environment).real
      (heightValueCylinder (nearestHeightPoint i) 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
  simpa only [zeroWinding_nearestHeight_one] using (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)))

end
end SquareIce.TorusLimit
