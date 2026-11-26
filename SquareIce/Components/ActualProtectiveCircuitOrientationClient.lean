import SquareIce.Components.ActualProtectiveCircuitOrientation
import SquareIce.Components.ComponentNormalizedProtectiveTail
import SquareIce.Components.NestedTent

/-!
# Nonconstant clients of the two-orientation circuit package

The numerical radius client consumes the existing positive-circuit input and
charges the new two-orientation union without assuming a sign-interchange law.

The `NestedTent` client checks a separate semantic point about the protective
consumer. Its child component has potential `-2` at both `(3,0)` and `0` and
is active at both faces for the scale `radius / 2`. A singleton marked band
therefore satisfies literal `ShellConstantAt` while having an active component
at both endpoints. In particular, the quiet-event cover used by the earlier
crossing-arm package is a genuinely stronger subset, not a characterization of
`ShellConstantAt`. The band's AE finiteness is an explicit premise, and the
pointwise evaluation is on the actual ice environment of `NestedTent.height`.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Set Filter Classical

namespace SquareIce.ActualProtectiveCircuitOrientationClient

open Components ComponentBandBridge InfiniteVolume
open ComponentBandBridge.ComponentNormalized.ProtectiveTail

noncomputable section

/-- The actual square-ice environment whose normalized height is the explicit
nonconstant `NestedTent` height. -/
noncomputable def nestedTentEnvironment : Environment :=
  environmentHeightEquiv.symm NestedTent.normalizedHeight

@[simp] theorem normalizedHeight_nestedTentEnvironment :
    normalizedHeight nestedTentEnvironment = NestedTent.height := by
  exact congrArg Subtype.val
    (environmentHeightEquiv.apply_symm_apply NestedTent.normalizedHeight)

/-- The explicit child component is finite in that environment. -/
theorem nestedTent_child_finite :
    FiniteComponentAt NestedTent.seedChild nestedTentEnvironment := by
  rw [FiniteComponentAt, normalizedHeight_nestedTentEnvironment]
  exact NestedTent.finite_child

/-- Half the actual child radius, used to put the child in the open-closed
band `(scale, 2 * scale]`. -/
noncomputable def nestedTentChildScale : ℝ :=
  dualRadius NestedTent.height NestedTent.seedChild NestedTent.finite_child / 2

/-- A nonempty one-child AE band. Its statistical premise concerns exactly the
same marked physical component; no empty family or all-environment finiteness
claim is used. -/
noncomputable def singletonChildBand (D : StationaryModel)
    (hfinite : ∀ᵐ ω ∂D.π, FiniteComponentAt NestedTent.seedChild ω) :
    AEActualBandData D Unit where
  seed _ := NestedTent.seedChild
  oddSeed _ := NestedTent.oddFace_seedChild
  seed_injective := by
    intro i j _hij
    cases i
    cases j
    rfl
  scale := nestedTentChildScale
  finiteComponent_ae _ := hfinite

private lemma child_potential_three :
    componentPotential (normalizedHeight nestedTentEnvironment)
      NestedTent.seedChild nestedTent_child_finite (3, 0) = -2 := by
  simp only [normalizedHeight_nestedTentEnvironment]
  exact NestedTent.potential_child_axis.2.1

private lemma child_potential_zero :
    componentPotential (normalizedHeight nestedTentEnvironment)
      NestedTent.seedChild nestedTent_child_finite 0 = -2 := by
  simp only [normalizedHeight_nestedTentEnvironment]
  exact NestedTent.potential_child_axis.1

private lemma child_radius_lower :
    nestedTentChildScale <
      dualRadius (normalizedHeight nestedTentEnvironment)
        NestedTent.seedChild nestedTent_child_finite := by
  simp only [normalizedHeight_nestedTentEnvironment]
  have hr := one_le_dualRadius NestedTent.height NestedTent.seedChild
    NestedTent.finite_child
  unfold nestedTentChildScale
  linarith

private lemma child_radius_upper :
    dualRadius (normalizedHeight nestedTentEnvironment)
        NestedTent.seedChild nestedTent_child_finite ≤
      2 * nestedTentChildScale := by
  simp only [normalizedHeight_nestedTentEnvironment]
  unfold nestedTentChildScale
  linarith

/-- Literal potential constancy coexists with an active child at both faces. -/
theorem nestedTent_shellConstantAt_and_active
    (D : StationaryModel)
    (hfinite : ∀ᵐ ω ∂D.π, FiniteComponentAt NestedTent.seedChild ω) :
    ShellConstantAt (singletonChildBand D hfinite)
        NestedTent.seedInner nestedTentEnvironment ∧
      (singletonChildBand D hfinite).IsActiveAt ()
        NestedTent.seedInner nestedTentEnvironment ∧
      (singletonChildBand D hfinite).IsActiveAt ()
        0 nestedTentEnvironment := by
  refine ⟨?_, ?_, ?_⟩
  · intro i _hi
    cases i
    change componentPotentialOrZero (normalizedHeight nestedTentEnvironment)
      NestedTent.seedChild NestedTent.seedInner =
        componentPotentialOrZero (normalizedHeight nestedTentEnvironment)
          NestedTent.seedChild 0
    rw [componentPotentialOrZero_of_finite nestedTent_child_finite,
      componentPotentialOrZero_of_finite nestedTent_child_finite]
    change componentPotential (normalizedHeight nestedTentEnvironment)
      NestedTent.seedChild nestedTent_child_finite (3, 0) = _
    rw [child_potential_three, child_potential_zero]
  · refine ⟨nestedTent_child_finite, ?_, child_radius_lower, child_radius_upper⟩
    change componentPotential (normalizedHeight nestedTentEnvironment)
      NestedTent.seedChild nestedTent_child_finite (3, 0) ≠ 0
    rw [child_potential_three]
    norm_num
  · refine ⟨nestedTent_child_finite, ?_, child_radius_lower, child_radius_upper⟩
    change componentPotential (normalizedHeight nestedTentEnvironment)
      NestedTent.seedChild nestedTent_child_finite 0 ≠ 0
    rw [child_potential_zero]
    norm_num

/-- Exact numerical form of the preceding semantic test. -/
theorem nestedTent_child_potentials :
    componentPotentialOrZero (normalizedHeight nestedTentEnvironment)
        NestedTent.seedChild NestedTent.seedInner = -2 ∧
      componentPotentialOrZero (normalizedHeight nestedTentEnvironment)
        NestedTent.seedChild 0 = -2 := by
  rw [componentPotentialOrZero_of_finite nestedTent_child_finite,
    componentPotentialOrZero_of_finite nestedTent_child_finite]
  exact ⟨child_potential_three, child_potential_zero⟩

private lemma one_sub_quarter_eq_three_quarters :
    (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 := by
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  rw [h14, h34, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub (1 : ℝ) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  norm_num

/-- At `L = 512`, quarter mass for the old positive event gives a `3 / 4`
failure bound for the full two-orientation union and the actual radius tail. -/
theorem twoOrientation_quarter_client
    (D : StationaryModel) (seed : Lattice)
    (hquarter : (1 / 4 : ℝ≥0∞) ≤
      D.π (actualNestedPositiveCircuitEvent seed 4 64)) :
    D.π (actualTwoOrientationNestedCircuitEvent seed 4 64)ᶜ ≤ 3 / 4 ∧
      D.π {ω | ENNReal.ofReal (512 : ℝ) <
        componentRadiusTop (normalizedHeight ω) seed} ≤ 3 / 4 := by
  have hfloor : ⌊(512 : ℝ) / 8⌋₊ = 64 := by norm_num
  have hp : (1 / 4 : ℝ≥0∞) ≤
      D.π (actualNestedPositiveCircuitEvent seed 4 ⌊(512 : ℝ) / 8⌋₊) := by
    rwa [hfloor]
  have htwo := measure_twoOrientation_compl_le_one_sub_of_positive_mass_le
    D seed 4 ⌊(512 : ℝ) / 8⌋₊ hp
  have hpositive : (1 / 4 : ℝ≥0∞) ≤
      D.π (actualTwoOrientationNestedCircuitEvent seed 4 ⌊(512 : ℝ) / 8⌋₊) :=
    hp.trans (measure_nestedPositiveCircuit_le_measure_twoOrientation D seed 4 _)
  have hradius := measure_radius_gt_le_one_sub_of_twoOrientation_mass
    D seed (show (64 : ℝ) ≤ 512 by norm_num) hpositive
  rw [one_sub_quarter_eq_three_quarters] at htwo hradius
  rw [hfloor] at htwo
  exact ⟨htwo, hradius⟩

end

end SquareIce.ActualProtectiveCircuitOrientationClient
