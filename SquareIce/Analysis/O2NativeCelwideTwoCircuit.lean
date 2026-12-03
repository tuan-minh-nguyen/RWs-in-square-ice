import SquareIce.Analysis.O2NativeCelwideVarianceClient
import SquareIce.Analysis.NonperiodicSignedCovarianceBudgetClient
import SquareIce.Components.ComponentNormalizedGlobalGradient
import SquareIce.Components.EnclosingCircuitProbability

set_option autoImplicit false
set_option warningAsError true

/-!
# Fixed-ratio two-circuit ingredients for the native wide variance

Deterministic native-component reconstruction for `lem:celwide.variance`.
-/

open scoped BigOperators ENNReal ProbabilityTheory InnerProductSpace
open MeasureTheory Filter Set Classical

namespace SquareIce.Analysis.O2NativeCelwideTwoCircuit

open SquareIce Components InfiniteVolume TorusLimit
open ComponentBandBridge ComponentBandBridge.ComponentNormalized
open ComponentBandBridge.O1O3ProtectiveBatch

noncomputable section

/-- A propositional nearest-neighbour path can be retained as the computable
path used by the native one-copy reconstruction identity. -/
theorem nonempty_componentFacePath_of_reflTransGen {u v : Lattice}
    (h : Relation.ReflTransGen Adjacent u v) : Nonempty (ComponentFacePath u v) := by
  induction h with
  | refl => exact ⟨ComponentFacePath.refl u⟩
  | tail _ hstep ih => exact ⟨ComponentFacePath.tail ih.some hstep⟩

/-- Every two lattice faces admit a computable nearest-neighbour path. -/
theorem nonempty_componentFacePath (u v : Lattice) : Nonempty (ComponentFacePath u v) :=
  nonempty_componentFacePath_of_reflTransGen (facePath_to_actual u v)

/-- The contribution of one marked component along a finite face path. -/
noncomputable def componentNormalizedPathSum (i : OddFaceIndex) (ω : Environment) :
    {u v : Lattice} → ComponentFacePath u v → ℝ
  | _, _, .refl _ => 0
  | _, _, .tail (v := v) (w := w) p _h =>
      componentNormalizedPathSum i ω p + (normalizedSummand i w ω - normalizedSummand i v ω)

/-- Each component's path contribution telescopes to its endpoint increment. -/
theorem componentNormalizedPathSum_eq_sub {ω : Environment} {u v : Lattice}
    (i : OddFaceIndex) (p : ComponentFacePath u v) :
    componentNormalizedPathSum i ω p = normalizedSummand i v ω - normalizedSummand i u ω := by
  induction p with
  | refl => simp [componentNormalizedPathSum]
  | tail p hstep ih =>
    simp only [componentNormalizedPathSum, ih]
    ring

private theorem summable_normalizedSummand_sub_any {ω : Environment}
    (hfinite : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    {u v : Lattice} (huv : Adjacent u v) :
    Summable (fun i : OddFaceIndex => normalizedSummand i v ω - normalizedSummand i u ω) := by
  rcases evenFace_or_oddFace u with hu | hu
  · exact summable_normalizedSummand_sub huv hu
      (hfinite ⟨v, oddFace_of_even_adjacent huv hu⟩)
  · have hv : EvenFace v := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    have h := summable_normalizedSummand_sub (adjacent_symm huv) hv (hfinite ⟨u, hu⟩)
    have heq : (fun i : OddFaceIndex => normalizedSummand i v ω - normalizedSummand i u ω) =
        (fun i : OddFaceIndex => -(normalizedSummand i u ω - normalizedSummand i v ω)) := by
      funext i
      ring
    rw [heq]
    exact h.neg

private theorem summable_componentNormalizedPathSum {ω : Environment}
    (hfinite : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    {u v : Lattice} (p : ComponentFacePath u v) :
    Summable (fun i : OddFaceIndex => componentNormalizedPathSum i ω p) := by
  induction p with
  | refl => simp [componentNormalizedPathSum]
  | tail p hstep ih =>
    have hgrad : Summable (fun i : OddFaceIndex =>
        normalizedSummand i _ ω - normalizedSummand i _ ω) :=
      summable_normalizedSummand_sub_any hfinite hstep
    simpa only [componentNormalizedPathSum] using ih.add hgrad

/-- The all-component path sum can be interchanged with the finite path,
with summability proved along that same path rather than assumed at values. -/
theorem globalNormalizedPathSum_eq_tsum_componentPathSum {ω : Environment}
    (hfinite : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    {u v : Lattice} (p : ComponentFacePath u v) :
    globalNormalizedPathSum ω p =
      ∑' i : OddFaceIndex, componentNormalizedPathSum i ω p := by
  induction p with
  | refl => simp [componentNormalizedPathSum]
  | tail p hstep ih =>
    have hprev := summable_componentNormalizedPathSum hfinite p
    have hgrad := summable_normalizedSummand_sub_any hfinite hstep
    rw [globalNormalizedPathSum, ih, globalNormalizedGradient]
    simpa only [componentNormalizedPathSum] using (hprev.tsum_add hgrad).symm

/-- Native full-plane reconstruction: a nonzero height increment forces at
least one marked component to have different potentials at the endpoints. -/
theorem exists_componentPotential_ne_of_height_sub_ne_zero {ω : Environment}
    (hfinite : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) {u v : Lattice}
    (hne : normalizedHeight ω u ≠ normalizedHeight ω v) :
    ∃ i : OddFaceIndex,
      componentPotential (normalizedHeight ω) i.1 (hfinite i) u ≠
        componentPotential (normalizedHeight ω) i.1 (hfinite i) v := by
  by_contra hnone
  push Not at hnone
  obtain ⟨p⟩ := nonempty_componentFacePath u v
  have hreconstruct := height_sub_eq_globalNormalizedPathSum hfinite p
  rw [globalNormalizedPathSum_eq_tsum_componentPathSum hfinite p] at hreconstruct
  have hzero : (∑' i : OddFaceIndex, componentNormalizedPathSum i ω p) = 0 := by
    calc
      (∑' i : OddFaceIndex, componentNormalizedPathSum i ω p) =
          ∑' i : OddFaceIndex,
            (normalizedSummand i v ω - normalizedSummand i u ω) := by
        apply tsum_congr
        intro i
        exact componentNormalizedPathSum_eq_sub i p
      _ = ∑' _i : OddFaceIndex, (0 : ℝ) := by
        apply tsum_congr
        intro i
        rw [normalizedSummand, normalizedSummand,
          AEActualBandData.saturatedSummand, AEActualBandData.saturatedSummand]
        rw [componentPotentialOrZero_of_finite (hfinite i),
          componentPotentialOrZero_of_finite (hfinite i), hnone i]
        ring
      _ = 0 := tsum_zero
  rw [hzero] at hreconstruct
  have hzeroInt : normalizedHeight ω v - normalizedHeight ω u = 0 := by
    exact_mod_cast hreconstruct
  exact hne (sub_eq_zero.mp hzeroInt).symm

end

end SquareIce.Analysis.O2NativeCelwideTwoCircuit

namespace SquareIce.Analysis.O2NativeCelwideTwoCircuit

open SquareIce Components InfiniteVolume TorusLimit
open ComponentBandBridge ComponentBandBridge.ComponentNormalized
open ComponentBandBridge.O1O3ProtectiveBatch

noncomputable section

/-- Unequal selected spins at even faces force unequal normalized heights. -/
theorem normalizedHeight_ne_of_evenSpin_ne {ω : Environment} {u v : Lattice}
    (hs : evenSpin (normalizedHeight ω) u ≠ evenSpin (normalizedHeight ω) v) :
    normalizedHeight ω u ≠ normalizedHeight ω v := by
  intro huv
  apply hs
  simp only [evenSpin, huv]

/-- Opposite-signed nested circuits supply a marked component with unequal
potentials at the prescribed inner and outer vertices. -/
theorem exists_componentPotential_ne_of_jordanNestedSignedCircuits
    {ω : Environment} (hfinite : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    {seed : Lattice} {r R : ℕ} {outerSign innerSign : ℤ}
    (A : JordanNestedSignedCircuits (normalizedHeight ω) seed r R outerSign innerSign)
    (hsign : outerSign ≠ innerSign) {u v : Lattice}
    (hu : u ∈ A.outer) (hv : v ∈ A.inner) :
    ∃ i : OddFaceIndex,
      componentPotential (normalizedHeight ω) i.1 (hfinite i) v ≠
        componentPotential (normalizedHeight ω) i.1 (hfinite i) u := by
  apply exists_componentPotential_ne_of_height_sub_ne_zero hfinite
  apply normalizedHeight_ne_of_evenSpin_ne
  rw [evenSpin_mem_signedAgreementPath A.inner_signed.path hv,
    evenSpin_mem_signedAgreementPath A.outer_signed.path hu]
  exact Ne.symm hsign

/-- At an even face an actual component potential is either zero or twice its
seed value.  The odd intermediate value is excluded by parity. -/
theorem componentPotential_eq_zero_or_two_mul_seed_of_evenFace
    {ω : Environment} (i : OddFaceIndex) (hfinite : FiniteComponentAt i.1 ω)
    {z : Lattice} (hz : EvenFace z) :
    componentPotential (normalizedHeight ω) i.1 hfinite z = 0 ∨
      componentPotential (normalizedHeight ω) i.1 hfinite z =
        2 * componentPotential (normalizedHeight ω) i.1 hfinite i.1 := by
  by_cases hzC : z ∈ complementComponent (normalizedHeight ω) i.1
  · exact False.elim (not_evenFace_of_oddFace
      (oddFace_of_mem_complementComponent i.2 hzC) hz)
  have heven : Even (componentPotential (normalizedHeight ω) i.1 hfinite z) :=
    even_componentPotential_of_not_mem (normalizedHeight ω) i.2 hfinite hzC
  rcases componentPotential_values_up_to_sign (normalizedHeight ω) i.2 hfinite z with
    hzero | hseed | htwo
  · exact Or.inl hzero
  · exfalso
    rcases componentPotential_seed_eq_one_or_neg_one (normalizedHeight ω) i.2 hfinite with
      hone | hneg
    · rw [hseed, hone] at heven
      norm_num at heven
    · rw [hseed, hneg] at heven
      norm_num at heven
  · exact Or.inr htwo

/-- Natural-radius and real lattice distance are identical after transposing
the two arguments. -/
theorem cast_latticeRadius_eq_lInfinityDist (x y : Lattice) :
    (latticeRadius x y : ℝ) = lInfinityDist y x := by
  simp [latticeRadius, lInfinityDist, Int.cast_abs, abs_sub_comm]

/-- Nonzero potentials at the centre and at an inner-circuit vertex force the
native dual radius to exceed the inner annulus radius. -/
theorem innerRadius_lt_dualRadius_of_potential_ne_zero
    {ω : Environment} {seed : Lattice} {i : OddFaceIndex}
    (hfinite : FiniteComponentAt i.1 ω)
    {r R : ℕ} {γ : List Lattice}
    (hann : CircuitInAnnulus seed r R γ) {v : Lattice} (hv : v ∈ γ)
    (hv0 : componentPotential (normalizedHeight ω) i.1 hfinite v ≠ 0)
    (hx0 : componentPotential (normalizedHeight ω) i.1 hfinite seed ≠ 0) :
    (r : ℝ) < dualRadius (normalizedHeight ω) i.1 hfinite := by
  have hvfill := mem_dualFill_of_componentPotential_ne_zero hfinite hv0
  have hxfill := mem_dualFill_of_componentPotential_ne_zero hfinite hx0
  have hdist := dist_le_dualRadius_sub_one hfinite hxfill hvfill
  rw [dist_integerToPlane] at hdist
  have hr := (List.forall_iff_forall_mem.mp hann v hv).2
  calc
    (r : ℝ) ≤ (latticeRadius seed v : ℝ) := by exact_mod_cast hr
    _ = lInfinityDist v seed := cast_latticeRadius_eq_lInfinityDist seed v
    _ ≤ dualRadius (normalizedHeight ω) i.1 hfinite - 1 := hdist
    _ < dualRadius (normalizedHeight ω) i.1 hfinite := by linarith

end

end SquareIce.Analysis.O2NativeCelwideTwoCircuit

namespace SquareIce.Analysis.O2NativeCelwideTwoCircuit

open SquareIce Components InfiniteVolume TorusLimit
open ComponentBandBridge ComponentBandBridge.ComponentNormalized
open ComponentBandBridge.O1O3ProtectiveBatch

noncomputable section

/-- An actual component represented inside the outer circuit has the expected
linear-in-annulus upper radius bound. -/
theorem dualRadius_le_of_mem_outerCircuit
    {ω : Environment} {seed : Lattice} {i : OddFaceIndex}
    (hfinite : FiniteComponentAt i.1 ω)
    {r R : ℕ} {outerSign innerSign : ℤ}
    (A : JordanNestedSignedCircuits (normalizedHeight ω) seed r R outerSign innerSign)
    (hibox : i.1 ∈ centeredFaceBox seed R)
    (hi : Pick.toReal i.1 ∈
      boundedComplementInterior (agreementCircuitPolygon A.outer_signed)) :
    dualRadius (normalizedHeight ω) i.1 hfinite ≤ 1 + 4 * (R : ℝ) := by
  exact dualRadius_le_of_enclosing_circuit A.outer_signed A.outer_ann hibox hi hfinite

/-- The two radius estimates in the exact form needed for subsequent dyadic
activation. -/
theorem radius_mem_shell_of_twoCircuit_component
    {ω : Environment} {seed : Lattice} {i : OddFaceIndex}
    (hfinite : FiniteComponentAt i.1 ω)
    {r R : ℕ} {outerSign innerSign : ℤ}
    (A : JordanNestedSignedCircuits (normalizedHeight ω) seed r R outerSign innerSign)
    {v : Lattice} (hv : v ∈ A.inner)
    (hv0 : componentPotential (normalizedHeight ω) i.1 hfinite v ≠ 0)
    (hx0 : componentPotential (normalizedHeight ω) i.1 hfinite seed ≠ 0)
    (hibox : i.1 ∈ centeredFaceBox seed R)
    (hi : Pick.toReal i.1 ∈
      boundedComplementInterior (agreementCircuitPolygon A.outer_signed)) :
    (r : ℝ) < dualRadius (normalizedHeight ω) i.1 hfinite ∧
      dualRadius (normalizedHeight ω) i.1 hfinite ≤ 1 + 4 * (R : ℝ) :=
  ⟨innerRadius_lt_dualRadius_of_potential_ne_zero hfinite A.inner_ann hv hv0 hx0,
    dualRadius_le_of_mem_outerCircuit hfinite A hibox hi⟩

end

end SquareIce.Analysis.O2NativeCelwideTwoCircuit
