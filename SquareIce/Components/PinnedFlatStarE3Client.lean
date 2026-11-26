import SquareIce.Components.PinnedFlatStarE3

/-!
# A nonconstant client of the pinned flat-star transport

The sample point is the actual flat-odd, zero-winding square-ice height on the
`2 × 2` torus.  The two marked components are distinct physical singletons.
The test observable is not constant on sign vectors and has exact bound `9`.
The pinned integral is computed as `5`; the two separate integrability
conclusions are also used.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.PinnedE3

open TorusLimit TorusLimit.FlatStar

noncomputable section

/-- The first concrete odd face. -/
def clientX : Lattice := (1, 0)

/-- The second concrete odd face, in a different residue class modulo two. -/
def clientY : Lattice := (0, 1)

lemma oddFace_clientX : OddFace clientX := by
  norm_num [clientX, OddFace, Int.odd_iff]

lemma oddFace_clientY : OddFace clientY := by
  norm_num [clientY, OddFace, Int.odd_iff]

lemma client_residue_ne : vertexMod 2 clientX ≠ vertexMod 2 clientY := by
  intro h
  have hx := congrArg Prod.fst h
  norm_num [clientX, clientY, vertexMod] at hx

/-- An explicit actual square-ice member of the two-flat-star sector. -/
noncomputable def clientFlatOdd : TwoFlatStarEnvironment 2 clientX clientY := by
  let ω₀ := zeroWindingEnvironmentOfHeight 2 (flatOddTorusHeight 1)
  have hx : FlatStarAt (zeroWindingHeight ω₀).1.1 clientX := by
    rw [zeroWindingHeight_environmentOfHeight]
    exact flatStarAt_flatOddHeight oddFace_clientX
  have hy : FlatStarAt (zeroWindingHeight ω₀).1.1 clientY := by
    rw [zeroWindingHeight_environmentOfHeight]
    exact flatStarAt_flatOddHeight oddFace_clientY
  exact ⟨ω₀, hx, hy, client_residue_ne⟩

local instance : Nonempty (TwoFlatStarEnvironment 2 clientX clientY) :=
  ⟨clientFlatOdd⟩

local instance : MeasurableSpace (TwoFlatStarEnvironment 2 clientX clientY) := ⊤

/-- A nonconstant bounded observable on the two actual component signs. -/
def clientObservable (_ω : TwoFlatStarEnvironment 2 clientX clientY)
    (ε : Bool → Bool) : ℝ :=
  ComponentSigns.spin (ε true) * ComponentSigns.spin (ε false) +
    3 * ComponentSigns.spin (ε true) + 5

lemma clientObservable_apply (ω : TwoFlatStarEnvironment 2 clientX clientY)
    (ε : Bool → Bool) :
    clientObservable ω ε =
      ComponentSigns.spin (ε true) * ComponentSigns.spin (ε false) +
        3 * ComponentSigns.spin (ε true) + 5 := rfl

/-- The exact four values include `3`, `1`, `7` and `9`, so the client is not
an expectation-zero or constant-observable test. -/
lemma clientObservable_values (ω : TwoFlatStarEnvironment 2 clientX clientY) :
    clientObservable ω (fun _ => false) = 3 ∧
      clientObservable ω (fun b => !b) = 1 ∧
      clientObservable ω (fun b => b) = 7 ∧
      clientObservable ω (fun _ => true) = 9 := by
  norm_num [clientObservable, ComponentSigns.spin]

lemma abs_clientObservable_le (ω : TwoFlatStarEnvironment 2 clientX clientY)
    (ε : Bool → Bool) : |clientObservable ω ε| ≤ 9 := by
  cases ht : ε true <;> cases hf : ε false <;>
    norm_num [clientObservable, ComponentSigns.spin, ht, hf, abs_le]

/-- Its fair average is exactly five: both the cross product and the single
spin have mean zero. -/
lemma expect_clientObservable (ω : TwoFlatStarEnvironment 2 clientX clientY) :
    (𝔼 ε : Bool → Bool, clientObservable ω ε) = 5 := by
  rw [show (fun ε : Bool → Bool => clientObservable ω ε) =
      (fun ε => ComponentSigns.spin (ε true) * ComponentSigns.spin (ε false) +
        3 * ComponentSigns.spin (ε true) + 5) from funext (clientObservable_apply ω)]
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
    ComponentSigns.expect_spin_pair, ← Finset.mul_expect,
    ComponentSigns.expect_spin_eval]
  norm_num

/-- Both sides are integrable and the actual pinned integral is the numerical
fair mean.  `Set.univ` is an actual selected-field cylinder. -/
theorem client_pinned_integral_eq_five :
    Integrable
        (fun ω => selectedSignObservable Set.univ clientObservable ω
          (physicalSign 2 ω))
        (PMF.uniformOfFintype (TwoFlatStarEnvironment 2 clientX clientY)).toMeasure ∧
      Integrable
        (fun _ω : TwoFlatStarEnvironment 2 clientX clientY => (5 : ℝ))
        (PMF.uniformOfFintype (TwoFlatStarEnvironment 2 clientX clientY)).toMeasure ∧
      (∫ ω, selectedSignObservable Set.univ clientObservable ω
          (physicalSign 2 ω)
          ∂(PMF.uniformOfFintype (TwoFlatStarEnvironment 2 clientX clientY)).toMeasure) = 5 := by
  have h := integral_flatPair_selected_signObservable
    (n := 2) (by decide : Even 2) oddFace_clientX oddFace_clientY
    clientObservable (fun _ _ => rfl) (fun _ _ => rfl)
    Set.univ MeasurableSet.univ
  rcases h with ⟨ha, hf, heq⟩
  have hfair : (fun ω : TwoFlatStarEnvironment 2 clientX clientY =>
      if periodicLift ω.1.1 ∈ Set.univ then
        (𝔼 ε : Bool → Bool, clientObservable ω ε) else 0) = fun _ => (5 : ℝ) := by
    funext ω
    simp only [Set.mem_univ, if_true, expect_clientObservable]
  simp only [Set.mem_univ, if_true, expect_clientObservable] at hf heq
  have hf' : Integrable (fun _ω : TwoFlatStarEnvironment 2 clientX clientY => (5 : ℝ))
      (PMF.uniformOfFintype (TwoFlatStarEnvironment 2 clientX clientY)).toMeasure := hfair ▸ hf
  refine ⟨ha, hf', ?_⟩
  rw [heq, integral_const]
  simp

/-- The concrete sample has the predicted marked good cylinder. -/
theorem client_goodSeeds :
    GoodSeeds {⟨clientX, oddFace_clientX⟩, ⟨clientY, oddFace_clientY⟩}
      (periodicLift clientFlatOdd.1.1) :=
  goodSeeds_flatPair oddFace_clientX oddFace_clientY clientFlatOdd

end

end SquareIce.ComponentBandBridge.CompatibleO1.PinnedE3
