import SquareIce.TorusLimit.PlanarLowHeightFiniteEnergy
import SquareIce.TorusLimit.ProtectiveFiniteFibre

set_option warningAsError true

/-!
# Low height does not force a signed agreement circuit

On a flat homogeneous exterior fibre, prescribe either height `0` or `2` at
interior even faces. Planar reflection turns these into `0` or `-2`, so all
the resulting heights are below the boundary level while the two residue
classes have opposite selected spins. A single negative defect on the fixed
period-32 inner diamond therefore gives a low-height completion on which that
diamond is neither a positive nor a negative signed agreement circuit.

The same low-height event nevertheless has the exact `2 ^ (-32)` counting
lower bound supplied by `PlanarLowHeightFiniteEnergy`. This is a sharp
obstruction to deriving a fixed signed-circuit estimate from that FKG bound
alone, not a counterexample to the unsigned low-height bound.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedLowHeightObstruction

open InfiniteVolume DKKLMPolarExplored
open PlanarLowHeightFiniteEnergy ProtectiveFiniteFibre ProjectedSignedLaw

/-- The origin-pinned flat height on the period-32 both-zero torus, with its
origin-pinned two-gauge choice. -/
noncomputable def flatGauge32 : ZeroWindingEnvironment 32 × Bool :=
  (FiniteComponentFlipDLR.flatOddSample 16, false)

lemma twoGaugeHeight_flatGauge32 : twoGaugeHeight flatGauge32 = flatOddHeight := by
  change twoGaugeHeight (FiniteComponentFlipDLR.flatOddSample 16, false) = flatOddHeight
  rw [twoGaugeHeight_false]
  unfold FiniteComponentFlipDLR.flatOddSample
  rw [zeroWindingHeight_environmentOfHeight]
  rfl

/-- Every polar boundary is homogeneous of level zero for the flat height:
marked polar-boundary faces are even by definition. -/
lemma flatGauge32_boundaryHeight (D : PolarDomain 32) :
    Homogeneous.BoundaryHeight D (twoGaugeHeight flatGauge32) := by
  have hp : EvenFace D.plusFace :=
    D.boundary_even D.plusFace (D.plus_sign.trans_ne (by decide))
  refine ⟨?_, ?_⟩
  · rw [twoGaugeHeight_flatGauge32]
    simp [flatOddHeight_apply, hp]
  · intro x hx
    have he : EvenFace x := D.boundary_even x hx
    rw [twoGaugeHeight_flatGauge32]
    simp [flatOddHeight_apply, he, hp]

@[simp] lemma flatGauge32_boundaryLevel (D : PolarDomain 32) :
    twoGaugeHeight flatGauge32 D.plusFace = 0 := by
  rw [twoGaugeHeight_flatGauge32]
  simp [flatOddHeight_apply,
    D.boundary_even D.plusFace (D.plus_sign.trans_ne (by decide))]

/-- A planar completion whose interior even heights are independently `0` or
`2` and whose odd heights are `1`, with flat values everywhere outside the
planar representatives. -/
noncomputable def twoLevelPlanarCompletion (D : PolarDomain 32)
    (σ : Vertex 32 → Bool) : PlanarHeightFibre D flatGauge32 := by
  classical
  let f : Lattice → ℤ := fun x =>
    if x ∈ planarInterior D then evenSpinHeight σ x else flatOddHeight x
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ planarInterior D <;> by_cases hy : y ∈ planarInterior D
    · simpa only [f, if_pos hx, if_pos hy] using evenSpinHeight_oneLipschitz σ x y hxy
    · by_cases hxe : EvenFace x
      · have hyo : OddFace y := oddFace_of_even_adjacent hxy hxe
        have hye : ¬ EvenFace y := not_evenFace_of_oddFace hyo
        simp only [f, if_pos hx, if_neg hy, evenSpinHeight, if_pos hxe,
          flatOddHeight_apply, if_neg hye]
        cases h : σ (vertexMod 32 x) <;> simp
      · have hxo : OddFace x := (evenFace_or_oddFace x).resolve_left hxe
        have hye : EvenFace y := evenFace_of_odd_adjacent (adjacent_symm hxy) hxo
        simp only [f, if_pos hx, if_neg hy, evenSpinHeight, if_neg hxe,
          flatOddHeight_apply, if_pos hye]
        norm_num
    · rw [abs_sub_comm]
      by_cases hye : EvenFace y
      · have hxo : OddFace x := oddFace_of_even_adjacent (adjacent_symm hxy) hye
        have hxe : ¬ EvenFace x := not_evenFace_of_oddFace hxo
        simp only [f, if_pos hy, if_neg hx, evenSpinHeight, if_pos hye,
          flatOddHeight_apply, if_neg hxe]
        cases h : σ (vertexMod 32 y) <;> simp
      · have hyo : OddFace y := (evenFace_or_oddFace y).resolve_left hye
        have hxe : EvenFace x := evenFace_of_odd_adjacent hxy hyo
        simp only [f, if_pos hy, if_neg hx, evenSpinHeight, if_neg hye,
          flatOddHeight_apply, if_pos hxe]
        norm_num
    · simpa only [f, if_neg hx, if_neg hy] using flatOddHeight_oneLipschitz x y hxy
  · intro x hx
    rw [twoGaugeHeight_flatGauge32]
    exact if_neg hx

@[simp] lemma twoLevelPlanarCompletion_apply_inside {D : PolarDomain 32}
    {σ : Vertex 32 → Bool} {x : Lattice} (hx : x ∈ planarInterior D) :
    (twoLevelPlanarCompletion D σ).1 x = evenSpinHeight σ x := by
  classical
  exact if_pos hx

@[simp] lemma twoLevelPlanarCompletion_apply_outside {D : PolarDomain 32}
    {σ : Vertex 32 → Bool} {x : Lattice} (hx : x ∉ planarInterior D) :
    (twoLevelPlanarCompletion D σ).1 x = flatOddHeight x := by
  classical
  exact if_neg hx

lemma evenSpin_evenSpinHeight (σ : Vertex 32 → Bool) {x : Lattice}
    (hx : EvenFace x) :
    evenSpin (evenSpinHeight σ) x = if σ (vertexMod 32 x) then 1 else -1 := by
  cases h : σ (vertexMod 32 x) <;>
    simp [evenSpinHeight, hx, h, evenSpin, signPow]

lemma evenSpin_twoLevelPlanarCompletion {D : PolarDomain 32}
    (σ : Vertex 32 → Bool) {x : Lattice} (hx : x ∈ planarInterior D)
    (hxe : EvenFace x) :
    evenSpin (twoLevelPlanarCompletion D σ).1 x =
      if σ (vertexMod 32 x) then 1 else -1 := by
  unfold evenSpin
  rw [twoLevelPlanarCompletion_apply_inside hx]
  cases h : σ (vertexMod 32 x) <;> simp [evenSpinHeight, hxe, h, signPow]

/-- Reflect a two-level completion about the flat zero boundary. -/
noncomputable def lowReflection (D : PolarDomain 32)
    (hD : InteriorInFundamentalSquare D) (σ : Vertex 32 → Bool) :
    PlanarHeightFibre D flatGauge32 :=
  planarReflection hD (flatGauge32_boundaryHeight D) (twoLevelPlanarCompletion D σ)

lemma lowReflection_apply_inside {D : PolarDomain 32}
    (hD : InteriorInFundamentalSquare D) (σ : Vertex 32 → Bool)
    {x : Lattice} (hx : x ∈ planarInterior D) :
    (lowReflection D hD σ).1 x = -evenSpinHeight σ x := by
  rw [lowReflection, planarReflection_apply_inside hD _ _ hx,
    twoLevelPlanarCompletion_apply_inside hx, flatGauge32_boundaryLevel]
  ring

lemma lowReflection_apply_inside_of_even {D : PolarDomain 32}
    (hD : InteriorInFundamentalSquare D) (σ : Vertex 32 → Bool)
    {x : Lattice} (hx : x ∈ planarInterior D) (hxe : EvenFace x) :
    (lowReflection D hD σ).1 x = if σ (vertexMod 32 x) then 0 else -2 := by
  rw [lowReflection_apply_inside hD σ hx]
  cases h : σ (vertexMod 32 x) <;> simp [evenSpinHeight, hxe, h]

lemma evenSpin_lowReflection {D : PolarDomain 32}
    (hD : InteriorInFundamentalSquare D) (σ : Vertex 32 → Bool)
    {x : Lattice} (hx : x ∈ planarInterior D) (hxe : EvenFace x) :
    evenSpin (lowReflection D hD σ).1 x = if σ (vertexMod 32 x) then 1 else -1 := by
  rw [lowReflection, evenSpin_planarReflection hD _ _ hx hxe]
  exact evenSpin_twoLevelPlanarCompletion σ hx hxe

/-- Every reflected two-level completion lies in the simultaneous low-height
event on any list of interior even faces. -/
lemma lowReflection_mem_lowHeightFamily {D : PolarDomain 32}
    (hD : InteriorInFundamentalSquare D) (σ : Vertex 32 → Bool)
    (γ : List Lattice) (hγ : ∀ z ∈ γ, z ∈ planarInterior D)
    (he : ∀ z ∈ γ, EvenFace z) :
    lowReflection D hD σ ∈
      lowHeightFamily D flatGauge32 γ.toFinset (twoGaugeHeight flatGauge32 D.plusFace) := by
  intro z hz
  have hzγ : z ∈ γ := List.mem_toFinset.mp hz
  rw [flatGauge32_boundaryLevel, lowReflection_apply_inside_of_even hD σ (hγ z hzγ) (he z hzγ)]
  split <;> norm_num

/-- The planar event that a fixed list is a signed agreement circuit of one
of the two signs. -/
def fixedSignedCircuitEitherEvent {L : ℕ} [NeZero L] (D : PolarDomain L)
    (a : ZeroWindingEnvironment L × Bool) (γ : List Lattice) :
    Set (PlanarHeightFibre D a) :=
  {f | SignedAgreementCircuit f.1 1 γ ∨ SignedAgreementCircuit f.1 (-1) γ}

/-- Positive at every residue except the single residue of `x`. -/
def singleNegativeAt (x : Lattice) (v : Vertex 32) : Bool :=
  decide (v ≠ vertexMod 32 x)

/-- Domain-general form of the obstruction. Two distinct interior even
residues on the proposed circuit suffice: make exactly one of them negative.
The reflected completion is low on the whole list but has neither constant
sign. -/
theorem lowHeightFamily_not_subset_fixedSignedCircuitEitherEvent_of_two_vertices
    (D : PolarDomain 32) (hD : InteriorInFundamentalSquare D) (γ : List Lattice)
    (hγ : ∀ z ∈ γ, z ∈ planarInterior D) (he : ∀ z ∈ γ, EvenFace z)
    {x y : Lattice} (hx : x ∈ γ) (hy : y ∈ γ)
    (hxy : vertexMod 32 x ≠ vertexMod 32 y) :
    ¬ lowHeightFamily D flatGauge32 γ.toFinset (twoGaugeHeight flatGauge32 D.plusFace) ⊆
      fixedSignedCircuitEitherEvent D flatGauge32 γ := by
  intro hsub
  let σ : Vertex 32 → Bool := singleNegativeAt x
  let f : PlanarHeightFibre D flatGauge32 := lowReflection D hD σ
  have hfmem : f ∈ lowHeightFamily D flatGauge32 γ.toFinset
      (twoGaugeHeight flatGauge32 D.plusFace) :=
    lowReflection_mem_lowHeightFamily hD σ γ hγ he
  have hxspin : evenSpin f.1 x = -1 := by
    dsimp only [f]
    rw [evenSpin_lowReflection hD σ (hγ x hx) (he x hx)]
    simp [σ, singleNegativeAt]
  have hyspin : evenSpin f.1 y = 1 := by
    dsimp only [f]
    rw [evenSpin_lowReflection hD σ (hγ y hy) (he y hy)]
    simp [σ, singleNegativeAt, Ne.symm hxy]
  have heither := hsub hfmem
  change SignedAgreementCircuit f.1 1 γ ∨ SignedAgreementCircuit f.1 (-1) γ at heither
  rcases heither with hp | hn
  · have hs := evenSpin_mem_signedAgreementPath hp.path hx
    rw [hxspin] at hs
    norm_num at hs
  · have hs := evenSpin_mem_signedAgreementPath hn.path hy
    rw [hyspin] at hs
    norm_num at hs

lemma innerCircuit_mem_planarInterior : ∀ z ∈ innerCircuit, z ∈ planarInterior outerDomain := by
  intro z hz
  exact ⟨innerCircuit_inside_outerDomain z hz,
    vertexRep_vertexMod_of_mem_window 32 hz innerCircuit_mem_window⟩

lemma evenFace_mem_innerCircuit : ∀ z ∈ innerCircuit, EvenFace z := by
  intro z hz
  exact evenFace_mem_signedAgreementPath innerCircuit_flatOdd.path hz

@[simp] lemma innerCircuit_toFinset_card : innerCircuit.toFinset.card = 32 := by
  norm_num [innerCircuit]

/-- One negative defect, at the first vertex of the inner diamond; every other
even-spin residue is positive. -/
def mixedSpin (v : Vertex 32) : Bool := decide (vertexRep 32 v ≠ (24, 16))

lemma mixedSpin_eq_false_iff {v : Vertex 32} :
    mixedSpin v = false ↔ vertexRep 32 v = (24, 16) := by
  simp [mixedSpin]

lemma mixedSpin_at_defect : mixedSpin (vertexMod 32 (24, 16)) = false := by
  apply mixedSpin_eq_false_iff.mpr
  exact vertexRep_vertexMod_of_mem_window 32 (by norm_num [innerCircuit]) innerCircuit_mem_window

lemma mixedSpin_at_second : mixedSpin (vertexMod 32 (23, 17)) = true := by
  have hr : vertexRep 32 (vertexMod 32 (23, 17)) = (23, 17) :=
    vertexRep_vertexMod_of_mem_window 32 (by norm_num [innerCircuit]) innerCircuit_mem_window
  simp [mixedSpin, hr]

/-- The one-defect low-height completion in the genuine flat exterior fibre. -/
noncomputable def mixedLow : PlanarHeightFibre outerDomain flatGauge32 :=
  lowReflection outerDomain outerDomain_interiorMargin mixedSpin

lemma mixedLow_mem_lowHeightFamily :
    mixedLow ∈ lowHeightFamily outerDomain flatGauge32 innerCircuit.toFinset
      (twoGaugeHeight flatGauge32 outerDomain.plusFace) := by
  exact lowReflection_mem_lowHeightFamily outerDomain_interiorMargin mixedSpin
    innerCircuit innerCircuit_mem_planarInterior evenFace_mem_innerCircuit

lemma evenSpin_mixedLow_defect : evenSpin mixedLow.1 (24, 16) = -1 := by
  rw [mixedLow, evenSpin_lowReflection outerDomain_interiorMargin mixedSpin
    (innerCircuit_mem_planarInterior (24, 16) (by norm_num [innerCircuit]))
    (evenFace_mem_innerCircuit (24, 16) (by norm_num [innerCircuit])),
    mixedSpin_at_defect]
  rfl

lemma evenSpin_mixedLow_second : evenSpin mixedLow.1 (23, 17) = 1 := by
  rw [mixedLow, evenSpin_lowReflection outerDomain_interiorMargin mixedSpin
    (innerCircuit_mem_planarInterior (23, 17) (by norm_num [innerCircuit]))
    (evenFace_mem_innerCircuit (23, 17) (by norm_num [innerCircuit])),
    mixedSpin_at_second]
  rfl

lemma mixedLow_not_positive_innerCircuit :
    ¬ SignedAgreementCircuit mixedLow.1 1 innerCircuit := by
  intro C
  have hs := evenSpin_mem_signedAgreementPath C.path (show (24, 16) ∈ innerCircuit by
    norm_num [innerCircuit])
  rw [evenSpin_mixedLow_defect] at hs
  norm_num at hs

lemma mixedLow_not_negative_innerCircuit :
    ¬ SignedAgreementCircuit mixedLow.1 (-1) innerCircuit := by
  intro C
  have hs := evenSpin_mem_signedAgreementPath C.path (show (23, 17) ∈ innerCircuit by
    norm_num [innerCircuit])
  rw [evenSpin_mixedLow_second] at hs
  norm_num at hs

lemma mixedLow_not_mem_fixedSignedCircuitEitherEvent :
    mixedLow ∉ fixedSignedCircuitEitherEvent outerDomain flatGauge32 innerCircuit := by
  exact fun h => h.elim mixedLow_not_positive_innerCircuit mixedLow_not_negative_innerCircuit

/-- The precise failed inclusion. The low-height premise is interior-supported
and contains an explicit member, yet that member has neither signed circuit. -/
theorem lowHeightFamily_not_subset_fixedSignedCircuitEitherEvent :
    ¬ lowHeightFamily outerDomain flatGauge32 innerCircuit.toFinset
        (twoGaugeHeight flatGauge32 outerDomain.plusFace) ⊆
      fixedSignedCircuitEitherEvent outerDomain flatGauge32 innerCircuit := by
  intro hsub
  exact mixedLow_not_mem_fixedSignedCircuitEitherEvent (hsub mixedLow_mem_lowHeightFamily)

/-- The failed inclusion is not vacuous: the same actual planar fibre has the
uniform `2 ^ (-32)` low-height counting lower bound proved by reflection/FKG. -/
theorem inv_two_pow_32_le_innerCircuit_lowHeight_ratio :
    ((2 : ℝ) ^ 32)⁻¹ ≤
      (Nat.card (lowHeightFamily outerDomain flatGauge32 innerCircuit.toFinset
        (twoGaugeHeight flatGauge32 outerDomain.plusFace)) : ℝ) /
      (Nat.card (PlanarHeightFibre outerDomain flatGauge32) : ℝ) := by
  have h := inv_two_pow_le_natCard_lowHeightFamily_div
    outerDomain_interiorMargin (flatGauge32_boundaryHeight outerDomain)
    innerCircuit.toFinset (fun x hx =>
      innerCircuit_mem_planarInterior x (List.mem_toFinset.mp hx))
  simpa only [innerCircuit_toFinset_card] using h

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedLowHeightObstruction
