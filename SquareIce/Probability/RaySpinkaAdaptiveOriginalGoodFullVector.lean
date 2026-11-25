import SquareIce.Probability.RaySpinkaAdaptiveOriginalGoodVector

/-!
# The full interior output vector of the original adaptive good splice

On the explicit four-pair good event, the first output of the literal original
adaptive splice is packaged as a height function on every point of `diamond 2`.
Its conditional law is the fair two-point law on the restrictions of the plus
and minus second donors. Centre, east, and the coupled centre/east laws are
then obtained by mapping the same full vector law through coordinate
projections. There is no coordinate-independence or off-event assertion.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The finite set of interior coordinates, retained as a subtype so that a
height vector is literally a function on all points of `diamond 2`. -/
abbrev OriginalDiamondInterior := {z : ℤ × ℤ // z ∈ diamond 2}

/-- The centre as an interior coordinate. -/
def originalDiamondInteriorCentre : OriginalDiamondInterior :=
  ⟨0, by norm_num [mem_diamond]⟩

/-- The east neighbour `(1,0)` as an interior coordinate. -/
def originalDiamondInteriorEast : OriginalDiamondInterior :=
  ⟨(1, 0), by norm_num [mem_diamond]⟩

/-- The literal first output height, restricted to the full radius-two
interior. Its failure branch is unchanged from
`originalDiamondSplicedFirstHeight`. -/
noncomputable def originalDiamondSplicedFirstVector
    (q : Unit × (Coloring diamondModel × Coloring diamondModel)) :
    OriginalDiamondInterior → ℤ :=
  fun z => originalDiamondSplicedFirstHeight q z.1

/-- The explicit plus second-donor vector on the full interior. -/
noncomputable def originalDiamondGoodPlusVector : OriginalDiamondInterior → ℤ :=
  fun z => diamondSampledHeight diamondPlus_finite z.1

/-- The explicit minus second-donor vector on the full interior. -/
noncomputable def originalDiamondGoodMinusVector : OriginalDiamondInterior → ℤ :=
  fun z => diamondSampledHeight diamondMinus_finite z.1

/-- Centre projection of an interior height vector. -/
def originalDiamondVectorCentre (v : OriginalDiamondInterior → ℤ) : ℤ :=
  v originalDiamondInteriorCentre

/-- East projection of an interior height vector. -/
def originalDiamondVectorEast (v : OriginalDiamondInterior → ℤ) : ℤ :=
  v originalDiamondInteriorEast

/-- Joint centre/east projection of an interior height vector. -/
def originalDiamondVectorCentreEast (v : OriginalDiamondInterior → ℤ) : ℤ × ℤ :=
  (originalDiamondVectorCentre v, originalDiamondVectorEast v)

/-- On every good pair, the full output vector is exactly the restriction of
its second donor, at every point of `diamond 2`. -/
theorem originalDiamondSplicedFirstVector_of_good
    (q : Unit × (Coloring diamondModel × Coloring diamondModel))
    (hq : q ∈ originalDiamondGoodEvent) :
    originalDiamondSplicedFirstVector q =
      fun z => diamondSampledHeight q.2.2 z.1 := by
  funext z
  exact originalDiamondSplicedFirstHeight_of_good q hq z.2

private lemma originalFullVector_plus_plus :
    originalDiamondSplicedFirstVector
      ((), (diamondPlus_finite, diamondPlus_finite)) =
      originalDiamondGoodPlusVector := by
  rw [originalDiamondSplicedFirstVector_of_good _ ⟨Or.inl rfl, Or.inl rfl⟩]
  rfl

private lemma originalFullVector_plus_minus :
    originalDiamondSplicedFirstVector
      ((), (diamondPlus_finite, diamondMinus_finite)) =
      originalDiamondGoodMinusVector := by
  rw [originalDiamondSplicedFirstVector_of_good _ ⟨Or.inl rfl, Or.inr rfl⟩]
  rfl

private lemma originalFullVector_minus_plus :
    originalDiamondSplicedFirstVector
      ((), (diamondMinus_finite, diamondPlus_finite)) =
      originalDiamondGoodPlusVector := by
  rw [originalDiamondSplicedFirstVector_of_good _ ⟨Or.inr rfl, Or.inl rfl⟩]
  rfl

private lemma originalFullVector_minus_minus :
    originalDiamondSplicedFirstVector
      ((), (diamondMinus_finite, diamondMinus_finite)) =
      originalDiamondGoodMinusVector := by
  rw [originalDiamondSplicedFirstVector_of_good _ ⟨Or.inr rfl, Or.inr rfl⟩]
  rfl

private lemma originalFullVector_diamondPlus_ne_diamondMinus :
    diamondPlus_finite ≠ diamondMinus_finite := by
  intro h
  have hv := congrArg (fun c : Coloring diamondModel => c.1 diamondOrigin) h
  change diamondPlusColor 0 = diamondMinusColor 0 at hv
  rw [diamondPlusColor_zero, diamondMinusColor_zero] at hv
  exact (by decide : (2 : ZMod 3) ≠ 1) hv

/-- Exact point mass of an arbitrary pushforward of the four-pair good law.
The sum has only the four good pairs; it does not enumerate the configuration
space or assign any off-event output value. -/
private lemma originalFullVector_map_apply {α : Type*}
    (F : Unit × (Coloring diamondModel × Coloring diamondModel) → α) (a : α) :
    (originalDiamondGoodPairLaw.map F) a =
      (if a = F ((), (diamondPlus_finite, diamondPlus_finite)) then 1 / 4 else 0) +
      (if a = F ((), (diamondPlus_finite, diamondMinus_finite)) then 1 / 4 else 0) +
      (if a = F ((), (diamondMinus_finite, diamondPlus_finite)) then 1 / 4 else 0) +
      (if a = F ((), (diamondMinus_finite, diamondMinus_finite)) then 1 / 4 else 0) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [PUnit.default_eq_unit]
  let S : Finset (Coloring diamondModel × Coloring diamondModel) :=
    ({diamondPlus_finite, diamondMinus_finite} ×ˢ
      {diamondPlus_finite, diamondMinus_finite})
  have hout : ∀ p ∈ (Finset.univ : Finset (Coloring diamondModel × Coloring diamondModel)),
      p ∉ S → (if a = F ((), p) then originalDiamondGoodPairLaw ((), p) else 0) = 0 := by
    rintro ⟨c, d⟩ _ hp
    have hnot : ¬(DiamondLoopGoodColoring c ∧ DiamondLoopGoodColoring d) := by
      simpa [S, DiamondLoopGoodColoring] using hp
    have hq : ((), (c, d)) ∉ originalDiamondGoodEvent := hnot
    simp [originalDiamondGoodPairLaw_apply, hq]
  rw [← Finset.sum_subset (Finset.subset_univ S) hout]
  simp only [S, Finset.sum_product]
  simp only [Finset.sum_pair originalFullVector_diamondPlus_ne_diamondMinus]
  simp [originalDiamondGoodPairLaw_apply, originalDiamondGoodEvent,
    DiamondLoopGoodColoring]
  ac_rfl

private lemma originalFullVector_inv_four_add_inv_four :
    (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rw [h4, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- The fair two-point law on the two explicit full interior donor vectors.
All interior coordinates are always chosen from the same donor. -/
noncomputable def originalDiamondGoodVectorLaw : PMF (OriginalDiamondInterior → ℤ) :=
  (PMF.uniformOfFintype Bool).map
    (fun b => cond b originalDiamondGoodPlusVector originalDiamondGoodMinusVector)

/-- Pointwise form of the full interior two-vector law. -/
theorem originalDiamondGoodVectorLaw_apply (v : OriginalDiamondInterior → ℤ) :
    originalDiamondGoodVectorLaw v =
      (if v = originalDiamondGoodPlusVector then 1 / 2 else 0) +
        (if v = originalDiamondGoodMinusVector then 1 / 2 else 0) := by
  rw [originalDiamondGoodVectorLaw, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [one_div]

/-- The exact PMF of the literal full first output vector on the original
four-pair good event. -/
theorem originalDiamondGoodPairLaw_map_splicedFirstVector :
    originalDiamondGoodPairLaw.map originalDiamondSplicedFirstVector =
      originalDiamondGoodVectorLaw := by
  classical
  apply PMF.ext
  intro v
  rw [originalFullVector_map_apply, originalDiamondGoodVectorLaw_apply,
    originalFullVector_plus_plus, originalFullVector_plus_minus,
    originalFullVector_minus_plus, originalFullVector_minus_minus]
  by_cases hp : v = originalDiamondGoodPlusVector
  · subst v
    by_cases hm : originalDiamondGoodPlusVector = originalDiamondGoodMinusVector
    · have h := congrArg (fun x : ℝ≥0∞ => x + x)
        originalFullVector_inv_four_add_inv_four
      simpa [hm, one_div, add_assoc] using h
    · simpa [hm, one_div] using originalFullVector_inv_four_add_inv_four
  · by_cases hm : v = originalDiamondGoodMinusVector
    · subst v
      simpa [hp, one_div] using originalFullVector_inv_four_add_inv_four
    · simp [hp, hm]

@[simp] theorem originalDiamondSplicedFirstVector_centre (q) :
    originalDiamondVectorCentre (originalDiamondSplicedFirstVector q) =
      originalDiamondSplicedCentre q := rfl

@[simp] theorem originalDiamondSplicedFirstVector_east (q) :
    originalDiamondVectorEast (originalDiamondSplicedFirstVector q) =
      originalDiamondSplicedEast q := rfl

@[simp] theorem originalDiamondSplicedFirstVector_centreEast (q) :
    originalDiamondVectorCentreEast (originalDiamondSplicedFirstVector q) =
      originalDiamondSplicedCentreEast q := rfl

/-- The centre marginal is exactly a coordinate projection of the full vector
law, and agrees with the previously established fair centre law. -/
theorem originalDiamondGoodVectorLaw_map_centre :
    originalDiamondGoodVectorLaw.map originalDiamondVectorCentre =
      originalDiamondGoodCentreLaw := by
  rw [← originalDiamondGoodPairLaw_map_splicedCentre,
    ← originalDiamondGoodPairLaw_map_splicedFirstVector, PMF.map_comp]
  rfl

/-- The east marginal is exactly a coordinate projection of the full vector
law, and agrees with the previously established fair east law. -/
theorem originalDiamondGoodVectorLaw_map_east :
    originalDiamondGoodVectorLaw.map originalDiamondVectorEast =
      originalDiamondGoodEastLaw := by
  rw [← originalDiamondGoodPairLaw_map_splicedEast,
    ← originalDiamondGoodPairLaw_map_splicedFirstVector, PMF.map_comp]
  rfl

/-- The coupled centre/east marginal is one joint projection of the full
vector law. It is not a product of the two scalar marginals. -/
theorem originalDiamondGoodVectorLaw_map_centreEast :
    originalDiamondGoodVectorLaw.map originalDiamondVectorCentreEast =
      originalDiamondGoodCentreEastLaw := by
  rw [← originalDiamondGoodPairLaw_map_splicedCentreEast,
    ← originalDiamondGoodPairLaw_map_splicedFirstVector, PMF.map_comp]
  rfl

end

end SquareIce.RaySpinka
