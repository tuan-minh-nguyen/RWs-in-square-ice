import SquareIce.Probability.RaySpinkaEligibleNesting
import SquareIce.Probability.RaySpinkaTwoStepScale

set_option maxRecDepth 4000

/-!
# Cardinality ties in outermost-child selection do not determine scale loss

The literal `outermostEssentialGeometry?` chooses an arbitrary maximizer of
`enclosed.card` using `Finset.exists_max_image`.  This file isolates the exact
specification of that choice.  In the presence of the nesting hypothesis used
by the existing outermost theorem, tied maxima have equal domains and hence
equal dyadic scale loss.  Without nesting, this is false.

An explicit two-child catalogue uses the certified rectangular geometries from
`RaySpinkaEligibleNesting`.  The radius-two boxes centred at `0` and `(1,0)`
both have twenty-five points and are eligible children of the radius-four
parent.  Their enclosed exponents at the origin are respectively one and zero,
while the parent's exponent is two.  Thus the two admissible cardinality
maxima have parent-to-child decrements one and two.  The actual chosen output
is proved to lie in this pair, although no claim is made about which member of
the pair `Classical.choose` returns.

This is a counterexample to inferring a uniform decrement from the current
cardinality-maximum specification alone.  It uses the existing deliberately
non-unit-step `nonnestingHeight`; it is not a realization by a square-ice
height, not a domain-complete catalogue, and not a probabilistic scale-loss
theorem.  Neither non-nested child is asserted to satisfy the source-strength
property of enclosing every eligible child.  In fact, the general equality
theorem below shows precisely why the nesting gate removes scale ambiguity.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka

noncomputable section

local instance outermostTiePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

open LoopGeometry

variable {v : ℤ × ℤ}

/-- The entire specification supplied by `Finset.exists_max_image` to the
literal outermost selector: be an eligible member and maximize domain card.
It does not include a nesting or a dyadic-exponent condition. -/
def CardinalityMaximalChild {h : ℤ × ℤ → ℤ}
    (G : Finset (LoopGeometry v)) (parent : EssentialLoopDatum h v)
    (γ : LoopGeometry v) : Prop :=
  γ ∈ essentialChildren G parent ∧
    ∀ δ ∈ essentialChildren G parent, δ.enclosed.card ≤ γ.enclosed.card

/-- The literal classical selector satisfies exactly the cardinality-maximum
specification above. -/
theorem outermostEssentialGeometry?_cardinalityMaximal
    {h : ℤ × ℤ → ℤ} {G : Finset (LoopGeometry v)}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : outermostEssentialGeometry? G parent = some γ) :
    CardinalityMaximalChild G parent γ := by
  unfold outermostEssentialGeometry? at hγ
  split at hγ
  · rename_i hC
    have hspec := Classical.choose_spec ((essentialChildren G parent).exists_max_image
      (fun δ => δ.enclosed.card) hC)
    simp only [Option.some.injEq] at hγ
    subst γ
    exact ⟨hspec.1, hspec.2⟩
  · contradiction

/-- Pairwise nesting collapses every cardinality tie to an actual domain
identity.  Consequently no child-order ambiguity survives this gate. -/
theorem CardinalityMaximalChild.enclosed_eq_of_nested
    {h : ℤ × ℤ → ℤ} {G : Finset (LoopGeometry v)}
    {parent : EssentialLoopDatum h v} {γ δ : LoopGeometry v}
    (hγ : CardinalityMaximalChild G parent γ)
    (hδ : CardinalityMaximalChild G parent δ)
    (hnested : γ.enclosed ⊆ δ.enclosed ∨ δ.enclosed ⊆ γ.enclosed) :
    γ.enclosed = δ.enclosed := by
  have hcard : γ.enclosed.card = δ.enclosed.card :=
    Nat.le_antisymm (hδ.2 γ hγ.1) (hγ.2 δ hδ.1)
  rcases hnested with hgd | hdg
  · exact Finset.eq_of_subset_of_card_le hgd hcard.ge
  · exact (Finset.eq_of_subset_of_card_le hdg hcard.le).symm

/-- In particular, two nested cardinality maxima have exactly the same
parent-to-child dyadic decrement, not merely the same number of vertices. -/
theorem dyadicRadiusDecrement_eq_of_cardinalityMaximal_of_nested
    {h : ℤ × ℤ → ℤ} {G : Finset (LoopGeometry v)}
    {parent : EssentialLoopDatum h v} {γ δ : LoopGeometry v}
    (hγ : CardinalityMaximalChild G parent γ)
    (hδ : CardinalityMaximalChild G parent δ)
    (hnested : γ.enclosed ⊆ δ.enclosed ∨ δ.enclosed ⊆ γ.enclosed) (w : ℤ × ℤ) :
    dyadicRadiusDecrement parent.certificate.enclosed γ.enclosed w =
      dyadicRadiusDecrement parent.certificate.enclosed δ.enclosed w := by
  rw [CardinalityMaximalChild.enclosed_eq_of_nested hγ hδ hnested]

/-- The centred radius-two square, represented by an actual certified
separating geometry. -/
def outermostTieCentreGeometry : LoopGeometry (0 : ℤ × ℤ) :=
  rectangularGeometry 0 2 0 (by norm_num [mem_rectangularBox_iff])

/-- No point of the centred child circuit lies on the radius-four parent
circuit. -/
private lemma outermostTieCentre_not_parent {z : ℤ × ℤ}
    (hz : z ∈ outermostTieCentreGeometry.circuit) :
    z ∉ (rectangularBoundary (0 : ℤ × ℤ) 4).toList := by
  change z ∈ (rectangularBoundary (0 : ℤ × ℤ) 2).toList at hz
  intro hp
  have hc := rectangularBoundary_subset (0 : ℤ × ℤ) 2
    (Finset.mem_toList.mp hz)
  have hp' := mem_rectangularBoundary_iff.mp (Finset.mem_toList.mp hp)
  rw [mem_rectangularBox_iff] at hc
  rw [mem_rectangularBox_iff] at hp'
  rcases hp' with ⟨_, hp⟩
  norm_num at hc hp
  omega

/-- The centred square is an exact eligible child of the existing
`nonnestingParent`. -/
theorem outermostTieCentre_eligible :
    EssentialChildGeometry outermostTieCentreGeometry nonnestingParent := by
  have hval : ∀ z ∈ outermostTieCentreGeometry.circuit, nonnestingHeight z = 2 := by
    intro z hz
    simp [nonnestingHeight, outermostTieCentre_not_parent hz]
  have hcheight : circuitHeight outermostTieCentreGeometry nonnestingHeight = 2 :=
    hval _ (List.head_mem outermostTieCentreGeometry.circuit_ne)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    change z ∈ rectangularBox (0 : ℤ × ℤ) 2 at hz
    change z ∈ rectangularBox (0 : ℤ × ℤ) 4
    rw [mem_rectangularBox_iff] at hz ⊢
    norm_num at hz ⊢
    omega
  · change |circuitHeight outermostTieCentreGeometry nonnestingHeight - 0| = 2
    rw [hcheight]
    norm_num
  · intro z hz
    exact (hval z hz).trans hcheight.symm

/-- The two-child discovered catalogue.  It is deliberately not claimed to be
`EssentialDomainExhaustive`. -/
def outermostTieCatalogue : Finset (LoopGeometry (0 : ℤ × ℤ)) :=
  {outermostTieCentreGeometry, nonnestingRightGeometry}

lemma outermostTieCentre_mem_children :
    outermostTieCentreGeometry ∈
      essentialChildren outermostTieCatalogue nonnestingParent := by
  exact mem_essentialChildren.mpr
    ⟨by simp [outermostTieCatalogue], outermostTieCentre_eligible⟩

lemma outermostTieRight_mem_children :
    nonnestingRightGeometry ∈ essentialChildren outermostTieCatalogue nonnestingParent := by
  exact mem_essentialChildren.mpr
    ⟨by simp [outermostTieCatalogue], nonnestingRight_eligible⟩

lemma outermostTie_children_nonempty :
    (essentialChildren outermostTieCatalogue nonnestingParent).Nonempty :=
  ⟨outermostTieCentreGeometry, outermostTieCentre_mem_children⟩

@[simp] lemma outermostTieCentre_card :
    outermostTieCentreGeometry.enclosed.card = 25 := by
  norm_num [outermostTieCentreGeometry, rectangularGeometry, rectangularBox,
    vertexBox, Finset.card_product]
  decide

@[simp] lemma outermostTieRight_card :
    nonnestingRightGeometry.enclosed.card = 25 := by
  norm_num [nonnestingRightGeometry, rectangularGeometry, rectangularBox,
    vertexBox, Finset.card_product]
  decide

/-- Both members maximize cardinality in their common two-child catalogue. -/
theorem outermostTieCentre_cardinalityMaximal :
    CardinalityMaximalChild outermostTieCatalogue nonnestingParent
      outermostTieCentreGeometry := by
  refine ⟨outermostTieCentre_mem_children, ?_⟩
  intro δ hδ
  have hmem := (mem_essentialChildren.mp hδ).1
  simp only [outermostTieCatalogue, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl <;> simp

/-- The shifted child is another maximum; cardinality cannot distinguish it
from the centred child. -/
theorem outermostTieRight_cardinalityMaximal :
    CardinalityMaximalChild outermostTieCatalogue nonnestingParent
      nonnestingRightGeometry := by
  refine ⟨outermostTieRight_mem_children, ?_⟩
  intro δ hδ
  have hmem := (mem_essentialChildren.mp hδ).1
  simp only [outermostTieCatalogue, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl <;> simp

/-- A radius-one box provides the base case needed to access the parent's
selected exponent. -/
private lemma vertexBox_one_subset_outermostTieParent :
    vertexBox 0 (2 ^ 0) ⊆ nonnestingParent.certificate.enclosed := by
  intro z hz
  change z ∈ rectangularBox (0 : ℤ × ℤ) 4
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hz
  rw [mem_rectangularBox_iff]
  norm_num at hz ⊢
  omega

/-- The radius-two box is exactly the parent's `s = 1` dyadic test up to the
power calculation. -/
private lemma vertexBox_two_subset_outermostTieCentre :
    vertexBox 0 (2 ^ 1) ⊆ outermostTieCentreGeometry.enclosed := by
  intro z hz
  change z ∈ rectangularBox (0 : ℤ × ℤ) 2
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hz
  rw [mem_rectangularBox_iff]
  norm_num at hz ⊢
  omega

/-- The exponent-zero base box is contained in the centred radius-two square. -/
private lemma vertexBox_one_subset_outermostTieCentre :
    vertexBox 0 (2 ^ 0) ⊆ outermostTieCentreGeometry.enclosed := by
  intro z hz
  change z ∈ rectangularBox (0 : ℤ × ℤ) 2
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hz
  rw [mem_rectangularBox_iff]
  norm_num at hz ⊢
  omega

/-- No box of exponent at least two fits in the centred radius-two square. -/
private lemma not_vertexBox_subset_outermostTieCentre_of_two_le
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ vertexBox 0 (2 ^ n) ⊆ outermostTieCentreGeometry.enclosed := by
  intro hbox
  have hz : ((4, 0) : ℤ × ℤ) ∈ vertexBox 0 (2 ^ n) := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
    norm_num
    have hp : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    have hpZ : (4 : ℤ) ≤ (2 : ℤ) ^ n := by exact_mod_cast hp
    omega
  have hm := hbox hz
  change ((4, 0) : ℤ × ℤ) ∈ rectangularBox (0 : ℤ × ℤ) 2 at hm
  norm_num [mem_rectangularBox_iff] at hm

/-- No box of exponent at least three fits in the radius-four parent. -/
private lemma not_vertexBox_subset_outermostTieParent_of_three_le
    {n : ℕ} (hn : 3 ≤ n) :
    ¬ vertexBox 0 (2 ^ n) ⊆ nonnestingParent.certificate.enclosed := by
  intro hbox
  have hz : ((8, 0) : ℤ × ℤ) ∈ vertexBox 0 (2 ^ n) := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
    norm_num
    have hp : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    have hpZ : (8 : ℤ) ≤ (2 : ℤ) ^ n := by exact_mod_cast hp
    omega
  have hm := hbox hz
  change ((8, 0) : ℤ × ℤ) ∈ rectangularBox (0 : ℤ × ℤ) 4 at hm
  norm_num [mem_rectangularBox_iff] at hm

/-- The centred radius-four parent has enclosed exponent exactly two. -/
theorem outermostTieParent_exponent :
    enclosedDyadicExponent nonnestingParent.certificate.enclosed 0 = 2 := by
  apply Nat.le_antisymm
  · by_contra hn
    have hge : 3 ≤ enclosedDyadicExponent nonnestingParent.certificate.enclosed 0 := by
      omega
    apply not_vertexBox_subset_outermostTieParent_of_three_le hge
    exact vertexBox_enclosedDyadicExponent vertexBox_one_subset_outermostTieParent
  · apply le_enclosedDyadicExponent
    intro z hz
    change z ∈ rectangularBox (0 : ℤ × ℤ) 4
    rw [show 2 ^ 2 = 4 by norm_num] at hz
    simpa only [rectangularBox] using hz

/-- The centred child retains exponent exactly one. -/
theorem outermostTieCentre_exponent :
    enclosedDyadicExponent outermostTieCentreGeometry.enclosed 0 = 1 := by
  apply Nat.le_antisymm
  · by_contra hn
    have hge : 2 ≤ enclosedDyadicExponent outermostTieCentreGeometry.enclosed 0 := by
      omega
    apply not_vertexBox_subset_outermostTieCentre_of_two_le hge
    apply vertexBox_enclosedDyadicExponent
    exact vertexBox_one_subset_outermostTieCentre
  · exact le_enclosedDyadicExponent vertexBox_two_subset_outermostTieCentre

/-- The shifted child has exponent zero: `(-2,0)` obstructs every positive
centred dyadic box. -/
theorem outermostTieRight_exponent :
    enclosedDyadicExponent nonnestingRightGeometry.enclosed 0 = 0 := by
  unfold enclosedDyadicExponent
  apply Nat.findGreatest_eq_zero_iff.mpr
  intro n hn _hncard hsub
  have hp : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hpZ : (2 : ℤ) ≤ (2 : ℤ) ^ n := by exact_mod_cast hp
  have hz : ((-2, 0) : ℤ × ℤ) ∈ vertexBox 0 (2 ^ n) := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
    norm_num [Nat.cast_pow]
    omega
  have hm := hsub hz
  change ((-2, 0) : ℤ × ℤ) ∈ rectangularBox ((1, 0) : ℤ × ℤ) 2 at hm
  norm_num [mem_rectangularBox_iff] at hm

/-- This particular equal-cardinality pair does not satisfy the nesting gate.
This follows from the general equality theorem and the distinct exponents, so
it does not rely on an additional geometric assertion. -/
theorem outermostTie_not_nested :
    ¬ (outermostTieCentreGeometry.enclosed ⊆ nonnestingRightGeometry.enclosed ∨
      nonnestingRightGeometry.enclosed ⊆ outermostTieCentreGeometry.enclosed) := by
  intro hnested
  have heq := CardinalityMaximalChild.enclosed_eq_of_nested
    outermostTieCentre_cardinalityMaximal outermostTieRight_cardinalityMaximal hnested
  have hexp := congrArg (fun D : Finset (ℤ × ℤ) => enclosedDyadicExponent D 0) heq
  rw [outermostTieCentre_exponent, outermostTieRight_exponent] at hexp
  norm_num at hexp

/-- The centred maximum loses exactly one dyadic exponent. -/
theorem outermostTieCentre_decrement :
    dyadicRadiusDecrement nonnestingParent.certificate.enclosed
      outermostTieCentreGeometry.enclosed 0 = 1 := by
  rw [dyadicRadiusDecrement, outermostTieParent_exponent, outermostTieCentre_exponent]

/-- The equal-cardinality shifted maximum loses exactly two exponents. -/
theorem outermostTieRight_decrement :
    dyadicRadiusDecrement nonnestingParent.certificate.enclosed
      nonnestingRightGeometry.enclosed 0 = 2 := by
  rw [dyadicRadiusDecrement, outermostTieParent_exponent, outermostTieRight_exponent]

/-- The actual selector returns some member of this nonempty catalogue. -/
theorem outermostTie_selection_exists :
    ∃ γ : LoopGeometry (0 : ℤ × ℤ),
      outermostEssentialGeometry? outermostTieCatalogue nonnestingParent = some γ := by
  unfold outermostEssentialGeometry?
  rw [dif_pos outermostTie_children_nonempty]
  exact ⟨_, rfl⟩

/-- Whichever tie the actual classical choice resolves, its loss is one of the
two different values one and two. -/
theorem outermostTie_actual_selection_loss {γ : LoopGeometry (0 : ℤ × ℤ)}
    (hγ : outermostEssentialGeometry? outermostTieCatalogue nonnestingParent = some γ) :
    dyadicRadiusDecrement nonnestingParent.certificate.enclosed γ.enclosed 0 = 1 ∨
      dyadicRadiusDecrement nonnestingParent.certificate.enclosed γ.enclosed 0 = 2 := by
  have hmem := (outermostEssentialGeometry?_mem hγ).1
  simp only [outermostTieCatalogue, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact Or.inl outermostTieCentre_decrement
  · exact Or.inr outermostTieRight_decrement

/-- An explicit Boolean tie-breaking parameter.  This is not a redefinition of
`Classical.choose`; it packages the two admissible maximizer choices so their
consequences can be compared exactly. -/
def outermostTieBreak (b : Bool) : LoopGeometry (0 : ℤ × ℤ) :=
  if b then outermostTieCentreGeometry else nonnestingRightGeometry

theorem outermostTieBreak_cardinalityMaximal (b : Bool) :
    CardinalityMaximalChild outermostTieCatalogue nonnestingParent
      (outermostTieBreak b) := by
  cases b
  · exact outermostTieRight_cardinalityMaximal
  · exact outermostTieCentre_cardinalityMaximal

/-- The two valid tie-break orders give different exact decrements. -/
theorem outermostTieBreak_decrement (b : Bool) :
    dyadicRadiusDecrement nonnestingParent.certificate.enclosed
      (outermostTieBreak b).enclosed 0 = if b then 1 else 2 := by
  cases b
  · exact outermostTieRight_decrement
  · exact outermostTieCentre_decrement

/-- The order-dependence is witnessed by equal-cardinality eligible children;
under nesting, `CardinalityMaximalChild.enclosed_eq_of_nested` rules it out. -/
theorem outermost_tie_changes_exponent_and_decrement :
    outermostTieCentreGeometry.enclosed.card = nonnestingRightGeometry.enclosed.card ∧
    enclosedDyadicExponent outermostTieCentreGeometry.enclosed 0 = 1 ∧
    enclosedDyadicExponent nonnestingRightGeometry.enclosed 0 = 0 ∧
    dyadicRadiusDecrement nonnestingParent.certificate.enclosed
      outermostTieCentreGeometry.enclosed 0 ≠
    dyadicRadiusDecrement nonnestingParent.certificate.enclosed
      nonnestingRightGeometry.enclosed 0 := by
  refine ⟨by simp, outermostTieCentre_exponent, outermostTieRight_exponent, ?_⟩
  rw [outermostTieCentre_decrement, outermostTieRight_decrement]
  norm_num

end
end SquareIce.RaySpinka
