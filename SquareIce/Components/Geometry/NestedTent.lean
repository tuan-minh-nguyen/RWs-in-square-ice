import SquareIce.Components.Heights.LevelLineCost

/-!
# A nondegenerate nested-component square-ice example

The radial tent height below has bounded complementary components on odd
`ℓ¹` spheres. We prove radial confinement directly from `OddOpenStep`.
The radius-three and radius-five components are then used as a concrete
parent/child pair, with an actual child-flip second-moment calculation.
-/

open scoped BigOperators
open Classical

namespace SquareIce
namespace NestedTent

/-- Manhattan radius of a face. -/
def radius (z : ℤ × ℤ) : ℤ := |z.1| + |z.2|

lemma radius_nonneg (z : ℤ × ℤ) : 0 ≤ radius z := by
  unfold radius
  positivity

lemma natAbs_radius (z : ℤ × ℤ) :
    (radius z).natAbs = z.1.natAbs + z.2.natAbs := by
  have h : ((radius z).natAbs : ℤ) = ((z.1.natAbs + z.2.natAbs : ℕ) : ℤ) := by
    rw [Int.natAbs_of_nonneg (radius_nonneg z)]
    simp only [Nat.cast_add, radius, Int.abs_eq_natAbs]
  exact_mod_cast h

/-- A one-Lipschitz radial profile with its maximum at radius four. -/
def profile (r : ℤ) : ℤ := if r ≤ 4 then r else 8 - r

/-- The normalized square-ice height used in this module. -/
def height (z : ℤ × ℤ) : ℤ := profile (radius z)

lemma radius_add_one_cases (a : ℤ) :
    |a + 1| = |a| + 1 ∨ |a + 1| = |a| - 1 := by
  rcases abs_cases a with ha | ha <;>
    rcases abs_cases (a + 1) with ha1 | ha1 <;> omega

lemma radius_sub_one_cases (a : ℤ) :
    |a - 1| = |a| + 1 ∨ |a - 1| = |a| - 1 := by
  have h := radius_add_one_cases (a - 1)
  rw [sub_add_cancel] at h
  rcases abs_cases (a - 1) with ha | ha <;> omega

lemma radius_adjacent {x y : ℤ × ℤ} (hxy : Adjacent x y) :
    radius y = radius x + 1 ∨ radius y = radius x - 1 := by
  rcases hxy with h | h | h | h
  · rw [h]
    rcases radius_add_one_cases x.1 with h | h <;>
      simp only [Prod.fst_add, Prod.snd_add, add_zero, radius] at h ⊢ <;> omega
  · rw [h]
    rcases radius_add_one_cases y.1 with h | h <;>
      simp only [Prod.fst_add, Prod.snd_add, add_zero, radius] at h ⊢ <;> omega
  · rw [h]
    rcases radius_add_one_cases x.2 with h | h <;>
      simp only [Prod.fst_add, Prod.snd_add, add_zero, radius] at h ⊢ <;> omega
  · rw [h]
    rcases radius_add_one_cases y.2 with h | h <;>
      simp only [Prod.fst_add, Prod.snd_add, add_zero, radius] at h ⊢ <;> omega

lemma profile_step {r s : ℤ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : s = r + 1 ∨ s = r - 1) :
    profile s - profile r = 1 ∨ profile s - profile r = -1 := by
  rcases hrs with rfl | rfl <;>
    simp only [profile] <;> split_ifs <;> omega

lemma height_adjacent {x y : ℤ × ℤ} (hxy : Adjacent x y) :
    height y - height x = 1 ∨ height y - height x = -1 := by
  exact profile_step (radius_nonneg x) (radius_nonneg y) (radius_adjacent hxy)

lemma height_zero : height 0 = 0 := by
  norm_num [height, profile, radius]

lemma height_oneLipschitz : OneLipschitz height := by
  intro x y hxy
  rw [abs_sub_comm]
  exact (abs_eq (by omega : (0 : ℤ) ≤ 1)).mpr (height_adjacent hxy)

/-- The radial tent is an actual normalized square-ice height. -/
def normalizedHeight : NormalizedHeight :=
  ⟨height, height_zero, height_oneLipschitz⟩

end NestedTent

namespace NestedTent

/-- An open step of the radial height stays on one Manhattan sphere. -/
lemma radius_eq_of_oddOpenStep {v w : ℤ × ℤ}
    (hvw : OddOpenStep height v w) : radius v = radius w := by
  obtain ⟨_, _, u, z, _, _, huv, huw, hzv, hzw, hs⟩ := hvw
  by_contra hne
  have huv' := radius_adjacent huv
  have huw' := radius_adjacent huw
  have hzv' := radius_adjacent hzv
  have hzw' := radius_adjacent hzw
  have hr : radius u = radius z := by
    rcases huv' with huv' | huv' <;> rcases huw' with huw' | huw' <;>
      rcases hzv' with hzv' | hzv' <;> rcases hzw' with hzw' | hzw' <;> omega
  have heq : height u = height z := by rw [height, height, hr]
  exact hs (by rw [evenSpin, evenSpin, heq])

lemma radius_eq_of_mem_complementComponent {seed v : ℤ × ℤ}
    (hv : v ∈ complementComponent height seed) : radius v = radius seed := by
  change Relation.EqvGen (OddOpenStep height) seed v at hv
  have aux : ∀ {x y : ℤ × ℤ}, Relation.EqvGen (OddOpenStep height) x y →
      radius x = radius y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact radius_eq_of_oddOpenStep hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz
  exact (aux hv).symm

lemma containedInBox_complementComponent (seed : ℤ × ℤ) :
    ContainedInBox (radius seed).natAbs (complementComponent height seed) := by
  intro z hz
  have hr := radius_eq_of_mem_complementComponent hz
  have hR : ((radius seed).natAbs : ℤ) = radius seed :=
    Int.natAbs_of_nonneg (radius_nonneg seed)
  have hsum : |z.1| + |z.2| = radius seed := by
    simpa only [radius] using hr
  have h1 : |z.1| ≤ (radius seed).natAbs := by
    rw [hR]
    calc
      |z.1| ≤ |z.1| + |z.2| := le_add_of_nonneg_right (abs_nonneg z.2)
      _ = radius seed := hsum
  have h2 : |z.2| ≤ (radius seed).natAbs := by
    rw [hR]
    calc
      |z.2| ≤ |z.1| + |z.2| := le_add_of_nonneg_left (abs_nonneg z.1)
      _ = radius seed := hsum
  exact ⟨h1, h2⟩

/-- Every complementary component of the radial height is bounded. -/
theorem finite_complementComponent (seed : ℤ × ℤ) :
    (complementComponent height seed).Finite := by
  refine (boxFaces (radius seed).natAbs).finite_toSet.subset ?_
  intro z hz
  have hbox := containedInBox_complementComponent seed z hz
  change z ∈ boxFaces (radius seed).natAbs
  simp only [boxFaces, Finset.mem_product, Finset.mem_Icc]
  exact ⟨(abs_le.mp (by exact_mod_cast hbox.1)),
    (abs_le.mp (by exact_mod_cast hbox.2))⟩

/-- East-axis exterior faces have zero potential, with an explicit zero-form
path to the canonical exterior anchor. -/
theorem componentPotential_eq_zero_on_east_axis {seed : ℤ × ℤ} {n : ℤ}
    (hC : (complementComponent height seed).Finite)
    (hn : radius seed < n) : componentPotential height seed hC (n, 0) = 0 := by
  let R := finiteCoordinateBound hC
  have hseed_mem : seed ∈ hC.toFinset := (hC.mem_toFinset).2
    (seed_mem_complementComponent height seed)
  have hseed_sup : seed.1.natAbs + seed.2.natAbs ≤ R := by
    apply Finset.le_sup (f := fun w : ℤ × ℤ => w.1.natAbs + w.2.natAbs)
    exact hseed_mem
  have hR_le : R ≤ (radius seed).natAbs := by
    apply Finset.sup_le
    intro w hw
    have hwC := (hC.mem_toFinset).1 hw
    have hr := radius_eq_of_mem_complementComponent hwC
    exact (calc
      w.1.natAbs + w.2.natAbs = (radius w).natAbs := (natAbs_radius w).symm
      _ = (radius seed).natAbs := by rw [hr]).le
  have hR_eq : R = (radius seed).natAbs := by
    apply le_antisymm hR_le
    rw [natAbs_radius]
    exact hseed_sup
  have hRn : (R : ℤ) < n := by
    calc
      (R : ℤ) = radius seed := by
        rw [hR_eq, Int.natAbs_of_nonneg (radius_nonneg seed)]
      _ < n := hn
  have hout : OutsideBox R (n, 0) := by
    apply Or.inl
    change (R : ℤ) < |n|
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ n)]
    exact hRn
  have hp := eq_of_zeroConnected (componentPotential_gradient height seed hC)
    (zeroConnected_to_exteriorAnchor (containedInBox_finiteCoordinateBound hC) hout)
  change componentPotential height seed hC (n, 0) = componentPotential height seed hC
    (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin height) hC).anchor at hp
  rw [componentPotential_anchor height seed hC] at hp
  exact hp

/-- The odd faces at depths three and five in the concrete axial chain. -/
def seedInner : ℤ × ℤ := (3, 0)
def seedChild : ℤ × ℤ := (5, 0)

lemma oddFace_seedInner : OddFace seedInner := by
  norm_num [OddFace, Int.odd_iff, seedInner]

lemma oddFace_seedChild : OddFace seedChild := by
  norm_num [OddFace, Int.odd_iff, seedChild]

lemma finite_inner : (complementComponent height seedInner).Finite :=
  finite_complementComponent seedInner

lemma finite_child : (complementComponent height seedChild).Finite :=
  finite_complementComponent seedChild

@[simp] lemma radius_seedInner : radius seedInner = 3 := by
  norm_num [radius, seedInner]

@[simp] lemma radius_seedChild : radius seedChild = 5 := by
  norm_num [radius, seedChild]

lemma mem_inner_of_radius_three {z : ℤ × ℤ}
    (hz : z ∈ complementComponent height seedInner) : radius z = 3 := by
  simpa using radius_eq_of_mem_complementComponent hz

lemma mem_child_of_radius_five {z : ℤ × ℤ}
    (hz : z ∈ complementComponent height seedChild) : radius z = 5 := by
  simpa using radius_eq_of_mem_complementComponent hz

lemma not_mem_inner_of_radius_ne_three {z : ℤ × ℤ} (hz : radius z ≠ 3) :
    z ∉ complementComponent height seedInner := by
  intro hmem
  exact hz (mem_inner_of_radius_three hmem)

lemma not_mem_child_of_radius_ne_five {z : ℤ × ℤ} (hz : radius z ≠ 5) :
    z ∉ complementComponent height seedChild := by
  intro hmem
  exact hz (mem_child_of_radius_five hmem)

@[simp] lemma seed_mem_inner : seedInner ∈ complementComponent height seedInner :=
  seed_mem_complementComponent height seedInner

@[simp] lemma seed_mem_child : seedChild ∈ complementComponent height seedChild :=
  seed_mem_complementComponent height seedChild

end NestedTent

end SquareIce

namespace SquareIce
namespace NestedTent

@[simp] lemma evenSpin_east_zero : evenSpin height (0, 0) = 1 := by
  norm_num [evenSpin, height, profile, radius, signPow]

@[simp] lemma evenSpin_east_two : evenSpin height (2, 0) = -1 := by
  norm_num [evenSpin, height, profile, radius, signPow]

@[simp] lemma evenSpin_east_four : evenSpin height (4, 0) = 1 := by
  norm_num [evenSpin, height, profile, radius, signPow]

@[simp] lemma evenSpin_east_six : evenSpin height (6, 0) = -1 := by
  norm_num [evenSpin, height, profile, radius, signPow]

@[simp] lemma oddSpin_seedInner : oddSpin height seedInner = -1 := by
  norm_num [oddSpin, seedInner, height, profile, radius, signPow]

@[simp] lemma oddSpin_seedChild : oddSpin height seedChild = -1 := by
  norm_num [oddSpin, seedChild, height, profile, radius, signPow]

lemma potential_inner_axis :
    componentPotential height seedInner finite_inner (0, 0) = 2 ∧
    componentPotential height seedInner finite_inner (3, 0) = 1 ∧
    componentPotential height seedInner finite_inner (4, 0) = 0 := by
  have hfour : componentPotential height seedInner finite_inner (4, 0) = 0 := by
    apply componentPotential_eq_zero_on_east_axis finite_inner
    norm_num [seedInner, radius]
  have h34 := componentPotential_gradient height seedInner finite_inner
    (u := ((4, 0) : ℤ × ℤ)) (v := ((3, 0) : ℤ × ℤ))
    (by norm_num [Adjacent])
  rw [componentForm_even_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by exact seed_mem_inner)] at h34
  simp only [one_mul, evenSpin_east_four] at h34
  have h23 := componentPotential_gradient height seedInner finite_inner
    (u := ((2, 0) : ℤ × ℤ)) (v := ((3, 0) : ℤ × ℤ))
    (by norm_num [Adjacent])
  rw [componentForm_even_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by exact seed_mem_inner)] at h23
  simp only [one_mul, evenSpin_east_two] at h23
  have h12 := componentPotential_gradient height seedInner finite_inner
    (u := ((2, 0) : ℤ × ℤ)) (v := ((1, 0) : ℤ × ℤ))
    (by norm_num [Adjacent])
  rw [componentForm_even_not_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by apply not_mem_inner_of_radius_ne_three; norm_num [radius])] at h12
  have h01 := componentPotential_gradient height seedInner finite_inner
    (u := ((0, 0) : ℤ × ℤ)) (v := ((1, 0) : ℤ × ℤ))
    (by norm_num [Adjacent])
  rw [componentForm_even_not_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by apply not_mem_inner_of_radius_ne_three; norm_num [radius])] at h01
  exact ⟨by omega, by omega, hfour⟩

lemma potential_child_axis :
    componentPotential height seedChild finite_child (0, 0) = -2 ∧
    componentPotential height seedChild finite_child (3, 0) = -2 ∧
    componentPotential height seedChild finite_child (4, 0) = -2 ∧
    componentPotential height seedChild finite_child (5, 0) = -1 ∧
    componentPotential height seedChild finite_child (6, 0) = 0 := by
  have hsix : componentPotential height seedChild finite_child (6, 0) = 0 := by
    apply componentPotential_eq_zero_on_east_axis finite_child
    norm_num [seedChild, radius]
  have h56 := componentPotential_gradient height seedChild finite_child
    (u := ((6, 0) : ℤ × ℤ)) (v := ((5, 0) : ℤ × ℤ))
    (by norm_num [Adjacent])
  rw [componentForm_even_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by exact seed_mem_child)] at h56
  simp only [one_mul, evenSpin_east_six] at h56
  have h45 := componentPotential_gradient height seedChild finite_child
    (u := ((4, 0) : ℤ × ℤ)) (v := ((5, 0) : ℤ × ℤ))
    (by norm_num [Adjacent])
  rw [componentForm_even_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by exact seed_mem_child)] at h45
  simp only [one_mul, evenSpin_east_four] at h45
  have h34 := componentPotential_gradient height seedChild finite_child
    (u := ((4, 0) : ℤ × ℤ)) (v := ((3, 0) : ℤ × ℤ))
    (by norm_num [Adjacent])
  rw [componentForm_even_not_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by apply not_mem_child_of_radius_ne_five; norm_num [radius])] at h34
  have h23 := componentPotential_gradient height seedChild finite_child
    (u := ((2, 0) : ℤ × ℤ)) (v := ((3, 0) : ℤ × ℤ))
    (by norm_num [Adjacent])
  rw [componentForm_even_not_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by apply not_mem_child_of_radius_ne_five; norm_num [radius])] at h23
  have h12 := componentPotential_gradient height seedChild finite_child
    (u := ((2, 0) : ℤ × ℤ)) (v := ((1, 0) : ℤ × ℤ))
    (by norm_num [Adjacent])
  rw [componentForm_even_not_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by apply not_mem_child_of_radius_ne_five; norm_num [radius])] at h12
  have h01 := componentPotential_gradient height seedChild finite_child
    (u := ((0, 0) : ℤ × ℤ)) (v := ((1, 0) : ℤ × ℤ))
    (by norm_num [Adjacent])
  rw [componentForm_even_not_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by apply not_mem_child_of_radius_ne_five; norm_num [radius])] at h01
  exact ⟨by omega, by omega, by omega, by omega, hsix⟩

end NestedTent
end SquareIce

namespace SquareIce
namespace NestedTent

lemma inner_child_disjoint :
    Disjoint (complementComponent height seedInner)
      (complementComponent height seedChild) := by
  rw [Set.disjoint_left]
  intro z hzi hzc
  have hi := mem_inner_of_radius_three hzi
  have hc := mem_child_of_radius_five hzc
  omega

/-- Both members of the nested pair genuinely affect the inner odd face. -/
theorem inner_child_active_at_inner_face :
    componentPotential height seedInner finite_inner seedInner ≠ 0 ∧
    componentPotential height seedChild finite_child seedInner ≠ 0 := by
  have hi := potential_inner_axis
  have hc := potential_child_axis
  constructor
  · change componentPotential height seedInner finite_inner (3, 0) ≠ 0
    rw [hi.2.1]
    norm_num
  · change componentPotential height seedChild finite_child (3, 0) ≠ 0
    rw [hc.2.1]
    norm_num

/-- The actual exterior signs on the successive even axial boundaries
alternate from the parent to the child. -/
theorem parent_child_exterior_sign_alternation :
    evenSpin height (4, 0) = 1 ∧ evenSpin height (6, 0) = -1 :=
  ⟨evenSpin_east_four, evenSpin_east_six⟩

lemma flipped_height_east_four :
    componentFlip height seedChild finite_child (4, 0) = 4 := by
  have hp := potential_child_axis
  have hp0 : componentPotential height seedChild finite_child 0 = -2 := hp.1
  rw [componentFlip, oddSpin_seedChild, hp0, hp.2.2.1]
  norm_num [height, profile, radius]

lemma flipped_height_east_five :
    componentFlip height seedChild finite_child (5, 0) = 5 := by
  have hp := potential_child_axis
  have hp0 : componentPotential height seedChild finite_child 0 = -2 := hp.1
  rw [componentFlip, oddSpin_seedChild, hp0, hp.2.2.2.1]
  norm_num [height, profile, radius]

lemma flipped_height_east_six :
    componentFlip height seedChild finite_child (6, 0) = 6 := by
  have hp := potential_child_axis
  have hp0 : componentPotential height seedChild finite_child 0 = -2 := hp.1
  rw [componentFlip, oddSpin_seedChild, hp0, hp.2.2.2.2]
  norm_num [height, profile, radius]

/-- The normalized height after reversing the actual radius-five component. -/
noncomputable def flippedNormalizedHeight : NormalizedHeight :=
  ⟨componentFlip height seedChild finite_child,
    componentFlip_zero height seedChild finite_child height_zero,
    componentFlip_oneLipschitz height_zero height_oneLipschitz
      oddFace_seedChild finite_child⟩

/-- The fair two-state geometric conditioning variable: `false` is the
original height and `true` is its actual child-component reversal. -/
noncomputable def childConfiguration (b : Bool) : NormalizedHeight :=
  if b then flippedNormalizedHeight else normalizedHeight

@[simp] lemma childConfiguration_four (b : Bool) :
    (childConfiguration b).1 (4, 0) = 4 := by
  cases b <;>
    simp [childConfiguration, flippedNormalizedHeight, normalizedHeight,
      flipped_height_east_four, height, profile, radius]

@[simp] lemma childConfiguration_five (b : Bool) :
    (childConfiguration b).1 (5, 0) = if b then 5 else 3 := by
  cases b <;>
    simp [childConfiguration, flippedNormalizedHeight, normalizedHeight,
      flipped_height_east_five, height, profile, radius]

@[simp] lemma childConfiguration_six (b : Bool) :
    (childConfiguration b).1 (6, 0) = if b then 6 else 2 := by
  cases b <;>
    simp [childConfiguration, flippedNormalizedHeight, normalizedHeight,
      flipped_height_east_six, height, profile, radius]

/-- At the parent depth the height is fixed.  At the two following depths the
same cost occurs, and it is precisely the Boolean component sign. -/
theorem child_repeated_cost (b : Bool) :
    (childConfiguration b).1 (5, 0) - (childConfiguration b).1 (4, 0) =
      LevelLine.boolSpin b ∧
    (childConfiguration b).1 (6, 0) - (childConfiguration b).1 (5, 0) =
      LevelLine.boolSpin b := by
  cases b <;> norm_num [LevelLine.boolSpin]

/-- The exact even-child value is `4 + 2ε` under the actual component flip. -/
theorem child_even_value (b : Bool) :
    (((childConfiguration b).1 (6, 0) : ℤ) : ℝ) =
      4 + 2 * ComponentSigns.spin b := by
  cases b <;> norm_num [ComponentSigns.spin]

/-- The child increment over the parent even height. -/
noncomputable def childIncrement (b : Bool) : ℝ :=
  (((childConfiguration b).1 (6, 0) : ℤ) : ℝ) -
    (((childConfiguration b).1 (4, 0) : ℤ) : ℝ)

lemma childIncrement_eq (b : Bool) :
    childIncrement b = 2 * ComponentSigns.spin b := by
  rw [childIncrement, childConfiguration_six, childConfiguration_four]
  cases b <;> norm_num [ComponentSigns.spin]

/-- Exact conditional second moment at even depth six.  This is a fair average
of two implemented normalized heights, not an assertion about the missing
full-plane limiting measure. -/
theorem expect_child_even_sq :
    (𝔼 b : Bool, (((childConfiguration b).1 (6, 0) : ℤ) : ℝ) ^ 2) = 20 := by
  simp_rw [child_even_value]
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  norm_num [ComponentSigns.spin]

/-- The conditional increment is centered and has exact second moment four. -/
theorem expect_childIncrement :
    (𝔼 b : Bool, childIncrement b) = 0 := by
  simp_rw [childIncrement_eq]
  rw [← Finset.mul_expect, ComponentSigns.expect_spin, mul_zero]

theorem expect_childIncrement_sq :
    (𝔼 b : Bool, childIncrement b ^ 2) = 4 := by
  simp_rw [childIncrement_eq, mul_pow, ComponentSigns.spin_sq, mul_one]
  norm_num

end NestedTent
end SquareIce
