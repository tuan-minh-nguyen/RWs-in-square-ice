/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SquareIce.Components.NonSingletonActualComponentSigns
import SquareIce.TorusLimit.ZeroWindingFiniteDLR
import SquareIce.Components.CoherentE3
import SquareIce.TorusLimit.BalancedConditioning

/-!
# An exact two-component sign fibre on the four-torus

The explicit fibre below is a finite-height/selected-spin cylinder of the
actual uniform zero-winding four-torus law. The complete four-torus height
enumeration shows that it has exactly four points. They carry two disjoint,
non-singleton bounded physical components and their four physical sign
vectors. This is a finite conditional-cylinder theorem, not an arbitrary
`HeightEnsemble`, a full exterior-DLR fibre classification, or a weak limit.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FiniteDoubleDefect

open InfiniteVolume FiniteOrbitExample
open CrossingFirstMoment.OrbitFiniteEnergy
open CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

/-- Two Boolean coordinates, with `true` denoting the first component. -/
def mkSigns (a b : Bool) : Bool → Bool := fun i => if i then a else b

/-- The four admissible height data on the two-defect fibre. -/
def stateData (s : Bool → Bool) : FourData where
  o10 := if s true then 1 else -1
  o30 := if s true then 1 else -1
  o01 := if s false then 1 else -1
  o21 := if s true then 1 else -1
  o03 := if s false then 1 else -1
  o23 := if s true then 1 else -1
  o12 := if s false then 1 else -1
  o32 := if s false then 1 else -1
  e00 := 0
  e20 := if s true then 2 else -2
  e02 := if s false then 2 else -2
  e22 := 0
  e11 := 0
  e31 := 0
  e13 := 0
  e33 := 0

lemma stateData_valid (s : Bool → Bool) : Valid (stateData s) := by
  apply valid_of_allCenters
  cases ha : s true <;> cases hb : s false <;>
    norm_num [AllCentersValid, centerValid, stateData, ha, hb]

/-- An actual periodic normalized height for each of the four sign states. -/
def stateHeight (s : Bool → Bool) : TorusHeight 4 :=
  height (stateData s) (stateData_valid s)

/-- The corresponding actual zero-winding torus configuration. -/
noncomputable def stateEnv (s : Bool → Bool) : ZeroWindingEnvironment 4 :=
  zeroWindingEnvironmentOfHeight 4 (stateHeight s)

@[simp] lemma zeroWindingHeight_stateEnv (s : Bool → Bool) :
    zeroWindingHeight (stateEnv s) = stateHeight s := by
  exact zeroWindingHeight_environmentOfHeight 4 (stateHeight s)

@[simp] lemma stateHeight_apply (s : Bool → Bool) (z : Lattice) :
    (stateHeight s).1.1 z = (stateData s).value (vertexMod 4 z) := rfl

/-- The six even coordinates whose raw heights pin the finite cylinder. -/
def FixedZeroData (d : FourData) : Prop :=
  d.e00 = 0 ∧ d.e22 = 0 ∧ d.e11 = 0 ∧ d.e31 = 0 ∧ d.e13 = 0 ∧ d.e33 = 0

/-- The two defect coordinates carry selected spin `-1`; their raw values are
allowed to change by four under component reversal. -/
def DefectSpinData (d : FourData) : Prop :=
  signPow (d.e20 / 2) = -1 ∧ signPow (d.e02 / 2) = -1

instance fixedZeroDataDecidable (d : FourData) : Decidable (FixedZeroData d) := by
  unfold FixedZeroData
  infer_instance

instance defectSpinDataDecidable (d : FourData) : Decidable (DefectSpinData d) := by
  unfold DefectSpinData
  infer_instance

/-- The literal finite fibre predicate on enumerated four-torus data. -/
def FibreData (d : FourData) : Prop := FixedZeroData d ∧ DefectSpinData d

instance fibreDataDecidable (d : FourData) : Decidable (FibreData d) := by
  unfold FibreData
  infer_instance

/-- The same predicate on an actual periodic normalized height. -/
def HeightFibre (h : TorusHeight 4) : Prop := FibreData (dataOf h)

/-- The finite cylinder in the actual zero-winding four-torus configuration
space. Positivity is witnessed below, not inferred from a zero denominator. -/
def EnvironmentFibre (ω : ZeroWindingEnvironment 4) : Prop :=
  HeightFibre (zeroWindingHeight ω)

lemma fibreData_stateData (s : Bool → Bool) : FibreData (stateData s) := by
  cases ha : s true <;> cases hb : s false <;>
    norm_num [FibreData, FixedZeroData, DefectSpinData, stateData, signPow, ha, hb]

lemma heightFibre_stateHeight (s : Bool → Bool) : HeightFibre (stateHeight s) := by
  rw [HeightFibre, show stateHeight s = height (stateData s) (stateData_valid s) from rfl,
    dataOf_height]
  exact fibreData_stateData s

lemma environmentFibre_stateEnv (s : Bool → Bool) : EnvironmentFibre (stateEnv s) := by
  rw [EnvironmentFibre, zeroWindingHeight_stateEnv]
  exact heightFibre_stateHeight s

/-- A zero-valued centre has neighbours exactly one above or below it. -/
private lemma eq_one_or_neg_one_of_zero_center {a : ℤ} (h : |0 - a| = 1) :
    a = 1 ∨ a = -1 := by
  have h' : |a| = 1 := by simpa only [zero_sub, abs_neg] using h
  exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h'

/-- At a nonpositive-selected-spin defect, the four surrounding odd heights
must have one common sign, and that sign determines whether the raw centre is
`-2` or `2`. This elementary constraint replaces enumeration of all states. -/
private lemma defect_cell_cases {c a b e f : ℤ} (hc : centerValid c a b e f)
    (hs : signPow (c / 2) = -1)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) :
    (a = 1 ∧ b = 1 ∧ e = 1 ∧ f = 1 ∧ c = 2) ∨
      (a = -1 ∧ b = -1 ∧ e = -1 ∧ f = -1 ∧ c = -2) := by
  rcases hc with ⟨hca, hcb, hce, hcf⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  all_goals
    have hcval : c = -2 ∨ c = 0 ∨ c = 2 := by
      have hca' := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hca
      omega
    rcases hcval with rfl | rfl | rfl <;>
      norm_num [signPow] at *

/-- Exhaustive completeness on the actual four-torus search tree. The finite
centre constraints force exactly four data states; no large decisionprocedure
or additional axiom is used. -/
theorem fibreData_cases_of_mem_allData (d : FourData) (hd : d ∈ allData)
    (hf : FibreData d) :
    ∃ a b : Bool, d = stateData (mkSigns a b) := by
  rcases hf with ⟨⟨he00, he22, he11, he31, he13, he33⟩, hs20, hs02⟩
  rcases allCenters_of_mem_allData hd with
    ⟨h0, h00, h20, h02, h22, h11, h31, h13, h33⟩
  rw [he00] at h00
  rw [he22] at h22
  rw [he11] at h11
  rw [he31] at h31
  rw [he13] at h13
  rw [he33] at h33
  rcases h00 with ⟨ha10, ha30, ha01, ha03⟩
  rcases h22 with ⟨ha12, ha32, ha21, ha23⟩
  have ha10' := eq_one_or_neg_one_of_zero_center ha10
  have ha30' := eq_one_or_neg_one_of_zero_center ha30
  have ha01' := eq_one_or_neg_one_of_zero_center ha01
  have ha03' := eq_one_or_neg_one_of_zero_center ha03
  have ha12' := eq_one_or_neg_one_of_zero_center ha12
  have ha32' := eq_one_or_neg_one_of_zero_center ha32
  have ha21' := eq_one_or_neg_one_of_zero_center ha21
  have ha23' := eq_one_or_neg_one_of_zero_center ha23
  have hA := defect_cell_cases h20 hs20 ha10' ha30' ha21' ha23'
  have hB := defect_cell_cases h02 hs02 ha12' ha32' ha01' ha03'
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · refine ⟨true, true, ?_⟩
    rcases hA with ⟨ha10, ha30, ha21, ha23, he20⟩
    rcases hB with ⟨ha12, ha32, ha01, ha03, he02⟩
    ext <;> simp [stateData, mkSigns, he00, he20, he02, he22, he11, he31,
      he13, he33, ha10, ha30, ha01, ha21, ha03, ha23, ha12, ha32]
  · refine ⟨true, false, ?_⟩
    rcases hA with ⟨ha10, ha30, ha21, ha23, he20⟩
    rcases hB with ⟨ha12, ha32, ha01, ha03, he02⟩
    ext <;> simp [stateData, mkSigns, he00, he20, he02, he22, he11, he31,
      he13, he33, ha10, ha30, ha01, ha21, ha03, ha23, ha12, ha32]
  · refine ⟨false, true, ?_⟩
    rcases hA with ⟨ha10, ha30, ha21, ha23, he20⟩
    rcases hB with ⟨ha12, ha32, ha01, ha03, he02⟩
    ext <;> simp [stateData, mkSigns, he00, he20, he02, he22, he11, he31,
      he13, he33, ha10, ha30, ha01, ha21, ha03, ha23, ha12, ha32]
  · refine ⟨false, false, ?_⟩
    rcases hA with ⟨ha10, ha30, ha21, ha23, he20⟩
    rcases hB with ⟨ha12, ha32, ha01, ha03, he02⟩
    ext <;> simp [stateData, mkSigns, he00, he20, he02, he22, he11, he31,
      he13, he33, ha10, ha30, ha01, ha21, ha03, ha23, ha12, ha32]

lemma height_eq_stateHeight_of_dataOf_eq {h : TorusHeight 4} {s : Bool → Bool}
    (hd : dataOf h = stateData s) : h = stateHeight s := by
  apply Subtype.ext
  apply Subtype.ext
  funext z
  rw [stateHeight_apply, ← value_dataOf_eq_of_vertexMod h (vertexMod 4 z) z rfl, hd]

/-- Every height in the finite cylinder is one of the four displayed states. -/
theorem heightFibre_cases {h : TorusHeight 4} (hh : HeightFibre h) :
    h = stateHeight (mkSigns false false) ∨
    h = stateHeight (mkSigns false true) ∨
    h = stateHeight (mkSigns true false) ∨
    h = stateHeight (mkSigns true true) := by
  have hd := allData_complete h
  obtain ⟨a, b, hd⟩ := fibreData_cases_of_mem_allData (dataOf h) hd hh
  have heq := height_eq_stateHeight_of_dataOf_eq hd
  cases a <;> cases b
  · exact Or.inl heq
  · exact Or.inr (Or.inl heq)
  · exact Or.inr (Or.inr (Or.inl heq))
  · exact Or.inr (Or.inr (Or.inr heq))

/-- The base state has selected spin `-1` on both physical components. -/
def baseSigns : Bool → Bool := mkSigns false false

/-- The unflipped two-defect height. -/
def baseHeight : TorusHeight 4 := stateHeight baseSigns

/-- Centres of the two disjoint physical components. -/
def seedA : Lattice := (1, 0)
def seedB : Lattice := (0, 1)

lemma oddFace_seedA : OddFace seedA := by norm_num [OddFace, seedA]
lemma oddFace_seedB : OddFace seedB := by norm_num [OddFace, seedB]

/-- The bounded component containing `seedA` in the base height. -/
def componentA : Finset Lattice := {(1, 0), (2, -1), (2, 1), (3, 0)}

/-- The disjoint bounded component containing `seedB`. -/
def componentB : Finset Lattice := {(0, 1), (-1, 2), (0, 3), (1, 2)}

lemma seedA_mem_componentA : seedA ∈ componentA := by
  simp +decide [componentA, seedA]
lemma seedB_mem_componentB : seedB ∈ componentB := by
  simp +decide [componentB, seedB]

private lemma base_step_A_northeast : OddOpenStep baseHeight.1.1 seedA (2, 1) := by
  change OddOpenStep baseHeight.1.1 seedA (seedA + (1, 1))
  rw [oddOpenStep_add_one_one_iff oddFace_seedA]
  simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height, preHeight,
    stateData, value, vertexMod, evenSpin, signPow, seedA]

private lemma base_step_A_southeast : OddOpenStep baseHeight.1.1 seedA (2, -1) := by
  change OddOpenStep baseHeight.1.1 seedA (seedA + (1, -1))
  rw [oddOpenStep_add_one_neg_one_iff oddFace_seedA]
  simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height, preHeight,
    stateData, value, vertexMod, evenSpin, signPow, seedA]

private lemma base_step_A_outer : OddOpenStep baseHeight.1.1 (2, 1) (3, 0) := by
  change OddOpenStep baseHeight.1.1 (2, 1) ((2, 1) + (1, -1))
  rw [oddOpenStep_add_one_neg_one_iff (by norm_num [OddFace])]
  simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height, preHeight,
    stateData, value, vertexMod, evenSpin, signPow]

private lemma base_step_B_northeast : OddOpenStep baseHeight.1.1 seedB (1, 2) := by
  change OddOpenStep baseHeight.1.1 seedB (seedB + (1, 1))
  rw [oddOpenStep_add_one_one_iff oddFace_seedB]
  simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height, preHeight,
    stateData, value, vertexMod, evenSpin, signPow, seedB]

private lemma base_step_B_northwest : OddOpenStep baseHeight.1.1 seedB (-1, 2) := by
  change OddOpenStep baseHeight.1.1 seedB (seedB - (1, -1))
  rw [oddOpenStep_sub_one_neg_one_iff oddFace_seedB]
  simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height, preHeight,
    stateData, value, vertexMod, evenSpin, signPow, seedB]

private lemma base_step_B_outer : OddOpenStep baseHeight.1.1 (1, 2) (0, 3) := by
  change OddOpenStep baseHeight.1.1 (1, 2) ((1, 2) - (1, -1))
  rw [oddOpenStep_sub_one_neg_one_iff (by norm_num [OddFace])]
  simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height, preHeight,
    stateData, value, vertexMod, evenSpin, signPow]

/-- Exact base geometry: the first marked component is the displayed diamond. -/
theorem complementComponent_base_seedA :
    complementComponent baseHeight.1.1 seedA = (componentA : Set Lattice) := by
  apply Set.Subset.antisymm
  · apply complement_subset_of_closed seedA_mem_componentA
    intro v hv w hstep
    have hvodd := hstep.2.1
    rcases hstep.1 with rfl | rfl | rfl | rfl
    · rw [oddOpenStep_add_one_one_iff hvodd] at hstep
      simp +decide [componentA] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      all_goals simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height,
        preHeight, stateData, value, vertexMod, evenSpin, signPow, componentA] at hstep ⊢
    · rw [oddOpenStep_sub_one_one_iff hvodd] at hstep
      simp +decide [componentA] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      all_goals simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height,
        preHeight, stateData, value, vertexMod, evenSpin, signPow, componentA] at hstep ⊢
    · rw [oddOpenStep_add_one_neg_one_iff hvodd] at hstep
      simp +decide [componentA] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      all_goals simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height,
        preHeight, stateData, value, vertexMod, evenSpin, signPow, componentA] at hstep ⊢
    · rw [oddOpenStep_sub_one_neg_one_iff hvodd] at hstep
      simp +decide [componentA] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      all_goals simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height,
        preHeight, stateData, value, vertexMod, evenSpin, signPow, componentA] at hstep ⊢
  · intro w hw
    simp +decide [componentA] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact seed_mem_complementComponent _ _
    · exact oddOpenStep_connected base_step_A_southeast
    · exact oddOpenStep_connected base_step_A_northeast
    · exact Relation.EqvGen.trans _ _ _
        (oddOpenStep_connected base_step_A_northeast)
        (oddOpenStep_connected base_step_A_outer)

/-- Exact base geometry at the second, disjoint diamond. -/
theorem complementComponent_base_seedB :
    complementComponent baseHeight.1.1 seedB = (componentB : Set Lattice) := by
  apply Set.Subset.antisymm
  · apply complement_subset_of_closed seedB_mem_componentB
    intro v hv w hstep
    have hvodd := hstep.2.1
    rcases hstep.1 with rfl | rfl | rfl | rfl
    · rw [oddOpenStep_add_one_one_iff hvodd] at hstep
      simp +decide [componentB] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      all_goals simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height,
        preHeight, stateData, value, vertexMod, evenSpin, signPow, componentB] at hstep ⊢
    · rw [oddOpenStep_sub_one_one_iff hvodd] at hstep
      simp +decide [componentB] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      all_goals simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height,
        preHeight, stateData, value, vertexMod, evenSpin, signPow, componentB] at hstep ⊢
    · rw [oddOpenStep_add_one_neg_one_iff hvodd] at hstep
      simp +decide [componentB] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      all_goals simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height,
        preHeight, stateData, value, vertexMod, evenSpin, signPow, componentB] at hstep ⊢
    · rw [oddOpenStep_sub_one_neg_one_iff hvodd] at hstep
      simp +decide [componentB] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      all_goals simp +decide [baseHeight, baseSigns, stateHeight, mkSigns, height,
        preHeight, stateData, value, vertexMod, evenSpin, signPow, componentB] at hstep ⊢
  · intro w hw
    simp +decide [componentB] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact seed_mem_complementComponent _ _
    · exact oddOpenStep_connected base_step_B_northwest
    · exact Relation.EqvGen.trans _ _ _
        (oddOpenStep_connected base_step_B_northeast)
        (oddOpenStep_connected base_step_B_outer)
    · exact oddOpenStep_connected base_step_B_northeast


/-- Modulo four, face parity is read from either representative coordinate. -/
lemma evenFace_iff_of_vertexMod_eq {u : Lattice} {v : Vertex 4}
    (h : vertexMod 4 u = v) : EvenFace u ↔ Even ((v.1.val : ℤ) + (v.2.val : ℤ)) := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  have hx' : (u.1 : ZMod 4) = ((v.1.val : ℤ) : ZMod 4) := by
    simpa only [vertexMod, Int.cast_natCast, ZMod.natCast_zmod_val] using hx
  have hy' : (u.2 : ZMod 4) = ((v.2.val : ℤ) : ZMod 4) := by
    simpa only [vertexMod, Int.cast_natCast, ZMod.natCast_zmod_val] using hy
  rw [ZMod.intCast_eq_intCast_iff] at hx' hy'
  have hxm : u.1 % 4 = (v.1.val : ℤ) % 4 := hx'
  have hym : u.2 % 4 = (v.2.val : ℤ) % 4 := hy'
  have hv1 : (v.1.val : ℤ) % 4 = v.1.val := by
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ZMod.val_lt v.1)
  have hv2 : (v.2.val : ℤ) % 4 = v.2.val := by
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ZMod.val_lt v.2)
  rw [hv1] at hxm
  rw [hv2] at hym
  constructor <;> intro he <;>
    simp only [EvenFace, Int.even_iff] at he ⊢ <;> omega

/-- Every reversal in the fibre has exactly the same selected even spins. -/
theorem evenSpin_stateHeight (s : Bool → Bool) {u : Lattice} (hu : EvenFace u) :
    evenSpin (stateHeight s).1.1 u = evenSpin baseHeight.1.1 u := by
  unfold baseHeight evenSpin
  rw [stateHeight_apply s u, stateHeight_apply baseSigns u]
  generalize hv : vertexMod 4 u = v
  fin_cases v <;>
    have hp := evenFace_iff_of_vertexMod_eq hv <;>
    norm_num at hp <;>
    simp +decide [stateData, value, signPow, baseSigns, mkSigns] at hp hu ⊢ <;>
    cases ha : s true <;> cases hb : s false <;> norm_num [ha, hb, signPow] at * <;>
    contradiction

/-- Equality of all open diagonal steps between a reversal state and the base. -/
lemma oddOpenStep_state_iff (s : Bool → Bool) {v w : Lattice} :
    OddOpenStep (stateHeight s).1.1 v w ↔ OddOpenStep baseHeight.1.1 v w := by
  constructor
  · rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    exact ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, by
      rw [evenSpin_stateHeight s hu, evenSpin_stateHeight s hz] at hs
      exact hs⟩
  · rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    exact ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, by
      rw [evenSpin_stateHeight s hu, evenSpin_stateHeight s hz]
      exact hs⟩

/-- The two exact bounded physical components persist through every state. -/
theorem complementComponent_state_seedA (s : Bool → Bool) :
    complementComponent (stateHeight s).1.1 seedA = (componentA : Set Lattice) := by
  rw [complementComponent_eq_of_step_iff
    (h := baseHeight.1.1) (k := (stateHeight s).1.1)
    (fun {_ _} _ => (oddOpenStep_state_iff s).symm)]
  exact complementComponent_base_seedA

theorem complementComponent_state_seedB (s : Bool → Bool) :
    complementComponent (stateHeight s).1.1 seedB = (componentB : Set Lattice) := by
  rw [complementComponent_eq_of_step_iff
    (h := baseHeight.1.1) (k := (stateHeight s).1.1)
    (fun {_ _} _ => (oddOpenStep_state_iff s).symm)]
  exact complementComponent_base_seedB

lemma finite_component_state_A (s : Bool → Bool) :
    (complementComponent (stateHeight s).1.1 seedA).Finite := by
  rw [complementComponent_state_seedA]
  exact componentA.finite_toSet

lemma finite_component_state_B (s : Bool → Bool) :
    (complementComponent (stateHeight s).1.1 seedB).Finite := by
  rw [complementComponent_state_seedB]
  exact componentB.finite_toSet

/-- Both selected native components have four points, hence are non-singleton. -/
theorem ncard_component_state_A (s : Bool → Bool) :
    (complementComponent (stateHeight s).1.1 seedA).ncard = 4 := by
  rw [complementComponent_state_seedA, Set.ncard_coe_finset]
  simp +decide [componentA]

theorem ncard_component_state_B (s : Bool → Bool) :
    (complementComponent (stateHeight s).1.1 seedB).ncard = 4 := by
  rw [complementComponent_state_seedB, Set.ncard_coe_finset]
  simp +decide [componentB]

theorem components_separated_state (s : Bool → Bool) :
    seedB ∉ complementComponent (stateHeight s).1.1 seedA ∧
      seedA ∉ complementComponent (stateHeight s).1.1 seedB := by
  rw [complementComponent_state_seedA, complementComponent_state_seedB]
  simp +decide [componentA, componentB, seedA, seedB]

/-- The two actual odd spins, using physical Boolean sign coordinates. -/
noncomputable def physicalSigns (ω : ZeroWindingEnvironment 4) : Bool → Bool :=
  fun i => if i then
    HeightEnsemble.spinBool (oddSpin (zeroWindingHeight ω).1.1 seedA)
  else
    HeightEnsemble.spinBool (oddSpin (zeroWindingHeight ω).1.1 seedB)

lemma oddSpin_stateHeight_seedA (s : Bool → Bool) :
    oddSpin (stateHeight s).1.1 seedA = if s true then 1 else -1 := by
  cases ha : s true <;> cases hb : s false <;>
    simp +decide [stateHeight, stateData, height, preHeight, value, vertexMod, seedA,
      oddSpin, signPow, ha, hb]

lemma oddSpin_stateHeight_seedB (s : Bool → Bool) :
    oddSpin (stateHeight s).1.1 seedB = if s false then 1 else -1 := by
  cases ha : s true <;> cases hb : s false <;>
    simp +decide [stateHeight, stateData, height, preHeight, value, vertexMod, seedB,
      oddSpin, signPow, ha, hb]

@[simp] theorem physicalSigns_stateEnv (s : Bool → Bool) :
    physicalSigns (stateEnv s) = s := by
  funext i
  cases i <;> simp [physicalSigns, HeightEnsemble.spinBool,
    oddSpin_stateHeight_seedA, oddSpin_stateHeight_seedB]

/-- Original full-plane periodic lift, with no alternate arrow carrier. -/
noncomputable def stateLift (s : Bool → Bool) : Environment := periodicLift (stateEnv s).1

lemma normalizedHeight_stateLift (s : Bool → Bool) :
    normalizedHeight (stateLift s) = (stateHeight s).1.1 := by
  change normalizedHeight (periodicLift (stateEnv s).1) = (stateHeight s).1.1
  rw [FlatStar.normalizedHeight_periodicLift_eq_zeroWindingHeight, zeroWindingHeight_stateEnv]

/-- Selected geometry is fixed on the full selected-face sigma-field carrier. -/
theorem selectedField_stateLift (s : Bool → Bool) :
    ComponentBandBridge.CompatibleO1.selectedField (stateLift s) =
      ComponentBandBridge.CompatibleO1.selectedField (stateLift baseSigns) := by
  funext u
  change evenSpin (normalizedHeight (stateLift s)) u.1 =
    evenSpin (normalizedHeight (stateLift baseSigns)) u.1
  rw [normalizedHeight_stateLift, normalizedHeight_stateLift]
  exact evenSpin_stateHeight s u.2

/-- Every zero-winding configuration in the cylinder is a displayed state. -/
theorem environmentFibre_cases {ω : ZeroWindingEnvironment 4}
    (hω : EnvironmentFibre ω) :
    ∃ a b : Bool, ω = stateEnv (mkSigns a b) := by
  obtain ⟨a, b, hd⟩ := fibreData_cases_of_mem_allData
    (dataOf (zeroWindingHeight ω)) (allData_complete _) hω
  refine ⟨a, b, (zeroWindingHeightEquiv 4).injective ?_⟩
  change zeroWindingHeight ω = zeroWindingHeight (stateEnv (mkSigns a b))
  rw [zeroWindingHeight_stateEnv]
  exact height_eq_stateHeight_of_dataOf_eq hd

/-- The finite fibre itself, with its inherited finite measurable structure. -/
abbrev Fibre := {ω : ZeroWindingEnvironment 4 // EnvironmentFibre ω}

noncomputable instance fibreNonempty : Nonempty Fibre :=
  ⟨⟨stateEnv baseSigns, environmentFibre_stateEnv baseSigns⟩⟩

/-- A constructive equivalence between the four physical sign vectors and the
actual finite cylinder. This proves both non-duplication and completeness. -/
noncomputable def fibreEquiv : (Bool → Bool) ≃ Fibre where
  toFun s := ⟨stateEnv s, environmentFibre_stateEnv s⟩
  invFun ω := physicalSigns ω.1
  left_inv s := physicalSigns_stateEnv s
  right_inv ω := by
    apply Subtype.ext
    obtain ⟨a, b, hω⟩ := environmentFibre_cases ω.2
    change stateEnv (physicalSigns ω.1) = ω.1
    rw [hω, physicalSigns_stateEnv]

noncomputable instance fibreFintype : Fintype Fibre :=
  Fintype.ofEquiv (Bool → Bool) fibreEquiv

@[simp] lemma card_fibre : Fintype.card Fibre = 4 := by
  rw [← Fintype.card_congr fibreEquiv]
  norm_num


/-- Toggle one native physical sign coordinate. -/
def signFlip (i : Bool) (s : Bool → Bool) : Bool → Bool :=
  fun j => if i = j then !s j else s j

lemma signFlip_involutive (i : Bool) (s : Bool → Bool) :
    signFlip i (signFlip i s) = s := by
  funext j
  by_cases hij : i = j <;> simp [signFlip, hij]

/-- Involutive reversals on the actual four-point finite cylinder. -/
noncomputable def signFlipEquiv (i : Bool) : Equiv.Perm (Bool → Bool) where
  toFun := signFlip i
  invFun := signFlip i
  left_inv := signFlip_involutive i
  right_inv := signFlip_involutive i

/-- A periodized component reversal, transported through the proved actual
configuration equivalence. Its height is therefore an explicit square-ice
height, not an external iid sign seed. -/
noncomputable def fibreFlip (i : Bool) : Equiv.Perm Fibre :=
  fibreEquiv.symm.trans ((signFlipEquiv i).trans fibreEquiv)

@[simp] lemma fibreFlip_apply_state (i : Bool) (s : Bool → Bool) :
    fibreFlip i (fibreEquiv s) = fibreEquiv (signFlip i s) := by
  simp only [fibreFlip, Equiv.trans_apply, Equiv.coe_fn_mk,
    Equiv.symm_apply_apply, signFlipEquiv]

lemma zeroWindingHeight_fibreFlip_state (i : Bool) (s : Bool → Bool) :
    zeroWindingHeight (fibreFlip i (fibreEquiv s)).1 = stateHeight (signFlip i s) := by
  rw [fibreFlip_apply_state]
  exact zeroWindingHeight_stateEnv _

/-- Each periodized reversal fixes both native physical component sets while
its companion sign theorem reverses the corresponding physical sign. -/
theorem fibreFlip_preserves_components_state (i : Bool) (s : Bool → Bool) :
    complementComponent (zeroWindingHeight (fibreFlip i (fibreEquiv s)).1).1.1 seedA =
        complementComponent (stateHeight s).1.1 seedA ∧
      complementComponent (zeroWindingHeight (fibreFlip i (fibreEquiv s)).1).1.1 seedB =
        complementComponent (stateHeight s).1.1 seedB := by
  rw [zeroWindingHeight_fibreFlip_state, complementComponent_state_seedA,
    complementComponent_state_seedB, complementComponent_state_seedA,
    complementComponent_state_seedB]
  exact ⟨rfl, rfl⟩

lemma physicalSigns_fibreFlip (i j : Bool) (ω : Fibre) :
    physicalSigns (fibreFlip i ω).1 j =
      if i = j then !(physicalSigns ω.1 j) else physicalSigns ω.1 j := by
  have hstate : fibreFlip i ω = fibreEquiv (signFlip i (physicalSigns ω.1)) := by
    simp [fibreFlip, fibreEquiv, signFlipEquiv]
  rw [hstate]
  change physicalSigns (stateEnv (signFlip i (physicalSigns ω.1))) j = _
  rw [show physicalSigns (stateEnv (signFlip i (physicalSigns ω.1))) =
    signFlip i (physicalSigns ω.1) from physicalSigns_stateEnv _]
  rfl

/-- The two periodized physical reversals form a genuine finite Boolean sign
action on native odd spins. -/
noncomputable def fibreSignData : FiniteSignAction.Data Bool Fibre where
  sign ω := physicalSigns ω.1
  flip := fibreFlip
  flip_sign := physicalSigns_fibreFlip

lemma card_fibreSignData_signFiber (s : Bool → Bool) :
    Fintype.card {ω : Fibre // physicalSigns ω.1 = s} = 1 := by
  have h := FiniteSignAction.card_eq_two_pow_mul_sign_fiber fibreSignData s
  norm_num at h
  exact (Fintype.card_congr (Equiv.refl _)).trans h

noncomputable instance fibreMeasurableSpace : MeasurableSpace Fibre := ⊤

instance fibreMeasurableSingletonClass : MeasurableSingletonClass Fibre := ⟨fun _ => trivial⟩

/-- The uniform PMF on the actual finite component/sign fibre. -/
noncomputable def fibreLaw : Measure Fibre := (PMF.uniformOfFintype Fibre).toMeasure

instance fibreLaw_isProbability : IsProbabilityMeasure fibreLaw := by
  unfold fibreLaw
  infer_instance

/-- Exact `2^-2` normalization of every prescribed native sign vector. -/
theorem fibreLaw_sign_probability (s : Bool → Bool) :
    fibreLaw.real {ω : Fibre | physicalSigns ω.1 = s} = (1 / 4 : ℝ) := by
  rw [fibreLaw, Measure.real_def, PMF.toMeasure_uniformOfFintype_apply _
      (by trivial : MeasurableSet {ω : Fibre | physicalSigns ω.1 = s})]
  have hc : Fintype.card ↑{ω : Fibre | physicalSigns ω.1 = s} = 1 :=
    card_fibreSignData_signFiber s
  rw [hc, card_fibre]
  norm_num

/-- Reversing either non-singleton physical component preserves the exact
normalized finite fibre law. -/
theorem map_fibreFlip (i : Bool) : Measure.map (fibreFlip i) fibreLaw = fibreLaw := by
  exact uniformPmfMeasure_map_equiv (fibreFlip i)

noncomputable instance zeroWindingFourNonempty : Nonempty (ZeroWindingEnvironment 4) :=
  ⟨stateEnv baseSigns⟩

/-- The actual zero-winding torus measure conditioned on the finite cylinder. -/
noncomputable def ambientConditionalLaw : Measure (ZeroWindingEnvironment 4) :=
  (zeroWindingMeasure 4)[|{ω | EnvironmentFibre ω}]

/-- The subtype law is the actual conditioning of the uniform zero-winding
four-torus law, with the standard measure normalization. -/
theorem map_fibreVal : Measure.map Subtype.val fibreLaw = ambientConditionalLaw := by
  exact uniformPmfMeasure_map_subtype EnvironmentFibre Measurable.of_discrete trivial

/-- The conditioning denominator is genuinely positive. -/
theorem zeroWindingMeasure_fibre_pos :
    0 < (zeroWindingMeasure 4).real {ω | EnvironmentFibre ω} := by
  let _ : Fintype ↑{ω : ZeroWindingEnvironment 4 | EnvironmentFibre ω} :=
    Fintype.ofFinite _
  rw [zeroWindingMeasure, Measure.real_def,
    PMF.toMeasure_uniformOfFintype_apply _
      (by trivial : MeasurableSet {ω | EnvironmentFibre ω})]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hnum : (0 : ℝ) < Fintype.card ↑{ω : ZeroWindingEnvironment 4 | EnvironmentFibre ω} := by
    have hc : 0 < Fintype.card ↑{ω : ZeroWindingEnvironment 4 | EnvironmentFibre ω} :=
      Fintype.card_pos_iff.mpr ⟨⟨stateEnv baseSigns, environmentFibre_stateEnv baseSigns⟩⟩
    exact_mod_cast hc
  have hden : (0 : ℝ) < Fintype.card (ZeroWindingEnvironment 4) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ZeroWindingEnvironment 4))
  exact div_pos hnum hden

instance ambientConditionalLaw_isProbability : IsProbabilityMeasure ambientConditionalLaw := by
  rw [← map_fibreVal]
  exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable

/-- Under the actual conditioned zero-winding torus measure, every native
physical sign vector has probability exactly one quarter. -/
theorem ambientConditional_sign_probability (s : Bool → Bool) :
    ambientConditionalLaw.real {ω | physicalSigns ω = s} = (1 / 4 : ℝ) := by
  rw [← map_fibreVal, map_measureReal_apply Measurable.of_discrete
    (by trivial : MeasurableSet {ω : ZeroWindingEnvironment 4 | physicalSigns ω = s})]
  exact fibreLaw_sign_probability s

/-- Integrability and the exact actual/resampled integral identity on the
finite conditional measure. No boundedness field is hidden in an interface:
finite spaces give integrability directly for any real coefficient. -/
theorem integrable_signObservable (F : Fibre → (Bool → Bool) → ℝ) :
    Integrable (fun ω => F ω (physicalSigns ω.1)) fibreLaw ∧
      Integrable (fun ω => (𝔼 ε : Bool → Bool, F ω ε)) fibreLaw := by
  exact ⟨Integrable.of_finite, Integrable.of_finite⟩

/-- Exact coherent-sign transport for coefficients invariant under the actual
component reversals. This includes both actual and resampled integrability. -/
theorem integral_signObservable_of_flip_coherent
    (F : Fibre → (Bool → Bool) → ℝ)
    (hF : ∀ i ω ε, F (fibreFlip i ω) ε = F ω ε) :
    (∫ ω, F ω (physicalSigns ω.1) ∂fibreLaw) =
      ∫ ω, (𝔼 ε : Bool → Bool, F ω ε) ∂fibreLaw := by
  have h := ComponentBandBridge.CompatibleO1.PinnedE3.integral_signObservable_of_flip_invariant
    fibreSignData F hF
  exact h.2.2

end
end SquareIce.TorusLimit.FiniteDoubleDefect
