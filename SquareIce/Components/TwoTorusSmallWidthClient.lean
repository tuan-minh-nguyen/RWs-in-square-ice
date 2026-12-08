import SquareIce.Components.TwoTorusSmallWidth

set_option warningAsError true

/-!
# Nonvacuous conditioning client for `TwoTorusSmallWidth`

The conditioning cylinder reads an odd height away from the selected orbit.
It is a proper off-orbit event containing exactly three of the six actual
heights.  The selected `pp0` fibre is nonempty, has a plus representative, and
receives the unconditional normalized `1/2` one-spin estimate.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators ENNReal

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.SmallWidth.Client

open SquareIce.CrossingFirstMoment.TwoTorus

noncomputable section

instance smallWidthTorusHeightMeasurableSpace : MeasurableSpace (TorusHeight 2) := ⊤

/-- The three configurations with positive odd east height. -/
def eastPositiveEvent : Set (TorusHeight 2) := {h | h.1.1 (1, 0) = 1}

/-- The same proper event as a finite conditioning carrier. -/
def eastPositiveCylinder : Finset (TorusHeight 2) := by
  classical
  exact Finset.univ.filter (fun h : TorusHeight 2 => h.1.1 (1, 0) = 1)

@[simp] lemma mem_eastPositiveCylinder {h : TorusHeight 2} :
    h ∈ eastPositiveCylinder ↔ h.1.1 (1, 0) = 1 := by
  classical
  simp [eastPositiveCylinder]

/-- The conditioning event is invariant when every coordinate outside
`twoTarget` is fixed. -/
theorem offOrbitEvent_eastPositiveCylinder : OffOrbitEvent twoTarget eastPositiveCylinder := by
  intro h g hhg
  have he : h.1.1 (1, 0) = g.1.1 (1, 0) := hhg (1, 0) (by decide)
  rw [mem_eastPositiveCylinder, mem_eastPositiveCylinder, he]

lemma pp0_mem_eastPositiveCylinder : patternHeight .pp0 ∈ eastPositiveCylinder := by
  rw [mem_eastPositiveCylinder]
  simpa [Pattern.b] using patternHeight_b .pp0

lemma mm0_notMem_eastPositiveCylinder : patternHeight .mm0 ∉ eastPositiveCylinder := by
  rw [mem_eastPositiveCylinder]
  have hb := patternHeight_b .mm0
  simp [Pattern.b] at hb
  omega

/-- The conditioning event is proper, not the whole carrier. -/
theorem eastPositiveCylinder_ne_univ : eastPositiveCylinder ≠ Finset.univ := by
  intro he
  have hm : patternHeight .mm0 ∈ eastPositiveCylinder := by
    rw [he]
    exact Finset.mem_univ _
  exact mm0_notMem_eastPositiveCylinder hm

/-- The east-positive subtype is equivalent to the three patterns with `b=1`. -/
noncomputable def eastPositiveEquiv :
    {h : TorusHeight 2 // h.1.1 (1, 0) = 1} ≃ {p : Pattern // p.b = 1} :=
  torusHeightTwoEquiv.subtypeEquiv (fun h => by
    rw [← patternHeight_b (torusHeightTwoEquiv h), pattern_heightTwoEquiv])

theorem card_eastPositiveSubtype : Fintype.card {h : TorusHeight 2 // h.1.1 (1, 0) = 1} = 3 := by
  rw [Fintype.card_congr eastPositiveEquiv]
  decide +kernel

theorem card_eastPositiveCylinder : eastPositiveCylinder.card = 3 := by
  simpa only [eastPositiveCylinder, Fintype.card_subtype] using card_eastPositiveSubtype

/-- The proper conditioning event has exact actual uniform mass `3/6`. -/
theorem uniform_eastPositiveCylinder_mass :
    (PMF.uniformOfFintype (TorusHeight 2)).toMeasure
      eastPositiveEvent = (3 : ℝ≥0∞) / 6 := by
  classical
  rw [PMF.toMeasure_uniformOfFintype_apply]
  · have hc : Fintype.card eastPositiveEvent = 3 := by
      let e : eastPositiveEvent ≃ {p : Pattern // p.b = 1} := eastPositiveEquiv
      rw [Fintype.card_congr e]
      decide +kernel
    rw [hc, card_torusHeightTwo]
    norm_num
  · exact MeasurableSet.of_discrete

@[simp] theorem uniform_eastPositiveCylinder_mass_pos :
    0 < (PMF.uniformOfFintype (TorusHeight 2)).toMeasure eastPositiveEvent := by
  rw [uniform_eastPositiveCylinder_mass]
  norm_num

/-- The selected `pp0` fibre contains its own plus representative, so the
normalized bound is not proved on an empty numerator. -/
theorem pp0_mem_remotePlus : patternHeight .pp0 ∈
    remotePlus twoTarget eastPositiveCylinder (patternHeight .pp0) := by
  apply Finset.mem_filter.mpr
  refine ⟨mem_remoteFibre.mpr (remoteEvenSpinRelation_refl _ _ _), ?_⟩
  have hm : patternHeight .pp0 ∈ legalPlus (n := 2) twoIndices ∅ () := by
    rw [mem_legalPlus_two_iff, heightTwoEquiv_pattern]
    decide
  exact (mem_legalPlus.mp hm).2

/-- The main estimate at the proper nonempty off-orbit event. -/
theorem one_div_two_le_eastPositive_remotePlusProbability :
    (1 : ℝ) / 2 ≤ remotePlusProbability twoTarget eastPositiveCylinder
      (patternHeight .pp0) :=
  one_div_two_le_remotePlusProbability_twoTarget _ offOrbitEvent_eastPositiveCylinder _
    pp0_mem_eastPositiveCylinder

/-- Every even face outside `twoTarget` has forced positive spin on the
period-two normalized-height carrier. -/
lemma evenSpin_one_of_even_ne_twoTarget (h : TorusHeight 2) {w : Lattice}
    (hw : EvenFace w) (hz : vertexMod 2 w ≠ vertexMod 2 twoTarget) :
    evenSpin h.1.1 w = 1 := by
  generalize hvm : vertexMod 2 w = v
  fin_cases v
  · obtain ⟨p, rfl⟩ := height_eq_pattern h
    cases p <;>
      simp_all +decide [twoTarget, evenSpin, signPow, val, patternHeight, genericHeight,
        Pattern.b, Pattern.c, Pattern.d]
  · exact (not_evenFace_of_oddFace (odd_face_of_mod_ne (a := (0 : ZMod 2)) (b := 1)
      (by decide) (by decide) (by decide) hvm) hw).elim
  · exact (not_evenFace_of_oddFace (odd_face_of_mod_ne (a := (1 : ZMod 2)) (b := 0)
      (by decide) (by decide) (by decide) hvm) hw).elim
  · exact (hz (hvm.trans (by decide))).elim

/-- The selected complete remote fibre is exactly the three-element proper
conditioning cylinder. -/
theorem remoteFibre_eastPositive_pp0 :
    remoteFibre twoTarget eastPositiveCylinder (patternHeight .pp0) = eastPositiveCylinder := by
  ext g
  rw [mem_remoteFibre]
  constructor
  · intro hr
    exact hr.2.mp pp0_mem_eastPositiveCylinder
  · intro hg
    refine ⟨?_, ?_⟩
    · intro w hw hne
      rw [evenSpin_one_of_even_ne_twoTarget g hw hne,
        evenSpin_one_of_even_ne_twoTarget (patternHeight .pp0) hw hne]
    · exact ⟨fun _ => hg, fun _ => pp0_mem_eastPositiveCylinder⟩

/-- The plus probability therefore retains the literal denominator three. -/
theorem remotePlusProbability_eastPositive_pp0_eq_div :
    remotePlusProbability twoTarget eastPositiveCylinder (patternHeight .pp0) =
      (remotePlus twoTarget eastPositiveCylinder (patternHeight .pp0)).card / (3 : ℝ) := by
  rw [remotePlusProbability_eq_div, remoteFibre_eastPositive_pp0, card_eastPositiveCylinder]
  simp only [Nat.cast_ofNat]

/-- The conditional total mass remains exactly one. -/
theorem eastPositive_remoteTotalProbability :
    remoteTotalProbability twoTarget eastPositiveCylinder (patternHeight .pp0) = 1 :=
  remoteTotalProbability_eq_one _ _ _

end
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.SmallWidth.Client
