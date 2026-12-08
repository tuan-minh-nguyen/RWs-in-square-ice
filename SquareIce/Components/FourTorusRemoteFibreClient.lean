import SquareIce.Components.FourTorusRemoteFibreObstruction

set_option warningAsError true

/-!
# Literal clients for the four-torus remote-fibre obstruction

All cardinality computations are transported through explicit equivalences to
`TorusHeight 4`; none is a raw list-length assertion about a surrogate model.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators ENNReal

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourRemoteFibre

open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

/-- The selected proper off-orbit conditioning cylinder. -/
def negativeRemoteCylinder : Finset (TorusHeight 4) :=
  offOrbitSpinCylinder fourTarget negativeRemoteHeight

lemma remoteFibre_negativeRemoteCylinder :
    remoteFibre fourTarget negativeRemoteCylinder negativeRemoteHeight =
      negativeRemoteCylinder :=
  remoteFibre_offOrbitSpinCylinder _ _

lemma valid_of_mem_negativeRemoteClassDataList {P : FourData → Prop}
    [DecidablePred P] {d : FourData}
    (hd : d ∈ (negativeRemoteClassDataList P).toFinset) : Valid d :=
  (mem_prunedData_iff_valid d).mp ((mem_negativeRemoteClassDataList P d).mp hd).1

/-- A generic transport from a data-classified actual height finset to its
corresponding duplicate-free data list. -/
noncomputable def negativeRemoteClassEquiv {P : FourData → Prop} [DecidablePred P]
    (s : Finset (TorusHeight 4))
    (hs : ∀ g, g ∈ s ↔ dataOf g ∈ (negativeRemoteClassDataList P).toFinset) :
    {g : TorusHeight 4 // g ∈ s} ≃ {d : FourData // d ∈
      (negativeRemoteClassDataList P).toFinset} where
  toFun g := ⟨dataOf g.1, (hs g.1).mp g.2⟩
  invFun d :=
    ⟨height d.1 (valid_of_mem_negativeRemoteClassDataList d.2), by
      apply (hs _).mpr
      rw [dataOf_height]
      exact d.2⟩
  left_inv g := by
    apply Subtype.ext
    exact height_dataOf g.1
  right_inv d := by
    apply Subtype.ext
    exact dataOf_height d.1 (valid_of_mem_negativeRemoteClassDataList d.2)

lemma card_negativeRemoteClass {P : FourData → Prop} [DecidablePred P]
    (s : Finset (TorusHeight 4))
    (hs : ∀ g, g ∈ s ↔ dataOf g ∈ (negativeRemoteClassDataList P).toFinset) :
    s.card = (negativeRemoteClassDataList P).length := by
  have hn : (negativeRemoteClassDataList P).Nodup := by
    exact TorusLimit.FourOuterCertificate.prunedData_nodup.filter _
  rw [← Fintype.card_coe, Fintype.card_congr (negativeRemoteClassEquiv s hs),
    Fintype.card_coe, List.toFinset_card_of_nodup hn]

lemma mem_negativeRemoteClassDataList_dataOf (P : FourData → Prop) [DecidablePred P]
    (g : TorusHeight 4) :
    dataOf g ∈ (negativeRemoteClassDataList P).toFinset ↔
      NegativeRemoteData (dataOf g) ∧ P (dataOf g) := by
  rw [mem_negativeRemoteClassDataList]
  simp only [valid_dataOf_mem_prunedData, true_and]

lemma evenSpin_fourTarget_dataOf (g : TorusHeight 4) :
    evenSpin g.1.1 fourTarget = signPow ((dataOf g).e20 / 2) := by
  have h := evenSpin_height_fourTarget (dataOf g) (valid_dataOf g)
  rwa [height_dataOf] at h

lemma legalCenter_fourTarget_dataOf (g : TorusHeight 4) :
    LegalCenter 4 g fourTarget ↔ LegalTargetData (dataOf g) := by
  have h := legalCenter_height_four_iff (dataOf g) (valid_dataOf g)
  rwa [height_dataOf] at h

lemma mem_negativeRemoteCylinder_dataList (g : TorusHeight 4) :
    g ∈ negativeRemoteCylinder ↔ dataOf g ∈ negativeRemoteAllData.toFinset := by
  change g ∈ offOrbitSpinCylinder fourTarget negativeRemoteHeight ↔ _
  rw [mem_negativeRemoteCylinder_iff_dataOf, negativeRemoteAllData,
    mem_negativeRemoteClassDataList_dataOf]
  simp

lemma mem_negativeRemotePlus_dataList (g : TorusHeight 4) :
    g ∈ remotePlus fourTarget negativeRemoteCylinder negativeRemoteHeight ↔
      dataOf g ∈ negativeRemotePlusData.toFinset := by
  simp only [remotePlus, Finset.mem_filter, negativeRemoteCylinder,
    remoteFibre_offOrbitSpinCylinder, mem_negativeRemoteCylinder_iff_dataOf,
    evenSpin_fourTarget_dataOf, negativeRemotePlusData,
    mem_negativeRemoteClassDataList_dataOf, PlusTargetData]

lemma mem_negativeRemoteLegalPlus_dataList (g : TorusHeight 4) :
    g ∈ remoteLegalPlus fourTarget negativeRemoteCylinder negativeRemoteHeight ↔
      dataOf g ∈ negativeRemoteLegalPlusData.toFinset := by
  simp only [mem_remoteLegalPlus, negativeRemoteCylinder,
    remoteFibre_offOrbitSpinCylinder, mem_negativeRemoteCylinder_iff_dataOf,
    legalCenter_fourTarget_dataOf, evenSpin_fourTarget_dataOf,
    negativeRemoteLegalPlusData]
  rw [mem_negativeRemoteClassDataList_dataOf]
  rfl

lemma mem_negativeRemoteLegalMinus_dataList (g : TorusHeight 4) :
    g ∈ remoteLegalMinus fourTarget negativeRemoteCylinder negativeRemoteHeight ↔
      dataOf g ∈ negativeRemoteLegalMinusData.toFinset := by
  simp only [mem_remoteLegalMinus, negativeRemoteCylinder,
    remoteFibre_offOrbitSpinCylinder, mem_negativeRemoteCylinder_iff_dataOf,
    legalCenter_fourTarget_dataOf, evenSpin_fourTarget_dataOf,
    negativeRemoteLegalMinusData]
  rw [mem_negativeRemoteClassDataList_dataOf]
  rfl

lemma mem_negativeRemoteFrozenPlus_dataList (g : TorusHeight 4) :
    g ∈ remoteFrozenPlus fourTarget negativeRemoteCylinder negativeRemoteHeight ↔
      dataOf g ∈ negativeRemoteFrozenPlusData.toFinset := by
  simp only [mem_remoteFrozenPlus, negativeRemoteCylinder,
    remoteFibre_offOrbitSpinCylinder, mem_negativeRemoteCylinder_iff_dataOf,
    legalCenter_fourTarget_dataOf, evenSpin_fourTarget_dataOf,
    negativeRemoteFrozenPlusData]
  rw [mem_negativeRemoteClassDataList_dataOf]
  rfl

lemma mem_negativeRemoteFrozenMinus_dataList (g : TorusHeight 4) :
    g ∈ remoteFrozenMinus fourTarget negativeRemoteCylinder negativeRemoteHeight ↔
      dataOf g ∈ negativeRemoteFrozenMinusData.toFinset := by
  simp only [mem_remoteFrozenMinus, negativeRemoteCylinder,
    remoteFibre_offOrbitSpinCylinder, mem_negativeRemoteCylinder_iff_dataOf,
    legalCenter_fourTarget_dataOf, evenSpin_fourTarget_dataOf,
    negativeRemoteFrozenMinusData]
  rw [mem_negativeRemoteClassDataList_dataOf]
  rfl

/-- The complete selected fibre has the honest finite denominator `40`. -/
theorem card_negativeRemoteCylinder : negativeRemoteCylinder.card = 40 :=
  (card_negativeRemoteClass negativeRemoteCylinder
    (P := fun _ => True) mem_negativeRemoteCylinder_dataList).trans
      negativeRemoteData_certificate.1

theorem card_negativeRemotePlus :
    (remotePlus fourTarget negativeRemoteCylinder negativeRemoteHeight).card = 8 :=
  (card_negativeRemoteClass _ (P := PlusTargetData)
    mem_negativeRemotePlus_dataList).trans negativeRemoteData_certificate.2.1

theorem card_negativeRemoteLegalPlus :
    (remoteLegalPlus fourTarget negativeRemoteCylinder negativeRemoteHeight).card = 8 :=
  (card_negativeRemoteClass _
    (P := fun d => LegalTargetData d ∧ PlusTargetData d)
    mem_negativeRemoteLegalPlus_dataList).trans
      negativeRemoteData_certificate.2.2.1

theorem card_negativeRemoteLegalMinus :
    (remoteLegalMinus fourTarget negativeRemoteCylinder negativeRemoteHeight).card = 8 :=
  (card_negativeRemoteClass _
    (P := fun d => LegalTargetData d ∧ MinusTargetData d)
    mem_negativeRemoteLegalMinus_dataList).trans
      negativeRemoteData_certificate.2.2.2.1

theorem card_negativeRemoteFrozenPlus :
    (remoteFrozenPlus fourTarget negativeRemoteCylinder negativeRemoteHeight).card = 0 :=
  (card_negativeRemoteClass _
    (P := fun d => ¬ LegalTargetData d ∧ PlusTargetData d)
    mem_negativeRemoteFrozenPlus_dataList).trans
      negativeRemoteData_certificate.2.2.2.2.1

theorem card_negativeRemoteFrozenMinus :
    (remoteFrozenMinus fourTarget negativeRemoteCylinder negativeRemoteHeight).card = 24 :=
  (card_negativeRemoteClass _
    (P := fun d => ¬ LegalTargetData d ∧ MinusTargetData d)
    mem_negativeRemoteFrozenMinus_dataList).trans
      negativeRemoteData_certificate.2.2.2.2.2

/-- The selected off-orbit cylinder is proper in the actual 990-height model. -/
theorem negativeRemoteCylinder_ne_univ :
    negativeRemoteCylinder ≠ (Finset.univ : Finset (TorusHeight 4)) := by
  intro heq
  have hc : negativeRemoteCylinder.card =
      (Finset.univ : Finset (TorusHeight 4)).card := congrArg Finset.card heq
  rw [card_negativeRemoteCylinder, Finset.card_univ,
    TorusLimit.NativeFourTorusFlatSectorFloor.card_torusHeight_four] at hc
  norm_num at hc

/-- The literal normalized one-site probability is `1/5`, with denominator
supplied by the complete remote relation fibre itself. -/
theorem negativeRemotePlusProbability_eq_one_fifth :
    remotePlusProbability fourTarget negativeRemoteCylinder negativeRemoteHeight =
      (1 : ℝ) / 5 := by
  rw [remotePlusProbability_eq_div, remoteFibre_negativeRemoteCylinder,
    card_negativeRemotePlus, card_negativeRemoteCylinder]
  norm_num

theorem negativeRemoteTotalProbability_eq_one :
    remoteTotalProbability fourTarget negativeRemoteCylinder negativeRemoteHeight = 1 :=
  remoteTotalProbability_eq_one _ _ _

/-- In particular the period-two lower bound cannot be exported here. -/
theorem not_one_div_two_le_negativeRemotePlusProbability :
    ¬ ((1 : ℝ) / 2 ≤
      remotePlusProbability fourTarget negativeRemoteCylinder negativeRemoteHeight) := by
  rw [negativeRemotePlusProbability_eq_one_fifth]
  norm_num

/-- The exact frozen-minus/frozen-plus comparison at strength one fails, even
though the global period-four counts satisfy `68 ≤ 466`. -/
theorem negativeRemote_qOne_frozen_comparison_fails :
    ¬ ((remoteFrozenMinus fourTarget negativeRemoteCylinder negativeRemoteHeight).card ≤
      1 * (remoteFrozenPlus fourTarget negativeRemoteCylinder negativeRemoteHeight).card) := by
  rw [card_negativeRemoteFrozenMinus, card_negativeRemoteFrozenPlus]
  norm_num

theorem global_four_frozen_comparison_holds :
    (frozenMinus (n := 4) fourIndices ∅ ()).card ≤
      (frozenPlus (n := 4) fourIndices ∅ ()).card := by
  rw [FourData.card_frozenMinus_four, FourData.card_frozenPlus_four]
  norm_num

/-- Specialization of the off-orbit proof to the actual conditioning event. -/
theorem offOrbitEvent_negativeRemoteCylinder :
    OffOrbitEvent fourTarget negativeRemoteCylinder :=
  offOrbitEvent_offOrbitSpinCylinder _ _

lemma negativeRemoteHeight_mem_negativeRemoteCylinder :
    negativeRemoteHeight ∈ negativeRemoteCylinder :=
  mem_offOrbitSpinCylinder_self _ _

lemma negativeRemotePlus_nonempty :
    (remotePlus fourTarget negativeRemoteCylinder negativeRemoteHeight).Nonempty := by
  apply Finset.card_pos.mp
  rw [card_negativeRemotePlus]
  norm_num

/-- A genuinely new unconditional finite-fibre bound (in fact an equality),
with no `hfrozen` premise. -/
theorem one_div_five_le_negativeRemotePlusProbability :
    (1 : ℝ) / 5 ≤
      remotePlusProbability fourTarget negativeRemoteCylinder negativeRemoteHeight := by
  rw [negativeRemotePlusProbability_eq_one_fifth]

instance fourRemoteTorusHeightMeasurableSpace : MeasurableSpace (TorusHeight 4) := ⊤

/-- The selected cylinder as a measurable finite conditioning event. -/
def negativeRemoteEvent : Set (TorusHeight 4) :=
  {g | g ∈ negativeRemoteCylinder}

/-- The proper nonempty event has the exact uniform mass `40/990`. -/
theorem uniform_negativeRemoteEvent_mass :
    (PMF.uniformOfFintype (TorusHeight 4)).toMeasure negativeRemoteEvent =
      (40 : ℝ≥0∞) / 990 := by
  classical
  rw [PMF.toMeasure_uniformOfFintype_apply]
  · have hc : Fintype.card negativeRemoteEvent = 40 := by
      let e : negativeRemoteEvent ≃ {g : TorusHeight 4 // g ∈ negativeRemoteCylinder} :=
        { toFun := fun g => ⟨g.1, g.2⟩
          invFun := fun g => ⟨g.1, g.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_coe, card_negativeRemoteCylinder]
    rw [hc, TorusLimit.NativeFourTorusFlatSectorFloor.card_torusHeight_four]
    norm_num
  · exact MeasurableSet.of_discrete

/-- The event is inhabited through the explicit zero-winding height. -/
instance negativeRemoteZeroWindingNonempty : Nonempty (ZeroWindingEnvironment 4) :=
  ⟨(zeroWindingHeightEquiv 4).symm negativeRemoteHeight⟩

/-- The same mass on `actualTorusHeightLaw`, the pushforward of the literal
uniform both-zero-winding law. -/
theorem actual_negativeRemoteEvent_mass :
    (actualTorusHeightLaw 4).toMeasure negativeRemoteEvent = (40 : ℝ≥0∞) / 990 := by
  rw [actualTorusHeightLaw_eq_uniform]
  exact uniform_negativeRemoteEvent_mass

@[simp] theorem actual_negativeRemoteEvent_mass_pos :
    0 < (actualTorusHeightLaw 4).toMeasure negativeRemoteEvent := by
  rw [actual_negativeRemoteEvent_mass]
  norm_num

end
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourRemoteFibre
