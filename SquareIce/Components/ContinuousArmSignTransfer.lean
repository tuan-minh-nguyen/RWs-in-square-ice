import SquareIce.Components.ActualContinuousCircuitDefect
import SquareIce.Components.HeightGauge

set_option warningAsError true
open Classical
namespace SquareIce
open Components ComponentBandBridge InfiniteVolume
noncomputable section

theorem signedContinuousAgreementEdges_of_spin_eq
    {h g : ℤ × ℤ → ℤ} (hs : ∀ z, evenSpin g z = evenSpin h z) (s : ℤ) :
    signedContinuousAgreementEdges g s = signedContinuousAgreementEdges h s := by
  ext e
  simp [signedContinuousAgreementEdges, AgreementDiagonal, hs]

theorem signedContinuousAgreementEdges_of_spin_neg
    {h g : ℤ × ℤ → ℤ} (hs : ∀ z, evenSpin g z = -evenSpin h z) (s : ℤ) :
    signedContinuousAgreementEdges g s = signedContinuousAgreementEdges h (-s) := by
  ext e
  change (AgreementDiagonal g e.1 e.2 ∧ evenSpin g e.1 = s) ↔
    (AgreementDiagonal h e.1 e.2 ∧ evenSpin h e.1 = -s)
  unfold AgreementDiagonal
  rw [hs e.1, hs e.2]
  constructor
  · rintro ⟨⟨hd, he, heq⟩, hsg⟩
    exact ⟨⟨hd, he, by omega⟩, by omega⟩
  · rintro ⟨⟨hd, he, heq⟩, hsg⟩
    exact ⟨⟨hd, he, by omega⟩, by omega⟩

theorem continuousAgreementArmEvent_of_globalSign
    {h g : ℤ × ℤ → ℤ}
    (hs : (∀ z, evenSpin g z = evenSpin h z) ∨
      (∀ z, evenSpin g z = -evenSpin h z))
    (x : ℝ × ℝ) (r R : ℝ) (m : ℕ) :
    continuousAgreementArmEvent g x r R m ↔
      continuousAgreementArmEvent h x r R m := by
  unfold continuousAgreementArmEvent
  rcases hs with hs | hs
  · rw [signedContinuousAgreementEdges_of_spin_eq hs 1,
      signedContinuousAgreementEdges_of_spin_eq hs (-1)]
  · rw [signedContinuousAgreementEdges_of_spin_neg hs 1,
      signedContinuousAgreementEdges_of_spin_neg hs (-1)]
    simp only [neg_neg]
    exact hasContinuousAlternatingArms_swap _ _ x r R m

theorem continuousAgreementArmPairCount_of_globalSign
    {h g : ℤ × ℤ → ℤ}
    (hs : (∀ z, evenSpin g z = evenSpin h z) ∨
      (∀ z, evenSpin g z = -evenSpin h z))
    (x : ℝ × ℝ) {r R : ℝ} (hrR : r ≤ R) :
    continuousAgreementArmPairCount g x r R hrR =
      continuousAgreementArmPairCount h x r R hrR := by
  apply Nat.le_antisymm
  · apply (continuousAgreementArmEvent_iff_le h x hrR _).mp
    apply (continuousAgreementArmEvent_of_globalSign hs x r R _).mp
    exact (continuousAgreementArmEvent_iff_le g x hrR _).mpr le_rfl
  · apply (continuousAgreementArmEvent_iff_le g x hrR _).mp
    apply (continuousAgreementArmEvent_of_globalSign hs x r R _).mpr
    exact (continuousAgreementArmEvent_iff_le h x hrR _).mpr le_rfl

private theorem signedCircuit_of_spin_eq {h g : ℤ × ℤ → ℤ}
    (hs : ∀ z, evenSpin g z = evenSpin h z) {s : ℤ} {γ : List Lattice}
    (hc : SignedAgreementCircuit h s γ) : SignedAgreementCircuit g s γ := by
  rcases hc with ⟨⟨hv, hc⟩, hh, hn, hl⟩
  refine ⟨⟨?_, ?_⟩, hh, hn, hl⟩
  · rw [List.forall_iff_forall_mem] at hv ⊢
    intro z hz
    exact ⟨(hv z hz).1, (hs z).trans (hv z hz).2⟩
  · apply hc.imp_of_mem_imp
    intro u v _ _ huv
    exact ⟨huv.1, huv.2.1, (hs u).trans (huv.2.2.trans (hs v).symm)⟩

private theorem signedCircuit_of_spin_neg {h g : ℤ × ℤ → ℤ}
    (hs : ∀ z, evenSpin g z = -evenSpin h z) {s : ℤ} {γ : List Lattice}
    (hc : SignedAgreementCircuit h s γ) : SignedAgreementCircuit g (-s) γ := by
  rcases hc with ⟨⟨hv, hc⟩, hh, hn, hl⟩
  refine ⟨⟨?_, ?_⟩, hh, hn, hl⟩
  · rw [List.forall_iff_forall_mem] at hv ⊢
    intro z hz
    exact ⟨(hv z hz).1, (hs z).trans (congrArg Neg.neg (hv z hz).2)⟩
  · apply hc.imp_of_mem_imp
    intro u v _ _ huv
    exact ⟨huv.1, huv.2.1, (hs u).trans ((congrArg Neg.neg huv.2.2).trans (hs v).symm)⟩

theorem continuousNestedCircuit_of_spin_eq {h g : ℤ × ℤ → ℤ}
    (hs : ∀ z, evenSpin g z = evenSpin h z) (x : ℝ × ℝ)
    (r R : ℝ) (s t : ℤ) (hc : continuousNestedCircuit h x r R s t) :
    continuousNestedCircuit g x r R s t := by
  obtain ⟨γ, δ, hγ, hδ, ho, hi, houter, hinner, hd, hx, hn⟩ := hc
  exact ⟨γ, δ, hγ, hδ, signedCircuit_of_spin_eq hs ho,
    signedCircuit_of_spin_eq hs hi, houter, hinner, hd, hx, hn⟩

theorem continuousNestedCircuit_of_spin_neg {h g : ℤ × ℤ → ℤ}
    (hs : ∀ z, evenSpin g z = -evenSpin h z) (x : ℝ × ℝ)
    (r R : ℝ) (s t : ℤ) (hc : continuousNestedCircuit h x r R s t) :
    continuousNestedCircuit g x r R (-s) (-t) := by
  obtain ⟨γ, δ, hγ, hδ, ho, hi, houter, hinner, hd, hx, hn⟩ := hc
  exact ⟨γ, δ, hγ, hδ, signedCircuit_of_spin_neg hs ho,
    signedCircuit_of_spin_neg hs hi, houter, hinner, hd, hx, hn⟩

theorem continuousTwoOrientationFailure_of_source {h g : ℤ × ℤ → ℤ}
    (hs : (∀ z, evenSpin g z = evenSpin h z) ∨
      (∀ z, evenSpin g z = -evenSpin h z))
    (x : ℝ × ℝ) (r R : ℝ)
    (hf : ¬ (continuousNestedCircuit g x r R 1 (-1) ∨
      continuousNestedCircuit g x r R (-1) 1)) :
    ¬ continuousNestedCircuit h x r R 1 (-1) := by
  intro hc
  apply hf
  rcases hs with hs | hs
  · exact Or.inl (continuousNestedCircuit_of_spin_eq hs x r R 1 (-1) hc)
  · exact Or.inr (by
      simpa only [neg_neg] using continuousNestedCircuit_of_spin_neg hs x r R 1 (-1) hc)

def continuousSignedK (h : ℤ × ℤ → ℤ) (x : ℝ × ℝ) (r R : ℝ)
    (hshift : r + 1 ≤ R - 1) (s t : ℤ) : ℕ :=
  max (if continuousNestedCircuit h x r R s t then 0 else 1)
    (2 * continuousAgreementArmPairCount h x (r + 1) (R - 1) hshift)

theorem actualContinuousK_eq_source_orientation
    (ω : Environment) (h : ℤ × ℤ → ℤ)
    (hs : (∀ z, evenSpin (normalizedHeight ω) z = evenSpin h z) ∨
      (∀ z, evenSpin (normalizedHeight ω) z = -evenSpin h z))
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1) :
    actualContinuousK ω x r R hshift = continuousSignedK h x r R hshift 1 (-1) ∨
    actualContinuousK ω x r R hshift = continuousSignedK h x r R hshift (-1) 1 := by
  have ha : actualContinuousArmCount ω x (r + 1) (R - 1) hshift =
      2 * continuousAgreementArmPairCount h x (r + 1) (R - 1) hshift := by
    change 2 * continuousAgreementArmPairCount (normalizedHeight ω) x
      (r + 1) (R - 1) hshift = _
    rw [continuousAgreementArmPairCount_of_globalSign hs x hshift]
  rcases hs with hs | hs
  · left
    have hc : actualContinuousNestedCircuit ω x r R 1 (-1) ↔
        continuousNestedCircuit h x r R 1 (-1) := by
      constructor
      · exact continuousNestedCircuit_of_spin_eq (fun z => (hs z).symm) x r R 1 (-1)
      · exact continuousNestedCircuit_of_spin_eq hs x r R 1 (-1)
    unfold actualContinuousK continuousSignedK
    rw [ha, hc]
  · right
    have hrev : ∀ z, evenSpin h z = -evenSpin (normalizedHeight ω) z := by
      intro z
      rw [hs z, neg_neg]
    have hc : actualContinuousNestedCircuit ω x r R 1 (-1) ↔
        continuousNestedCircuit h x r R (-1) 1 := by
      constructor
      · intro hC
        simpa only [neg_neg] using
          continuousNestedCircuit_of_spin_neg hrev x r R 1 (-1) hC
      · intro hC
        change continuousNestedCircuit (normalizedHeight ω) x r R 1 (-1)
        simpa only [neg_neg] using
          continuousNestedCircuit_of_spin_neg hs x r R (-1) 1 hC
    unfold actualContinuousK continuousSignedK
    rw [ha, hc]

theorem actualContinuousK_threshold_source_union
    (ω : Environment) (h : ℤ × ℤ → ℤ)
    (hs : (∀ z, evenSpin (normalizedHeight ω) z = evenSpin h z) ∨
      (∀ z, evenSpin (normalizedHeight ω) z = -evenSpin h z))
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1) {m : ℕ}
    (hm : m ≤ actualContinuousK ω x r R hshift) :
    m ≤ continuousSignedK h x r R hshift 1 (-1) ∨
      m ≤ continuousSignedK h x r R hshift (-1) 1 := by
  rcases actualContinuousK_eq_source_orientation ω h hs x hshift with he | he
  · exact Or.inl (by simpa only [he] using hm)
  · exact Or.inr (by simpa only [he] using hm)

theorem continuousArm_globalSign_of_heightRep
    {ω : Environment} {h : Lattice → ℤ}
    (hh : HeightRep ω h) (h0 : Even (h 0)) :
    (∀ z, evenSpin (normalizedHeight ω) z = evenSpin h z) ∨
      (∀ z, evenSpin (normalizedHeight ω) z = -evenSpin h z) := by
  rw [normalizedHeight_eq_sub_origin hh]
  rcases signPow_eq_or (h 0 / 2) with hs | hs
  · left
    intro z
    rw [evenSpin_sub_even h (h 0) h0, hs, one_mul]
  · right
    intro z
    rw [evenSpin_sub_even h (h 0) h0, hs, neg_one_mul]

end
end SquareIce
