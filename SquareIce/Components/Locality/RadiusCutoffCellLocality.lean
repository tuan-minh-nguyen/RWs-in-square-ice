import SquareIce.Components.Radius.RadiusCutoffCellData
import SquareIce.Components.Heights.LocalHeight

/-! # Local determination of a radius-cutoff cell -/

open Set SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.O3LocalDependence

namespace SquareIce.ComponentBandBridge.RealRadiusCutoff

private theorem active_data_of_heightBox {I : Set ℝ} {M K : ℕ}
    (hI : I ⊆ Iic ((K : ℝ) + 1)) (i : OddFaceIndex) (x : Lattice)
    (hx₁ : |x.1| ≤ (M : ℤ)) (hx₂ : |x.2| ≤ (M : ℤ))
    {ω η : Environment}
    (h : ∀ z ∈ boxFaces (M + K + 1), normalizedHeight ω z = normalizedHeight η z)
    (ha : ActiveAt I i x ω) :
    ActiveAt I i x η ∧ normalizedSummand i x η = normalizedSummand i x ω := by
  obtain ⟨hC, hp, hr⟩ := ha
  have hb := component_containedInBox_of_active i.2 hC hp (hI hr) hx₁ hx₂
  have hc := complementComponent_eq_of_agree_on_box hC h hb
  have hD : FiniteComponentAt i.1 η := by
    change (complementComponent (normalizedHeight η) i.1).Finite
    rw [hc]
    exact hC
  have hd := componentData_eq_of_agree_on_box hC hD h hb x
  refine ⟨⟨hD, ?_, ?_⟩, ?_⟩
  · rwa [hd.2.1]
  · rwa [hd.2.2.2.1]
  · unfold normalizedSummand componentMultiplicity AEActualBandData.saturatedSummand
    simp only [componentPotentialOrZero_of_finite hC, componentPotentialOrZero_of_finite hD]
    rw [hd.1, hd.2.1, hd.2.2.2.2]

/-- The radius cutoff at any face in the side-`2M` box is determined by
the arrows in the box enlarged by its radius bound. -/
theorem value_eq_of_boxArrowAgreement {I : Set ℝ} {M K : ℕ}
    (hI : I ⊆ Iic ((K : ℝ) + 1)) (x : Lattice)
    (hx₁ : |x.1| ≤ (M : ℤ)) (hx₂ : |x.2| ≤ (M : ℤ))
    {ω η : Environment} (h : BoxArrowAgreement (M + K + 1) ω η) :
    value I K x ω = value I K x η := by
  have hh (z : Lattice) (hz : z ∈ boxFaces (M + K + 1)) :
      normalizedHeight ω z = normalizedHeight η z := by
    simp only [boxFaces, Finset.mem_product, Finset.mem_Icc] at hz
    exact normalizedHeight_eq_of_boxArrowAgreement h z (abs_le.mpr hz.1) (abs_le.mpr hz.2)
  unfold value cylinder
  apply Finset.sum_congr rfl
  intro i _
  by_cases hω : ActiveAt I i x ω
  · obtain ⟨hη, hval⟩ := active_data_of_heightBox hI i x hx₁ hx₂ hh hω
    rw [if_pos hω, if_pos hη, hval]
  · have hη : ¬ ActiveAt I i x η := fun hi =>
      hω (active_data_of_heightBox hI i x hx₁ hx₂ (fun z hz => (hh z hz).symm) hi).1
    rw [if_neg hω, if_neg hη]

open PhaseAugmented

/-- At fixed phase the cutoff on a cell is determined by a box of arrows
about its lower-left face. This applies to the planar cutoff by taking
`I = Iic (R - 2)`. -/
theorem cellData_eq_of_boxArrowAgreement {I : Set ℝ} {K : ℕ}
    (hI : I ⊆ Iic ((K : ℝ) + 1)) (U : Rect) (z : Lattice) (σ : Phase)
    {ω η : Environment}
    (h : BoxArrowAgreement (max U.m U.n + K + 3) (translate z ω) (translate z η)) :
    (cellData I K hI U z).toFun (ω, σ) = (cellData I K hI U z).toFun (η, σ) := by
  let σ' := σ + phaseIncrement z
  let a := phaseAnchor σ'
  let M := max U.m U.n + 1
  have ha : a = (0 : Lattice) ∨ a = phaseOneAnchor := by
    rcases phase_anchor_eq_zero_or_one σ' with hσ | hσ
    · left
      simp [a, hσ]
    · right
      simp [a, hσ]
  have ha₁ : |a.1| ≤ 1 := by rcases ha with h | h <;> norm_num [h, phaseOneAnchor]
  have ha₂ : a.2 = 0 := by rcases ha with h | h <;> simp [h, phaseOneAnchor]
  have hh : BoxArrowAgreement (M + K + 1)
      (translate a (translate z ω)) (translate a (translate z η)) := by
    intro y hy₁ hy₂
    have hb₁ := (abs_add_le y.1 a.1).trans (add_le_add hy₁ ha₁)
    have hbound : (↑(M + K + 1) : ℤ) + 1 = ↑(max U.m U.n + K + 3) := by
      dsimp only [M]
      push_cast
      ring
    exact h (y + a) (hb₁.trans_eq hbound) (by
      simpa only [Prod.snd_add, ha₂, add_zero] using
        (hy₂.trans (le_add_of_nonneg_right (by norm_num : (0 : ℤ) ≤ 1))).trans_eq hbound)
  funext f
  let x : Lattice := ((f.1.val : ℤ), (f.2.val : ℤ))
  have h₁ : f.1.val < U.m := f.1.isLt
  have h₂ : f.2.val < U.n := f.2.isLt
  have hx₁ : |(x - a).1| ≤ (M : ℤ) := by
    rw [abs_le] at ha₁ ⊢
    simp only [x, M, Prod.fst_sub, Nat.cast_add, Nat.cast_one]
    omega
  have hx₂ : |(x - a).2| ≤ (M : ℤ) := by
    rw [abs_le]
    simp only [x, M, Prod.snd_sub, ha₂, sub_zero, Nat.cast_add, Nat.cast_one]
    omega
  let F := phaseField I K hI
  change F.toFun σ ω (z + x) = F.toFun σ η (z + x)
  rw [add_comm z x, ← F.covariant σ z ω x, ← F.covariant σ z η x]
  exact value_eq_of_boxArrowAgreement hI (x - a) hx₁ hx₂ hh

end SquareIce.ComponentBandBridge.RealRadiusCutoff
