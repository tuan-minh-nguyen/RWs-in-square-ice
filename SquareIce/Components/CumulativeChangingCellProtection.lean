/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.ActualStrictAnnulusProtectiveMoment
import SquareIce.InfiniteVolume.StationaryCellTrial

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 800000

/-! # Circuit protection for the actual changing-cell event -/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory Filter Set

namespace SquareIce.ComponentBandBridge

open SquareIce Components InfiniteVolume TorusLimit
open ComponentNormalized ComponentNormalized.ProtectiveTail
open ComponentNormalized.ProtectiveTail.EnclosingCircuit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid

noncomputable section

namespace CumulativeChangingCellGauge

/-- Two-endpoint native protective condition pulled back through the actual
checkerboard phase anchor. No translation covariance or phase change is
used: both fields are evaluated on the same translated environment. -/
def PhaseShellConstantBetween {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (σ : Phase)
    (x y : Lattice) (ω : Environment) : Prop :=
  ShellConstantBetween B (x - phaseAnchor σ) (y - phaseAnchor σ)
    (SquareIce.translate (phaseAnchor σ) ω)

/-- The two-endpoint phase protective event is measurable. -/
theorem measurableSet_phaseShellConstantBetween {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (σ : Phase) (x y : Lattice) :
    MeasurableSet {ω | PhaseShellConstantBetween B σ x y ω} := by
  exact (measurableSet_shellConstantBetween B
    (x - phaseAnchor σ) (y - phaseAnchor σ)).preimage
      (InfiniteVolume.measurable_translate (phaseAnchor σ))

/-- On the native event, a band has exactly equal values at the two
phase-labeled faces. -/
theorem normalizedPhaseValue_eq_of_phaseShellConstantBetween
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    {σ : Phase} {x y : Lattice} {ω : Environment}
    (hω : PhaseShellConstantBetween B σ x y ω) :
    normalizedPhaseValue B σ x ω = normalizedPhaseValue B σ y ω := by
  exact sub_eq_zero.mp (normalizedIncrementBetween_eq_zero_of_shellConstantBetween B hω)

/-- The added signed field on levels `M+1,…,N`, before imposing any
cell-constancy event. -/
noncomputable def cumulativeIntervalPhaseValue
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (x : Lattice) (ω : Environment) : ℝ :=
  ∑ n ∈ Finset.Ico (M + 1) (N + 1),
    normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x ω

/-- Native cell-constant event for the whole interval between two cutoffs.
The lower cutoff is `M` and the upper cutoff is `N`; the fixed cell offset and
anchor are not resampled. -/
def CumulativeCellConstantBetween
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ω : Environment) : Prop :=
  ∀ n ∈ Finset.Ico (M + 1) (N + 1), ∀ f : Rect.Face U,
    PhaseShellConstantBetween (AEActualBandData.dyadicBand D hfinite n) σ
      (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ)))
      (cellAnchor U θ x) ω

/-- The full finite-cell changing-cutoff event is measurable. -/
theorem measurableSet_cumulativeCellConstantBetween
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    MeasurableSet {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω} := by
  let S : Set Environment := ⋂ n ∈ Finset.Ico (M + 1) (N + 1), ⋂ f : Rect.Face U,
    {ω | PhaseShellConstantBetween (AEActualBandData.dyadicBand D hfinite n) σ
      (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ)))
      (cellAnchor U θ x) ω}
  have heq : {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω} = S := by
    ext ω
    simp only [S, CumulativeCellConstantBetween, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  dsimp only [S]
  refine (Finset.Ico (M + 1) (N + 1)).measurableSet_biInter ?_
  intro n hn
  apply MeasurableSet.iInter
  intro f
  exact measurableSet_phaseShellConstantBetween
    (AEActualBandData.dyadicBand D hfinite n) σ _ _

end CumulativeChangingCellGauge

namespace CumulativeChangingCellGaugeStatistics

open CumulativeChangingCellGauge

/-- The full signed interval value is measurable for every pair of cutoffs. -/
theorem measurable_cumulativeIntervalPhaseValue
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (x : Lattice) :
    Measurable (fun ω => cumulativeIntervalPhaseValue D hfinite M N σ x ω) := by
  unfold cumulativeIntervalPhaseValue
  apply Finset.measurable_sum
  intro n _hn
  exact measurable_normalizedPhaseValue
    (AEActualBandData.dyadicBand D hfinite n) σ x

end CumulativeChangingCellGaugeStatistics

namespace CumulativeChangingCellCircuitTransport

open CumulativeChangingCellGauge

/-- The finite rectangular face region rooted at `a`, in arbitrary units. -/
def rectFaceRegion (a : Lattice) (U : Rect) : Set Lattice :=
  {w | ∃ f : Rect.Face U, w = a + ((f.1.val : ℤ), (f.2.val : ℤ))}

lemma mem_rectFaceRegion (a : Lattice) (U : Rect) (f : Rect.Face U) :
    a + ((f.1.val : ℤ), (f.2.val : ℤ)) ∈ rectFaceRegion a U :=
  ⟨f, rfl⟩

lemma zero_mem_rectFaceRegion (a : Lattice) (U : Rect) :
    a ∈ rectFaceRegion a U := by
  let f : Rect.Face U := (⟨0, U.hm⟩, ⟨0, U.hn⟩)
  refine ⟨f, ?_⟩
  change a = a + ((0 : ℤ), (0 : ℤ))
  simp

/-- Eastward then northward paths connect the root to every cell face. -/
theorem reflTransGen_rectFaceRegion (a : Lattice) (U : Rect) :
    ∀ w ∈ rectFaceRegion a U, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ rectFaceRegion a U ∧
        v ∈ rectFaceRegion a U) a w := by
  have horizontal : ∀ (i j : ℕ), i < U.m → j < U.n →
      Relation.ReflTransGen
        (fun u v : Lattice => Adjacent u v ∧ u ∈ rectFaceRegion a U ∧
          v ∈ rectFaceRegion a U)
        (a + ((0 : ℤ), (j : ℤ))) (a + ((i : ℤ), (j : ℤ))) := by
    intro i
    induction i with
    | zero =>
        intro j hi hj
        simpa using (Relation.ReflTransGen.refl :
          Relation.ReflTransGen
            (fun u v : Lattice => Adjacent u v ∧ u ∈ rectFaceRegion a U ∧
              v ∈ rectFaceRegion a U)
            (a + ((0 : ℤ), (j : ℤ))) (a + ((0 : ℤ), (j : ℤ))))
    | succ i ih =>
        intro j hi hj
        have hi' : i < U.m := by omega
        have hprev := ih j hi' hj
        apply hprev.tail
        have hmi : a + ((i : ℤ), (j : ℤ)) ∈ rectFaceRegion a U :=
          mem_rectFaceRegion a U (⟨i, hi'⟩, ⟨j, hj⟩)
        have hmem : a + (((i + 1 : ℕ) : ℤ), (j : ℤ)) ∈ rectFaceRegion a U :=
          mem_rectFaceRegion a U (⟨i + 1, hi⟩, ⟨j, hj⟩)
        refine ⟨?_, ?_, hmem⟩
        · have he : Adjacent (a + ((i : ℤ), (j : ℤ)))
              ((a + ((i : ℤ), (j : ℤ))) + (1, 0)) := Or.inl rfl
          convert he using 1
          all_goals push_cast
          all_goals abel
        · simpa only [Nat.cast_add, Nat.cast_one] using hmi
  have vertical : ∀ (i j : ℕ), i < U.m → j < U.n →
      Relation.ReflTransGen
        (fun u v : Lattice => Adjacent u v ∧ u ∈ rectFaceRegion a U ∧
          v ∈ rectFaceRegion a U)
        (a + ((i : ℤ), (0 : ℤ))) (a + ((i : ℤ), (j : ℤ))) := by
    intro i j
    induction j with
    | zero =>
        intro hi hj
        simpa using (Relation.ReflTransGen.refl :
          Relation.ReflTransGen
            (fun u v : Lattice => Adjacent u v ∧ u ∈ rectFaceRegion a U ∧
              v ∈ rectFaceRegion a U)
            (a + ((i : ℤ), (0 : ℤ))) (a + ((i : ℤ), (0 : ℤ))))
    | succ j ih =>
        intro hi hj
        have hj' : j < U.n := by omega
        have hprev := ih hi hj'
        apply hprev.tail
        have hmi : a + ((i : ℤ), (j : ℤ)) ∈ rectFaceRegion a U :=
          mem_rectFaceRegion a U (⟨i, hi⟩, ⟨j, hj'⟩)
        have hmem : a + ((i : ℤ), (((j + 1 : ℕ) : ℤ))) ∈ rectFaceRegion a U :=
          mem_rectFaceRegion a U (⟨i, hi⟩, ⟨j + 1, hj⟩)
        refine ⟨?_, hmi, hmem⟩
        have he : Adjacent (a + ((i : ℤ), (j : ℤ)))
            ((a + ((i : ℤ), (j : ℤ))) + (0, 1)) :=
          Or.inr (Or.inr (Or.inl rfl))
        convert he using 1
        all_goals push_cast
        all_goals abel
  intro w hw
  rcases hw with ⟨f, rfl⟩
  have hp := (horizontal f.1.val 0 f.1.isLt U.hn).trans
    (vertical f.1.val f.2.val f.1.isLt f.2.isLt)
  have hstart : a + ((0 : ℤ), ((0 : ℕ) : ℤ)) = a := by
    apply Prod.ext <;> simp
  rw [hstart] at hp
  exact hp

lemma rectFaceRegion_subset_centeredFaceBox (a : Lattice) (U : Rect) {q : ℕ}
    (hm : U.m ≤ q) (hn : U.n ≤ q) :
    ∀ w ∈ rectFaceRegion a U, w ∈ centeredFaceBox a q := by
  intro w hw
  rcases hw with ⟨f, rfl⟩
  have hi := f.1.isLt
  have hj := f.2.isLt
  simp only [mem_centeredFaceBox, Prod.fst_add, Prod.snd_add]
  omega

lemma shellConstantBetween_symm {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {x y : Lattice} {ω : Environment}
    (h : ShellConstantBetween B x y ω) : ShellConstantBetween B y x ω := by
  intro i hi
  rcases hi with hi | hi
  · exact (h i (Or.inr hi)).symm
  · exact (h i (Or.inl hi)).symm

/-- One translated circuit gives the literal cumulative changing-cell event.
The circuit's inner radius is `r+1`, its inner box has radius `r`, and its
scale is large enough for the smallest added dyadic band `M+1`. -/
theorem cumulativeCellConstantBetween_of_mem_translated_circuit
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    {r R : ℕ} (hmr : U.m ≤ r) (hnr : U.n ≤ r)
    (hmR : U.m ≤ R) (hnR : U.n ≤ R)
    (hscale : 1 + 4 * (R : ℝ) ≤ dyadicScale (M + 1))
    {ω : Environment}
    (hω : SquareIce.translate (phaseAnchor σ) ω ∈
      actualTwoOrientationNestedCircuitEvent
        (cellAnchor U θ x - phaseAnchor σ) (r + 1) R) :
    CumulativeCellConstantBetween D hfinite M N σ U θ x ω := by
  let a := cellAnchor U θ x - phaseAnchor σ
  let S := rectFaceRegion a U
  have hinner : ∀ w ∈ S, w ∈ centeredFaceBox a r :=
    rectFaceRegion_subset_centeredFaceBox a U hmr hnr
  have houter : ∀ w ∈ S, w ∈ centeredFaceBox a R :=
    rectFaceRegion_subset_centeredFaceBox a U hmR hnR
  have hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w :=
    reflTransGen_rectFaceRegion a U
  intro n hn f
  have hMn : M + 1 ≤ n := (Finset.mem_Ico.mp hn).1
  have hsn : 1 + 4 * (R : ℝ) ≤
      (AEActualBandData.dyadicBand D hfinite n).scale := by
    rw [AEActualBandData.dyadicBand_scale]
    exact hscale.trans (strictMono_dyadicScale.monotone hMn)
  have hprotected := rootedShellConstant_of_mem_actualTwoOrientationNestedCircuitEvent
    (AEActualBandData.dyadicBand D hfinite n) hω S hinner
      (Nat.lt_succ_self r) houter hroot hsn
  have hy : a + ((f.1.val : ℤ), (f.2.val : ℤ)) ∈ S :=
    mem_rectFaceRegion a U f
  have hbetween := shellConstantBetween_symm
    (AEActualBandData.dyadicBand D hfinite n) (hprotected _ hy)
  unfold PhaseShellConstantBetween
  have heq : cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ)) - phaseAnchor σ =
      a + ((f.1.val : ℤ), (f.2.val : ℤ)) := by
    dsimp only [a]
    abel
  rw [heq]
  exact hbetween

end CumulativeChangingCellCircuitTransport

namespace CumulativeChangingCellFirstDefect

open CumulativeChangingCellGauge CumulativeChangingCellCircuitTransport

/-- The literal changing-cell failure probability from a first-defect bound.
No identification of an auxiliary arm count with `actualStrictJordanCutArmK`
is used. The argument order of `hfirst` is inner radius then outer radius;
its call site below converts to the field order of `Inputs.firstDefect`. -/
theorem measureReal_cumulativeCellConstantBetween_compl_le_of_firstDefect
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    {β R r : ℝ} (_hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β))
    (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    D.π.real {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}ᶜ ≤
      2 * (r / R) ^ β := by
  let a := cellAnchor U θ x - phaseAnchor σ
  let z := phaseAnchor σ
  let G : Set Environment := actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊
  let A : Set Environment := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
  have hsub : Aᶜ ⊆ (SquareIce.translate z ⁻¹' G)ᶜ := by
    intro ω hω hgood
    apply hω
    exact cumulativeCellConstantBetween_of_mem_translated_circuit
      D hfinite M N σ U θ x hmr hnr hmR hnR hscale hgood
  have hmono : D.π.real Aᶜ ≤ D.π.real (SquareIce.translate z ⁻¹' G)ᶜ :=
    measureReal_mono hsub
  have hcompl : (SquareIce.translate z ⁻¹' G)ᶜ =
      SquareIce.translate z ⁻¹' Gᶜ := by
    ext ω
    simp
  have hmeasure : D.π (SquareIce.translate z ⁻¹' G)ᶜ = D.π Gᶜ := by
    rw [hcompl]
    exact (D.stationary z).measure_preimage
      (measurableSet_actualTwoOrientationNestedCircuitEvent a _ _).compl.nullMeasurableSet
  have hfail := hfirst a r R hr hrR
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hq : 0 ≤ 2 * (r / R) ^ β :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg hr0 hR0.le) _)
  have hfailReal : D.π.real Gᶜ ≤ 2 * (r / R) ^ β := by
    have hreal := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      ENNReal.ofReal_ne_top).2 hfail
    change (D.π Gᶜ).toReal ≤ _ at hreal
    rw [ENNReal.toReal_ofReal hq] at hreal
    exact hreal
  change D.π.real Aᶜ ≤ _
  calc
    _ ≤ D.π.real (SquareIce.translate z ⁻¹' G)ᶜ := hmono
    _ = D.π.real Gᶜ := congrArg ENNReal.toReal hmeasure
    _ ≤ _ := hfailReal

end CumulativeChangingCellFirstDefect

end
end SquareIce.ComponentBandBridge
