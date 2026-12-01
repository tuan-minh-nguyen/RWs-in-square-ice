import SquareIce.Components.ActualStrictAnnulusProtectiveMoment
import SquareIce.Components.O3ProtectedCutoffComparison
import SquareIce.Analysis.O3ActualCellCoherentSecondMoment

set_option warningAsError true

/-!
# Circuit protection transported to the actual changing-cell event

A single two-orientation circuit, pulled back through the checkerboard phase
translation, protects every added dyadic level on every face of a finite
rectangular cell.  The rectangular face set is explicitly connected, and one
circuit at the smallest added dyadic scale suffices for all later levels.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set Classical

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport

open SquareIce Components InfiniteVolume TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison
open SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

set_option maxHeartbeats 800000

noncomputable section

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

/-- The literal native coarse response at one cumulative cutoff. -/
noncomputable def cumulativeNativeCoarseResponse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (ω : Environment) : ℝ :=
  inner ℝ P (CelisoDuality.cellCoarse U
    (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N)
      U ((ω, σ), θ) x) ν hν P)

/-- The native and observable formulations of the coarse response coincide. -/
lemma cumulativeNativeCoarseResponse_eq_observable
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (ω : Environment) :
    cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν P ω =
      inner ℝ P (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite N σ)
        U ν hν θ x ω P) := rfl

/-- Finite-range cell data puts every native coarse response in every `Lp`. -/
lemma memLp_cumulativeNativeCoarseResponse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (p : ℝ≥0∞) :
    MemLp (cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν P) p D.π := by
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange := cumulativeNormalized_finiteRange D hfinite N
  let A := phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x
  exact A.memLp_comp (μ := D.π) p (fun g =>
    inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))

/-- Exact two-cutoff square-integrability and the two-term Minkowski budget. -/
lemma integral_nativeCoarseResponse_abs_sub_sq_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    MemLp (fun ω => |cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν P ω -
      cumulativeNativeCoarseResponse D hfinite M σ U θ x ν hν P ω|) 2 D.π ∧
    (∫ ω, |cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν P ω -
      cumulativeNativeCoarseResponse D hfinite M σ U θ x ν hν P ω| ^ 2 ∂D.π) ≤
      2 * ((∫ ω, cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν P ω ^ 2 ∂D.π) +
        (∫ ω, cumulativeNativeCoarseResponse D hfinite M σ U θ x ν hν P ω ^ 2 ∂D.π)) := by
  let qN := cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν P
  let qM := cumulativeNativeCoarseResponse D hfinite M σ U θ x ν hν P
  have hN : MemLp qN 2 D.π := memLp_cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν P 2
  have hM : MemLp qM 2 D.π := memLp_cumulativeNativeCoarseResponse D hfinite M σ U θ x ν hν P 2
  have habs : MemLp (fun ω => |qN ω - qM ω|) 2 D.π := (hN.sub hM).abs
  refine ⟨habs, ?_⟩
  have hpoint (ω : Environment) : |qN ω - qM ω| ^ 2 ≤
      2 * (qN ω ^ 2 + qM ω ^ 2) := by
    rw [sq_abs]
    nlinarith [sq_nonneg (qN ω + qM ω)]
  change (∫ ω, |qN ω - qM ω| ^ 2 ∂D.π) ≤ _
  calc
    _ ≤ ∫ ω, 2 * (qN ω ^ 2 + qM ω ^ 2) ∂D.π :=
      integral_mono habs.integrable_sq ((hN.integrable_sq.add hM.integrable_sq).const_mul 2) hpoint
    _ = _ := by
      rw [integral_const_mul, integral_add hN.integrable_sq hM.integrable_sq]

/-- The strict cut-arm tail bounds failure of the literal finite-cell event.
No face-cardinality or interval-length union bound is needed: the same circuit
is used at every face and every added level. -/
theorem measureReal_cumulativeCellConstantBetween_compl_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    D.π.real {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}ᶜ ≤
      2 * (r / R) ^ E.beta := by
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
  have hfail := measure_twoOrientation_compl_le_of_strictJordanCutArmTails
    D E hK a hr hrR
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hq : 0 ≤ 2 * (r / R) ^ E.beta :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg hr0 hR0.le) _)
  have hfailReal : D.π.real Gᶜ ≤ 2 * (r / R) ^ E.beta := by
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

/-- **Actual bad-event rough-response estimate.**  The fourth face moments on
the corrected coherent sign law supply both cutoff response second
moments.  The strict circuit tail supplies the common exceptional event.  The
conclusion controls the absolute new-minus-old response and has exactly the
halved tail exponent `β/2`. -/
theorem exists_integral_cumulativeNativeCoarseResponse_abs_sub_compl_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hcutM : (M + 1 : ℝ) ≤ L * s ^ 2) (hcutN : (N + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, {ω | CumulativeCellConstantBetween D
        (actualOddFiniteField D E hradius) M N σ U θ x ω}ᶜ.indicator
          (fun ω => |cumulativeNativeCoarseResponse D
              (actualOddFiniteField D E hradius) N σ U θ x ν (by linarith) P ω -
            cumulativeNativeCoarseResponse D
              (actualOddFiniteField D E hradius) M σ U θ x ν (by linarith) P ω|) ω ∂D.π) ≤
        Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨CN, hCN, hmomN₀⟩ :=
    coherent_exists_nativeActualCoarse_rawSecondMoment_explicit_bound
      D E hradius hcross S L hL N σ U θ x ν s hν hνs P hcutN hp hq
  obtain ⟨CM, hCM, hmomM₀⟩ :=
    coherent_exists_nativeActualCoarse_rawSecondMoment_explicit_bound
      D E hradius hcross S L hL M σ U θ x ν s hν hνs P hcutM hp hq
  let C := (18 + 128 * CN * L ^ 2) + (18 + 128 * CM * L ^ 2)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  let A : Set Environment := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
  let qN : Environment → ℝ := cumulativeNativeCoarseResponse D hfinite N σ U θ x ν (by linarith) P
  let qM : Environment → ℝ := cumulativeNativeCoarseResponse D hfinite M σ U θ x ν (by linarith) P
  change (∫ ω, Aᶜ.indicator (fun ω => |qN ω - qM ω|) ω ∂D.π) ≤ _
  have hν0 : 0 < ν := by linarith
  have hs : 0 ≤ s := by linarith
  have hmomN : (∫ ω, qN ω ^ 2 ∂D.π) ≤ C * s ^ 2 := by
    apply hmomN₀.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
    dsimp only [C]
    nlinarith [show 0 ≤ 18 + 128 * CM * L ^ 2 by positivity]
  have hmomM : (∫ ω, qM ω ^ 2 ∂D.π) ≤ C * s ^ 2 := by
    apply hmomM₀.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
    dsimp only [C]
    nlinarith [show 0 ≤ 18 + 128 * CN * L ^ 2 by positivity]
  have hpair := integral_nativeCoarseResponse_abs_sub_sq_le
    D hfinite M N σ U θ x ν hν0 P
  have hQ : MemLp (fun ω => |qN ω - qM ω|) 2 D.π := hpair.1
  have hsecond : (∫ ω, |qN ω - qM ω| ^ 2 ∂D.π) ≤ (4 * C) * s ^ 2 := by
    calc
      _ ≤ 2 * ((∫ ω, qN ω ^ 2 ∂D.π) + (∫ ω, qM ω ^ 2 ∂D.π)) := hpair.2
      _ ≤ (4 * C) * s ^ 2 := by nlinarith
  have hA : MeasurableSet A := measurableSet_cumulativeCellConstantBetween
    D hfinite M N σ U θ x
  have hcs := integral_indicator_response_le_of_sq_bound hQ
    (fun ω => abs_nonneg (qN ω - qM ω)) hA.compl (by positivity : 0 ≤ 4 * C) hs hsecond
  have hfail : D.π.real Aᶜ ≤ 2 * (r / R) ^ E.beta :=
    measureReal_cumulativeCellConstantBetween_compl_le D E hK hfinite M N σ U θ x
      hr hrR hmr hnr hmR hnR hcircuit
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ r := by linarith
  have ht : 0 ≤ r / R := div_nonneg hr0 hR0.le
  have hsqrt : Real.sqrt (2 * (r / R) ^ E.beta) =
      Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
    calc
      Real.sqrt (2 * (r / R) ^ E.beta) =
          Real.sqrt 2 * Real.sqrt ((r / R) ^ E.beta) :=
        Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * ((r / R) ^ E.beta) ^ (1 / (2 : ℝ)) := by
        congr 1
        exact Real.sqrt_eq_rpow _
      _ = Real.sqrt 2 * (r / R) ^ (E.beta * (1 / (2 : ℝ))) := by
        rw [← Real.rpow_mul ht]
      _ = Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by ring_nf
  calc
    _ ≤ Real.sqrt (4 * C) * s * Real.sqrt (D.π.real Aᶜ) := hcs
    _ ≤ Real.sqrt (4 * C) * s * Real.sqrt (2 * (r / R) ^ E.beta) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfail)
        (mul_nonneg (Real.sqrt_nonneg _) hs)
    _ = _ := by rw [hsqrt]; ring

/-- Unit-square client at inner radius four and outer radius eight.  The
common exceptional response therefore has scale factor exactly `(1/2)^(β/2)`. -/
theorem exists_unitCell_cumulativeNativeCoarseResponse_abs_sub_compl_le_one_half
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L)
    (M N : ℕ) (σ : Phase) (θ : GridOffset (squareRect 1 (by decide)))
    (x : Lattice) (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hcutM : (M + 1 : ℝ) ≤ L * s ^ 2) (hcutN : (N + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s)
    (hcircuit : 33 ≤ dyadicScale (M + 1)) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, {ω | CumulativeCellConstantBetween D
        (actualOddFiniteField D E hradius) M N σ (squareRect 1 (by decide)) θ x ω}ᶜ.indicator
          (fun ω => |cumulativeNativeCoarseResponse D
              (actualOddFiniteField D E hradius) N σ (squareRect 1 (by decide)) θ x ν
                (by linarith) P ω -
            cumulativeNativeCoarseResponse D
              (actualOddFiniteField D E hradius) M σ (squareRect 1 (by decide)) θ x ν
                (by linarith) P ω|) ω ∂D.π) ≤
        Real.sqrt (4 * C) * s * Real.sqrt 2 * ((1 : ℝ) / 2) ^ (E.beta / 2) := by
  obtain ⟨C, hC, h⟩ := exists_integral_cumulativeNativeCoarseResponse_abs_sub_compl_le
    D E hradius hK hcross S L hL M N σ (squareRect 1 (by decide)) θ x ν s hν hνs P
      hcutM hcutN hp hq (R := (8 : ℝ)) (r := (4 : ℝ))
      (by norm_num) (by norm_num)
      (by norm_num [squareRect]) (by norm_num [squareRect])
      (by norm_num [squareRect]) (by norm_num [squareRect])
      (by norm_num; simpa only [dyadicScale_succ] using hcircuit)
  refine ⟨C, hC, ?_⟩
  norm_num at h ⊢
  exact h

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
