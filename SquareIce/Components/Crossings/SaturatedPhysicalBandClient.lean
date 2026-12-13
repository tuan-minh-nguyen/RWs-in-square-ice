import SquareIce.Analysis.Circuits.CircuitMoment
import SquareIce.Analysis.Circuits.LogAssembly
import SquareIce.Components.Crossings.PhysicalOrderedFamily

set_option warningAsError true

/-!
# Nonempty saturated physical bands on an actual nested shell

A literal manuscript nested shell constructs an actual component with nonzero
potential at its centre. Choosing the band cutoff from that component's
actual dual radius makes the seed-saturated physical band nonempty. No
nonemptiness, positive source count, or ordered-crossing premise is assumed.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Set Classical MeasureTheory Filter
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.Analysis.O2NativeCelwideTwoCircuit
open SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.OrderedRectangleCrossings

namespace SquareIce.TorusLimit.O1PhysicalNesting

noncomputable section

/-- Positivity of the actual duplicate-free same-scale count is exactly the
presence of an active seed in a seed-saturated physical family. -/
theorem sourceSameScaleCount_pos_iff_exists_isActiveAt
    {D : StationaryModel} {ω : Environment}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hf : B.AllFiniteAt ω) (x : Lattice) :
    0 < sourceSameScaleCount (normalizedHeight ω) x B.scale ↔
      ∃ i, B.IsActiveAt i x ω := by
  classical
  have hcomplete : B.SeedComplete := B.seedComplete_of_isSeedSaturated hs
  have hcard := B.physicalBand_card_eq_source hf hcomplete x
  constructor
  · intro hpos
    rw [← hcard] at hpos
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
    obtain ⟨i, hi, _hCi⟩ := Finset.mem_image.mp hC
    exact ⟨i, B.mem_components.mp hi⟩
  · rintro ⟨i, hactive⟩
    have hne : (B.physicalBand hf x).Nonempty := by
      obtain ⟨hC, _hpot, _hlow, _hupp⟩ := hactive
      refine ⟨BoundedOddComponent.ofSeed (B.seed i) (B.oddSeed i) hC, ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨i, B.mem_components.mpr ⟨hC, _hpot, _hlow, _hupp⟩, rfl⟩
    rw [← hcard]
    exact Finset.card_pos.mpr hne

/-- One active saturated seed yields the ordered-crossing family of the whole
physical band, with length exactly the actual source same-scale count. -/
theorem exists_orderedCrossings_of_saturated_isActiveAt
    {D : StationaryModel} {ω : Environment}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hf : B.AllFiniteAt ω)
    (E : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
    (N : DKKLMInput (physicalGeometry E)) (x : Lattice)
    (ht : 32 ≤ B.scale) (hactive : ∃ i, B.IsActiveAt i x ω) :
    0 < sourceSameScaleCount (normalizedHeight ω) x B.scale ∧
      ∃ d : Fin 4, ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧
        HasOrderedCrossings (normalizedHeight ω) x (crossingN B.scale) d sign
          (sourceSameScaleCount (normalizedHeight ω) x B.scale) := by
  classical
  have hcomplete : B.SeedComplete := B.seedComplete_of_isSeedSaturated hs
  have hpos := (sourceSameScaleCount_pos_iff_exists_isActiveAt B hs hf x).mpr hactive
  have hne : (B.physicalBand hf x).Nonempty := by
    rw [← B.physicalBand_card_eq_source hf hcomplete x] at hpos
    exact Finset.card_pos.mp hpos
  have hscale : ∀ C ∈ B.physicalBand hf x,
      B.scale < (physicalGeometry E).radius C ∧
        (physicalGeometry E).radius C ≤ 2 * B.scale := by
    intro C hC
    exact ((B.physicalBand_mem_iff hf hcomplete E x C).mp hC).2
  obtain ⟨d, sign, hsign, hcross⟩ := physical_nonempty_orderedCrossingFamily
    E N x ht (B.physicalBand hf x) hne
      (B.physicalBand_finiteActive hf hcomplete E x)
      (B.physicalBand_intervalClosed hf hcomplete E N x) hscale
  have hcount : 0 < sourceSameScaleCount (normalizedHeight ω) x B.scale :=
    (sourceSameScaleCount_pos_iff_exists_isActiveAt B hs hf x).mpr hactive
  refine ⟨hcount, d, sign, hsign, ?_⟩
  rw [← B.physicalBand_card_eq_source hf hcomplete x]
  exact hcross

/-- The native nested opposite-signed shell gives a scale at which the complete
odd-seed physical band is nonempty and the actual source same-scale count is
strictly positive. The scale is half the actual radius supplied by the shell;
it is not capped or replaced by the annulus parameter. -/
theorem exists_nonempty_saturatedPhysicalBand_of_manuscriptNestedSignedCircuits
    {D : StationaryModel} {ω : Environment}
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ η ∂D.π, FiniteComponentAt i.1 η)
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    {seed : Lattice} {A : ℕ} {outerSign innerSign : ℤ}
    (G : ManuscriptNestedSignedCircuits (normalizedHeight ω) seed A outerSign innerSign)
    (hsign : outerSign ≠ innerSign) {u v : Lattice}
    (hu : u ∈ G.outer) (hv : v ∈ G.inner) (hA : 64 ≤ A) :
    ∃ t : ℝ, 32 < t ∧
      ∀ hfB : (AEActualBandData.saturated D t hfinite).AllFiniteAt ω,
        ((AEActualBandData.saturated D t hfinite).physicalBand hfB seed).Nonempty ∧
        0 < sourceSameScaleCount (normalizedHeight ω) seed t := by
  classical
  obtain ⟨i, hcert⟩ := exists_native_manuscript_shell_lower_certificate
    hf G hsign hu hv (by omega)
  let r : ℝ := dualRadius (normalizedHeight ω) i.1 (hf i)
  have hradiusLower : (A : ℝ) < r := hcert.2.2.2.2.2.1
  have hr : 0 < r := by
    have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
    linarith
  have ht : 32 < r / 2 := by
    have hA64 : (64 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith
  have hlow : r / 2 < r := by linarith
  have hupp : r ≤ 2 * (r / 2) := by linarith
  have hrep : componentPotential (normalizedHeight ω) i.1 (hf i) i.1 ≠ 0 := by
    rcases componentPotential_seed_eq_one_or_neg_one (normalizedHeight ω) i.2 (hf i) with
      hone | hneg
    · rw [hone]
      norm_num
    · rw [hneg]
      norm_num
  have hcentre : componentPotential (normalizedHeight ω) i.1 (hf i) seed ≠ 0 := by
    rw [hcert.2.2.1]
    exact mul_ne_zero (by norm_num) hrep
  refine ⟨r / 2, ht, ?_⟩
  intro hfB
  let B := AEActualBandData.saturated D (r / 2) hfinite
  have hactive : B.IsActiveAt i seed ω := by
    exact ⟨hfB i, hcentre, hlow, hupp⟩
  have hne : (B.physicalBand hfB seed).Nonempty := by
    refine ⟨BoundedOddComponent.ofSeed i.1 i.2 (hfB i), ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨i, B.mem_components.mpr hactive, rfl⟩
  have hcomplete : B.SeedComplete :=
    B.seedComplete_of_isSeedSaturated
      (AEActualBandData.saturated_isSeedSaturated D (r / 2) hfinite)
  have hcard := B.physicalBand_card_eq_source hfB hcomplete seed
  refine ⟨hne, ?_⟩
  change 0 < sourceSameScaleCount (normalizedHeight ω) seed B.scale
  rw [← hcard]
  exact Finset.card_pos.mpr hne

/-- At the scale constructed from the actual shell component, the saturated
physical band has exactly `sourceSameScaleCount` ordered crossings on one
of the four actual manuscript rectangles. The physical band's nonemptiness is
proved above rather than supplied as an input. -/
theorem exists_saturatedPhysicalBand_orderedCrossings_of_manuscriptNestedSignedCircuits
    {D : StationaryModel} {ω : Environment}
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ η ∂D.π, FiniteComponentAt i.1 η)
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    (E : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
    (N : DKKLMInput (physicalGeometry E))
    {seed : Lattice} {A : ℕ} {outerSign innerSign : ℤ}
    (G : ManuscriptNestedSignedCircuits (normalizedHeight ω) seed A outerSign innerSign)
    (hsign : outerSign ≠ innerSign) {u v : Lattice}
    (hu : u ∈ G.outer) (hv : v ∈ G.inner) (hA : 64 ≤ A) :
    ∃ t : ℝ, 32 < t ∧
      ∀ _hfB : (AEActualBandData.saturated D t hfinite).AllFiniteAt ω,
        0 < sourceSameScaleCount (normalizedHeight ω) seed t ∧
        ∃ d : Fin 4, ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧
          HasOrderedCrossings (normalizedHeight ω) seed (crossingN t) d sign
            (sourceSameScaleCount (normalizedHeight ω) seed t) := by
  classical
  obtain ⟨t, ht, hband⟩ :=
    exists_nonempty_saturatedPhysicalBand_of_manuscriptNestedSignedCircuits
      hfinite hf G hsign hu hv hA
  refine ⟨t, ht, ?_⟩
  intro hfB
  let B := AEActualBandData.saturated D t hfinite
  obtain ⟨hne, hcount⟩ := hband hfB
  have hcomplete : B.SeedComplete :=
    B.seedComplete_of_isSeedSaturated
      (AEActualBandData.saturated_isSeedSaturated D t hfinite)
  have hscale : ∀ C ∈ B.physicalBand hfB seed,
      t < (physicalGeometry E).radius C ∧ (physicalGeometry E).radius C ≤ 2 * t := by
    intro C hC
    exact ((B.physicalBand_mem_iff hfB hcomplete E seed C).mp hC).2
  obtain ⟨d, sign, hsign, hcross⟩ := physical_nonempty_orderedCrossingFamily
    E N seed (le_of_lt ht) (B.physicalBand hfB seed) hne
      (B.physicalBand_finiteActive hfB hcomplete E seed)
      (B.physicalBand_intervalClosed hfB hcomplete E N seed) hscale
  refine ⟨hcount, d, sign, hsign, ?_⟩
  change HasOrderedCrossings (normalizedHeight ω) seed (crossingN B.scale) d sign
    (sourceSameScaleCount (normalizedHeight ω) seed B.scale)
  rw [← B.physicalBand_card_eq_source hfB hcomplete seed]
  exact hcross

/-- **Actual positive-measure dyadic-band statistic.**  The uniform DKKLM
circuit input gives positive mass to an actual two-orientation shell.  Its
component has a nonempty saturated physical band and an exact-count ordered
crossing family at one of the seven corresponding dyadic scales.  Neither that
positive band/crossing event nor its measure is an additional hypothesis. -/
theorem exists_dyadicScale_measure_positive_sourceCount_and_orderedCrossings
    {D : StationaryModel} (P : ActualUniformDKKLMCircuitInput D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (seed : Lattice) (k : ℕ) (hk : 7 ≤ k) :
    ∃ q : ℕ, q ∈ ratio128Levels k ∧ 32 ≤ dyadicScale q ∧
      0 < D.π {ω | 0 < sourceSameScaleCount (normalizedHeight ω) seed (dyadicScale q) ∧
        ∃ d : Fin 4, ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧
          HasOrderedCrossings (normalizedHeight ω) seed (crossingN (dyadicScale q)) d sign
            (sourceSameScaleCount (normalizedHeight ω) seed (dyadicScale q))} := by
  classical
  let Good : ℕ → Set Environment := fun q =>
    {ω | 0 < sourceSameScaleCount (normalizedHeight ω) seed (dyadicScale q) ∧
      ∃ d : Fin 4, ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧
        HasOrderedCrossings (normalizedHeight ω) seed (crossingN (dyadicScale q)) d sign
          (sourceSameScaleCount (normalizedHeight ω) seed (dyadicScale q))}
  have hA64 : 64 ≤ ratio128Scale k := by
    have hpow : 2 ^ 6 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [ratio128Scale] using hpow
  have hA0 : 0 < ratio128Scale k := by omega
  have hall : ∀ᵐ ω ∂D.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω :=
    ae_all_iff.mpr hfinite
  have hsubset : actualFixedRatioTwoOrientationCircuitEvent seed (ratio128Scale k) ≤ᵐ[D.π]
      ⋃ q ∈ ratio128Levels k, Good q := by
    filter_upwards [hall, ae_exists_physicalGeometry_dkklm D hfinite] with ω hfin hgeometry hω
    have hk5 : 5 ≤ k := by omega
    rcases exists_manuscriptNestedSignedCircuits_of_twoOrientation hA0 hω with hG | hG
    · obtain ⟨G⟩ := hG
      obtain ⟨i, q, hq, hactive, _hfour⟩ :=
        exists_ratio128_active_component_of_manuscript hfinite hfin k hk5 seed G (by norm_num)
      obtain ⟨E, N, _hplanar⟩ := hgeometry
      have hscale : 32 ≤ (AEActualBandData.dyadicBand D hfinite q).scale := by
        have hkq : k ≤ q := (Finset.mem_Ico.mp hq).1
        calc
          (32 : ℝ) ≤ (64 : ℝ) := by norm_num
          _ ≤ (ratio128Scale k : ℝ) := by exact_mod_cast hA64
          _ = dyadicScale k := cast_ratio128Scale k (by omega)
          _ ≤ dyadicScale q := strictMono_dyadicScale.monotone hkq
      exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq,
        exists_orderedCrossings_of_saturated_isActiveAt
          (AEActualBandData.dyadicBand D hfinite q)
          (AEActualBandData.saturated_isSeedSaturated D (dyadicScale q) hfinite)
          hfin E N seed hscale ⟨i, hactive⟩⟩⟩
    · obtain ⟨G⟩ := hG
      obtain ⟨i, q, hq, hactive, _hfour⟩ :=
        exists_ratio128_active_component_of_manuscript hfinite hfin k hk5 seed G (by norm_num)
      obtain ⟨E, N, _hplanar⟩ := hgeometry
      have hscale : 32 ≤ (AEActualBandData.dyadicBand D hfinite q).scale := by
        have hkq : k ≤ q := (Finset.mem_Ico.mp hq).1
        calc
          (32 : ℝ) ≤ (64 : ℝ) := by norm_num
          _ ≤ (ratio128Scale k : ℝ) := by exact_mod_cast hA64
          _ = dyadicScale k := cast_ratio128Scale k (by omega)
          _ ≤ dyadicScale q := strictMono_dyadicScale.monotone hkq
      exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq,
        exists_orderedCrossings_of_saturated_isActiveAt
          (AEActualBandData.dyadicBand D hfinite q)
          (AEActualBandData.saturated_isSeedSaturated D (dyadicScale q) hfinite)
          hfin E N seed hscale ⟨i, hactive⟩⟩⟩
  have hmass : 0 < P.mass * P.mass :=
    ENNReal.mul_pos P.mass_pos.ne' P.mass_pos.ne'
  have hposUnion : 0 < D.π (⋃ q ∈ ratio128Levels k, Good q) :=
    lt_of_lt_of_le (hmass.trans_le (P.mass_sq_le_twoOrientation seed (ratio128Scale k) (by omega)))
      (measure_mono_ae hsubset)
  by_contra hno
  push Not at hno
  have hzero : ∀ q ∈ ratio128Levels k, D.π (Good q) = 0 := by
    intro q hq
    have hscale : 32 ≤ dyadicScale q := by
      have hkq : k ≤ q := (Finset.mem_Ico.mp hq).1
      calc
        (32 : ℝ) ≤ (64 : ℝ) := by norm_num
        _ ≤ (ratio128Scale k : ℝ) := by exact_mod_cast hA64
        _ = dyadicScale k := cast_ratio128Scale k (by omega)
        _ ≤ dyadicScale q := strictMono_dyadicScale.monotone hkq
    exact nonpos_iff_eq_zero.mp (hno q hq hscale)
  have hsum : ∑ q ∈ ratio128Levels k, D.π (Good q) = 0 :=
    Finset.sum_eq_zero hzero
  have hle : D.π (⋃ q ∈ ratio128Levels k, Good q) ≤
      ∑ q ∈ ratio128Levels k, D.π (Good q) :=
    measure_biUnion_finset_le _ _
  rw [hsum] at hle
  exact (not_lt_of_ge hle) hposUnion

end
end SquareIce.TorusLimit.O1PhysicalNesting
