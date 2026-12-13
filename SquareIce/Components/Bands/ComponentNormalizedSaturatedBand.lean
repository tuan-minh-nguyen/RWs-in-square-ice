import SquareIce.Components.Locality.SaturatedActualPhaseReconstruction

/-!
# One-copy normalized saturated component bands

Seed saturation marks a finite complementary component once at every one of
its odd faces.  This is useful for covariance, but the raw field consequently
contains `m` copies of the same signed component potential.  Here each marked
summand is multiplied by the reciprocal of the literal component cardinality.
The complete normalized sum on one component is therefore exactly one copy;
no arbitrary representative is selected.

The cardinality is the junk-value-zero `Set.ncard` on an infinite component,
which is harmless because the signed potential is also zero there.  Finite
components contain their seed, so the reciprocal is taken at a positive
integer precisely where it matters.  We prove representative independence,
exact reconstruction of oriented normalized-height increments, measurability,
the unchanged geometric uniform bound, and even-translation covariance.

The checkerboard package at the end gives a genuinely changing bounded
covariant two-phase family on the actual dyadic scales.  This is not a
finite-global-range field and does not yet supply the global summed height
reconstruction or the changing-cell minimizer statistics.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce
namespace ComponentBandBridge
namespace ComponentNormalized

open Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented

noncomputable section

/-- The number of odd-face representatives of one actual complementary
component.  On an infinite component `Set.ncard` is zero by definition. -/
def componentMultiplicity (h : Lattice → ℤ) (seed : Lattice) : ℕ :=
  (complementComponent h seed).ncard

lemma componentMultiplicity_eq_of_mem {h : Lattice → ℤ} {seed v : Lattice}
    (hv : v ∈ complementComponent h seed) :
    componentMultiplicity h v = componentMultiplicity h seed := by
  unfold componentMultiplicity
  rw [SaturatedActualPhase.complementComponent_eq_of_mem hv]

lemma componentMultiplicity_pos {h : Lattice → ℤ} {seed : Lattice}
    (hC : (complementComponent h seed).Finite) :
    0 < componentMultiplicity h seed := by
  unfold componentMultiplicity
  exact (Set.ncard_pos hC).mpr ⟨seed, seed_mem_complementComponent h seed⟩

@[simp] lemma componentSeeds_card_eq_componentMultiplicity {h : Lattice → ℤ}
    {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) :
    (SaturatedActualPhase.componentSeeds hseed hC).card =
      componentMultiplicity h seed := by
  unfold SaturatedActualPhase.componentSeeds componentMultiplicity
  rw [Finset.card_map, Finset.card_attach, Set.ncard_eq_toFinset_card _ hC]

/-- One marked physical summand divided by its component's marked
multiplicity.  Infinite components make no contribution. -/
noncomputable def normalizedSummand (i : OddFaceIndex)
    (x : Lattice) (ω : Environment) : ℝ :=
  (componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹ *
    AEActualBandData.saturatedSummand i x ω

/-- The normalized summand depends only on the physical component, not on the
odd face used to mark it. -/
theorem normalizedSummand_eq_of_mem {ω : Environment} {seed v : Lattice}
    (hseed : OddFace seed) (hv : v ∈ complementComponent (normalizedHeight ω) seed)
    (x : Lattice) :
    normalizedSummand (SaturatedActualPhase.oddIndexOfMem hseed hv) x ω =
      normalizedSummand ⟨seed, hseed⟩ x ω := by
  have hraw : AEActualBandData.saturatedSummand
      ⟨v, oddFace_of_mem_complementComponent hseed hv⟩ x ω =
      AEActualBandData.saturatedSummand ⟨seed, hseed⟩ x ω := by
    simpa only [SaturatedActualPhase.oddIndexOfMem] using
      (SaturatedActualPhase.saturatedSummand_eq_of_mem hseed hv x)
  simp only [normalizedSummand, SaturatedActualPhase.oddIndexOfMem]
  rw [componentMultiplicity_eq_of_mem hv, hraw]

/-- One component's complete normalized sum.  This is still a finite sum over
marked faces; no quotient type or global choice of representatives occurs. -/
noncomputable def normalizedCompleteCylinder (s : Finset OddFaceIndex)
    (x : Lattice) (ω : Environment) : ℝ :=
  ∑ i ∈ s, normalizedSummand i x ω

/-- The `m` copies, each weighted by `m⁻¹`, leave precisely one physical signed
component summand. -/
theorem normalizedCompleteCylinder_componentSeeds {ω : Environment} {seed : Lattice}
    (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) (x : Lattice) :
    normalizedCompleteCylinder (SaturatedActualPhase.componentSeeds hseed hC) x ω =
      AEActualBandData.saturatedSummand ⟨seed, hseed⟩ x ω := by
  classical
  let m := componentMultiplicity (normalizedHeight ω) seed
  have hmpos : 0 < m := componentMultiplicity_pos hC
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmpos)
  calc
    normalizedCompleteCylinder (SaturatedActualPhase.componentSeeds hseed hC) x ω =
        ∑ i ∈ SaturatedActualPhase.componentSeeds hseed hC,
          (m : ℝ)⁻¹ * AEActualBandData.saturatedSummand i x ω := by
      apply Finset.sum_congr rfl
      intro i hi
      have hmem := (SaturatedActualPhase.mem_componentSeeds hseed hC i).mp hi
      change (componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹ *
        AEActualBandData.saturatedSummand i x ω = _
      rw [componentMultiplicity_eq_of_mem hmem]
    _ = (m : ℝ)⁻¹ * AEActualBandData.completeCylinder
          (SaturatedActualPhase.componentSeeds hseed hC) x ω := by
      unfold AEActualBandData.completeCylinder
      rw [Finset.mul_sum]
    _ = (m : ℝ)⁻¹ * ((m : ℝ) *
          AEActualBandData.saturatedSummand ⟨seed, hseed⟩ x ω) := by
      rw [SaturatedActualPhase.completeCylinder_componentSeeds hseed hC,
        componentSeeds_card_eq_componentMultiplicity]
    _ = AEActualBandData.saturatedSummand ⟨seed, hseed⟩ x ω := by
      rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]

/-- Exact normalized-height reconstruction with the cardinality already
cancelled inside every marked summand. -/
theorem height_sub_eq_normalizedCompleteCylinder_sub
    {ω : Environment} {seed u v : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (huv : Adjacent u v) (hu : EvenFace u)
    (hv : v ∈ complementComponent (normalizedHeight ω) seed) :
    ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
      normalizedCompleteCylinder (SaturatedActualPhase.componentSeeds hseed hC) v ω -
        normalizedCompleteCylinder (SaturatedActualPhase.componentSeeds hseed hC) u ω := by
  rw [normalizedCompleteCylinder_componentSeeds hseed hC,
    normalizedCompleteCylinder_componentSeeds hseed hC,
    ← SaturatedActualPhase.height_sub_eq_saturatedSummand_sub hseed hC huv hu hv]

/-- On an exhausted dyadic partial cylinder, reciprocal weighting can be
applied termwise and still reconstructs the same physical increment. -/
noncomputable def normalizedDyadicPartialCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ∑ i ∈ s,
    if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then
      normalizedSummand i x ω else 0

/-- Finite cardinality level sets are locally determined by an explicit finite
component envelope. -/
lemma heightLocallyPersistent_componentMultiplicity_level (seed : Lattice) (n : ℕ) :
    HeightLocallyPersistent (fun ω => ∃ hC : FiniteComponentAt seed ω,
      hC.toFinset.card = n) := by
  rintro ω ⟨hC, hcard⟩
  let R := finiteCoordinateBound hC
  refine ⟨boxFaces (R + 1), fun η hη => ?_⟩
  have hagree : ∀ z ∈ boxFaces (R + 1),
      normalizedHeight ω z = normalizedHeight η z := fun z hz => (hη z hz).symm
  have hcomp := complementComponent_eq_of_agree_on_box hC hagree
    (containedInBox_finiteCoordinateBound hC)
  have hCη : FiniteComponentAt seed η := by
    change (complementComponent (normalizedHeight η) seed).Finite
    rw [hcomp]
    exact hC
  refine ⟨hCη, ?_⟩
  calc
    hCη.toFinset.card = (complementComponent (normalizedHeight η) seed).ncard :=
      (Set.ncard_eq_toFinset_card _ hCη).symm
    _ = (complementComponent (normalizedHeight ω) seed).ncard :=
      congrArg Set.ncard hcomp
    _ = hC.toFinset.card := Set.ncard_eq_toFinset_card _ hC
    _ = n := hcard

lemma measurableSet_componentMultiplicity_level (seed : Lattice) (n : ℕ) :
    MeasurableSet {ω | ∃ hC : FiniteComponentAt seed ω, hC.toFinset.card = n} :=
  measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_componentMultiplicity_level seed n)

/-- Actual component multiplicity is measurable, including its zero value on
infinite components. -/
theorem measurable_componentMultiplicity (seed : Lattice) :
    Measurable (fun ω => componentMultiplicity (normalizedHeight ω) seed) := by
  apply measurable_to_countable'
  intro n
  by_cases hn : n = 0
  · subst n
    have heq : (fun ω => componentMultiplicity (normalizedHeight ω) seed) ⁻¹' {0} =
        {ω | ¬ FiniteComponentAt seed ω} := by
      ext ω
      constructor
      · intro hzero hC
        have hp := componentMultiplicity_pos hC
        change componentMultiplicity (normalizedHeight ω) seed = 0 at hzero
        omega
      · intro hinf
        change componentMultiplicity (normalizedHeight ω) seed = 0
        have hnon : ¬ (complementComponent (normalizedHeight ω) seed).Finite := hinf
        unfold componentMultiplicity
        exact Set.Infinite.ncard hnon
    rw [heq]
    exact (measurableSet_finiteComponentAt seed).compl
  · have heq : (fun ω => componentMultiplicity (normalizedHeight ω) seed) ⁻¹' {n} =
        {ω | ∃ hC : FiniteComponentAt seed ω, hC.toFinset.card = n} := by
      ext ω
      constructor
      · intro hcard
        have hne : componentMultiplicity (normalizedHeight ω) seed ≠ 0 := by
          change componentMultiplicity (normalizedHeight ω) seed = n at hcard
          omega
        have hC : FiniteComponentAt seed ω := Set.finite_of_ncard_ne_zero hne
        refine ⟨hC, ?_⟩
        change componentMultiplicity (normalizedHeight ω) seed = n at hcard
        unfold componentMultiplicity at hcard
        rwa [Set.ncard_eq_toFinset_card _ hC] at hcard
      · rintro ⟨hC, hcard⟩
        change componentMultiplicity (normalizedHeight ω) seed = n
        unfold componentMultiplicity
        rw [Set.ncard_eq_toFinset_card _ hC, hcard]
    rw [heq]
    exact measurableSet_componentMultiplicity_level seed n

lemma measurable_normalizedSummand (i : OddFaceIndex) (x : Lattice) :
    Measurable (fun ω => normalizedSummand i x ω) := by
  have hm : Measurable (fun ω => (componentMultiplicity (normalizedHeight ω) i.1 : ℝ)) :=
    Nat.cast_continuous.measurable.comp (measurable_componentMultiplicity i.1)
  have hs : Measurable (fun ω : Environment =>
      (oddSpin (normalizedHeight ω) i.1 : ℝ)) :=
    Int.cast_continuous.measurable.comp (measurable_oddSpin_normalizedHeight i.1)
  have hp : Measurable (fun ω : Environment =>
      (componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)) :=
    Int.cast_continuous.measurable.comp (measurable_componentPotentialOrZero i.1 x)
  exact hm.inv.mul (hs.mul hp)

end
end ComponentNormalized
end ComponentBandBridge
end SquareIce


namespace SquareIce
namespace ComponentBandBridge
namespace ComponentNormalized

open Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented

noncomputable section

namespace AEActualBandData

variable {D : StationaryModel} {ι κ : Type*}

/-- The actual same-scale band after cancelling the marked multiplicity of
every component separately. -/
noncomputable def normalizedValue (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D ι)
    (x : Lattice) (ω : Environment) : ℝ :=
  ∑ i ∈ B.components x ω, normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω

lemma normalizedValue_eq_sum_seedBoxCandidates
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D ι)
    (x : Lattice) (ω : Environment) :
    normalizedValue B x ω = ∑ i ∈ B.seedBoxCandidates x,
      if B.IsActiveAt i x ω then normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω else 0 := by
  simp only [normalizedValue, _root_.SquareIce.ComponentBandBridge.AEActualBandData.components,
    Finset.sum_filter]

/-- The normalized band is measurable; only its existing finite geometric
candidate set is summed. -/
theorem measurable_normalizedValue
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D ι) (x : Lattice) :
    Measurable (fun ω => normalizedValue B x ω) := by
  rw [show (fun ω => normalizedValue B x ω) = fun ω => ∑ i ∈ B.seedBoxCandidates x,
      if B.IsActiveAt i x ω then normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω else 0 by
    funext ω
    exact normalizedValue_eq_sum_seedBoxCandidates B x ω]
  apply Finset.measurable_sum
  intro i _hi
  exact Measurable.ite (B.measurableSet_isActiveAt i x)
    (measurable_normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x) measurable_const

lemma abs_normalizedSummand_le_abs_saturatedSummand {ω : Environment}
    (i : OddFaceIndex) (hC : (complementComponent (normalizedHeight ω) i.1).Finite)
    (x : Lattice) :
    |normalizedSummand i x ω| ≤ |AEActualBandData.saturatedSummand i x ω| := by
  let m := componentMultiplicity (normalizedHeight ω) i.1
  have hp : 0 < m := componentMultiplicity_pos hC
  have hpR : (0 : ℝ) < m := by exact_mod_cast hp
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hp
  calc
    |normalizedSummand i x ω| = (m : ℝ)⁻¹ *
        |AEActualBandData.saturatedSummand i x ω| := by
      rw [normalizedSummand, abs_mul, abs_inv,
        abs_of_nonneg (Nat.cast_nonneg m)]
    _ ≤ 1 * |AEActualBandData.saturatedSummand i x ω| :=
      mul_le_mul_of_nonneg_right ((inv_le_one₀ hpR).mpr hmR) (abs_nonneg _)
    _ = _ := one_mul _

/-- Inverse-cardinality weights do not increase any active term, so the
existing same-scale geometric bound remains valid verbatim. -/
theorem abs_normalizedValue_le_card
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D ι)
    (x : Lattice) (ω : Environment) :
    |normalizedValue B x ω| ≤ (B.components x ω).card * (2 * |B.scale|) := by
  unfold normalizedValue
  calc
    |∑ i ∈ B.components x ω, normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω| ≤
        ∑ i ∈ B.components x ω, |normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ B.components x ω, (2 * |B.scale|) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hC, _hp, _hl, hu⟩ := B.mem_components.mp hi
      have hs : |(oddSpin (normalizedHeight ω) (B.seed i) : ℝ)| = 1 := by
        rcases oddSpin_eq_or (normalizedHeight ω) (B.seed i) with hs | hs <;>
          simp [hs]
      calc
        |normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω| ≤
            |AEActualBandData.saturatedSummand ⟨B.seed i, B.oddSeed i⟩ x ω| :=
          abs_normalizedSummand_le_abs_saturatedSummand (ω := ω)
            ⟨B.seed i, B.oddSeed i⟩ hC x
        _ = |(componentPotential (normalizedHeight ω) (B.seed i) hC x : ℝ)| := by
          unfold _root_.SquareIce.ComponentBandBridge.AEActualBandData.saturatedSummand
          rw [abs_mul, hs, one_mul, componentPotentialOrZero_of_finite hC]
        _ ≤ dualRadius (normalizedHeight ω) (B.seed i) hC :=
          abs_componentPotential_le_dualRadius _ _ _ _
        _ ≤ 2 * |B.scale| := hu.trans (by linarith [le_abs_self B.scale])
    _ = (B.components x ω).card * (2 * |B.scale|) := by
      simp [nsmul_eq_mul]

theorem abs_normalizedValue_le_sameScaleValueBound
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D ι)
    (x : Lattice) (ω : Environment) :
    |normalizedValue B x ω| ≤ B.sameScaleValueBound := by
  apply (abs_normalizedValue_le_card B x ω).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ 2 * |B.scale|)
  exact_mod_cast B.card_components_le x ω

theorem norm_normalizedValue_le_sameScaleValueBound
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D ι)
    (x : Lattice) (ω : Environment) :
    ‖normalizedValue B x ω‖ ≤ B.sameScaleValueBound := by
  simpa only [Real.norm_eq_abs] using abs_normalizedValue_le_sameScaleValueBound B x ω

/-- Component cardinality transports under every even translation, including
infinite components. -/
theorem componentMultiplicity_translate_normalizedHeight (ω : Environment)
    {z : Lattice} (hz : EvenFace z) (seed : Lattice) :
    componentMultiplicity (normalizedHeight (translate z ω)) seed =
      componentMultiplicity (normalizedHeight ω) (seed + z) := by
  unfold componentMultiplicity
  rw [complementComponent_normalizedHeight_translate ω hz seed]
  apply Set.ncard_preimage_of_injective_subset_range
  · exact fun _ _ h => add_right_cancel h
  · intro y _hy
    exact ⟨y - z, by simp⟩

/-- A normalized physical summand has exact even-translation covariance. -/
theorem normalizedSummand_translate (ω : Environment) (i : OddFaceIndex)
    {z : Lattice} (hz : EvenFace z) (x : Lattice) :
    normalizedSummand i x (translate z ω) =
      normalizedSummand ⟨i.1 + z, (oddFace_add_iff hz).2 i.2⟩ (x + z) ω := by
  unfold normalizedSummand _root_.SquareIce.ComponentBandBridge.AEActualBandData.saturatedSummand
  rw [componentMultiplicity_translate_normalizedHeight ω hz i.1,
    oddSpin_mul_componentPotentialOrZero_normalizedHeight_translate ω hz i.2 x]

lemma normalizedValue_reindex
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D ι) (e : κ ≃ ι)
    (x : Lattice) (ω : Environment) :
    normalizedValue (B.reindex e) x ω = normalizedValue B x ω := by
  unfold normalizedValue
  rw [← B.components_reindex e x ω, Finset.sum_map]
  rfl

lemma normalizedValue_shiftedSeeds_translate
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D ι)
    (z : Lattice) (hz : EvenFace z) (x : Lattice) (ω : Environment) :
    normalizedValue (B.shiftedSeeds z hz) x (translate z ω) =
      normalizedValue B (x + z) ω := by
  unfold normalizedValue
  rw [← B.components_shiftedSeeds_translate z hz x ω]
  apply Finset.sum_congr rfl
  intro i _hi
  change normalizedSummand ⟨B.seed i - z, (B.shiftedSeeds z hz).oddSeed i⟩ x
    (translate z ω) = normalizedSummand ⟨B.seed i, B.oddSeed i⟩ (x + z) ω
  simpa only [sub_add_cancel] using
    (normalizedSummand_translate ω ⟨B.seed i - z, (B.shiftedSeeds z hz).oddSeed i⟩ hz x)

lemma normalizedValue_shiftedSeeds
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D ι)
    (z : Lattice) (hz : EvenFace z) (x : Lattice) (ω : Environment) :
    normalizedValue (B.shiftedSeeds z hz) x ω =
      normalizedValue B (x + z) (translate (-z) ω) := by
  have h := normalizedValue_shiftedSeeds_translate B z hz x (translate (-z) ω)
  simpa only [translate_translate, add_neg_cancel, translate_zero] using h

end AEActualBandData

/-- A seed-saturated normalized band is covariant under every even lattice
translation without any relabelling in its value statement. -/
theorem normalizedValue_translate_of_isSeedSaturated {D : StationaryModel}
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (z : Lattice) (hz : EvenFace z)
    (x : Lattice) (ω : Environment) :
    AEActualBandData.normalizedValue B x (translate z ω) =
      AEActualBandData.normalizedValue B (x + z) ω := by
  let e := _root_.SquareIce.ComponentBandBridge.AEActualBandData.oddFaceTranslate z hz
  have hreindex : B.reindex e = B.shiftedSeeds z hz := by
    cases B with
    | mk seed oddSeed seed_injective scale finiteComponent_ae =>
      simp only [_root_.SquareIce.ComponentBandBridge.AEActualBandData.reindex,
        _root_.SquareIce.ComponentBandBridge.AEActualBandData.shiftedSeeds, e,
        _root_.SquareIce.ComponentBandBridge.AEActualBandData.oddFaceTranslate]
      congr 1
      funext i
      change ∀ j, seed j = j.1 at hs
      change seed (e i) = seed i - z
      rw [hs (e i), hs i]
      rfl
  calc
    AEActualBandData.normalizedValue B x (translate z ω) =
        AEActualBandData.normalizedValue (B.reindex e) x (translate z ω) :=
      (AEActualBandData.normalizedValue_reindex B e x (translate z ω)).symm
    _ = AEActualBandData.normalizedValue (B.shiftedSeeds z hz) x (translate z ω) := by
      rw [hreindex]
    _ = AEActualBandData.normalizedValue B (x + z) ω :=
      AEActualBandData.normalizedValue_shiftedSeeds_translate B z hz x ω

end
end ComponentNormalized
end ComponentBandBridge
end SquareIce


namespace SquareIce
namespace ComponentBandBridge
namespace ComponentNormalized

open Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented

noncomputable section

lemma sum_range_dyadic_eq_normalizedSummand (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (i : OddFaceIndex) (x : Lattice) (ω : Environment) (N : ℕ)
    (hbound : ∀ n, (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω → n ≤ N) :
    (∑ n ∈ Finset.range (N + 1),
      if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then
        normalizedSummand i x ω else 0) = normalizedSummand i x ω := by
  classical
  unfold normalizedSummand
  calc
    _ = ∑ n ∈ Finset.range (N + 1),
        (componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹ *
          (if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then
            AEActualBandData.saturatedSummand i x ω else 0) := by
      apply Finset.sum_congr rfl
      intro n _hn
      split_ifs <;> simp
    _ = (componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹ *
        (∑ n ∈ Finset.range (N + 1),
          if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then
            AEActualBandData.saturatedSummand i x ω else 0) := by
      rw [Finset.mul_sum]
    _ = _ := by
      rw [AEActualBandData.sum_range_dyadic_eq_summand D hfinite i x ω N hbound]

/-- Once every active band is covered, the normalized dyadic partial cylinder
is exactly the normalized complete cylinder. -/
theorem normalizedDyadicPartialCylinder_eq_complete (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment)
    (hex : AEActualBandData.CylinderExhausted D hfinite N s x ω) :
    normalizedDyadicPartialCylinder D hfinite N s x ω = normalizedCompleteCylinder s x ω := by
  classical
  unfold normalizedDyadicPartialCylinder normalizedCompleteCylinder
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  exact sum_range_dyadic_eq_normalizedSummand D hfinite i x ω N (hex i hi)

/-- Exact normalized-height reconstruction from the exhausted actual changing
partial sums; no residual external multiplicity factor remains. -/
theorem height_sub_eq_normalizedDyadicPartial_sub
    {D : StationaryModel} (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {ω : Environment} {seed u v : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (huv : Adjacent u v) (hu : EvenFace u)
    (hv : v ∈ complementComponent (normalizedHeight ω) seed)
    (N : ℕ)
    (hexv : AEActualBandData.CylinderExhausted D hfinite N
      (SaturatedActualPhase.componentSeeds hseed hC) v ω)
    (hexu : AEActualBandData.CylinderExhausted D hfinite N
      (SaturatedActualPhase.componentSeeds hseed hC) u ω) :
    ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
      (normalizedDyadicPartialCylinder D hfinite N
          (SaturatedActualPhase.componentSeeds hseed hC) v ω -
        normalizedDyadicPartialCylinder D hfinite N
          (SaturatedActualPhase.componentSeeds hseed hC) u ω) := by
  rw [normalizedDyadicPartialCylinder_eq_complete D hfinite N _ _ _ hexv,
    normalizedDyadicPartialCylinder_eq_complete D hfinite N _ _ _ hexu,
    ← height_sub_eq_normalizedCompleteCylinder_sub hseed hC huv hu hv]

/-- Every active finite component makes its complete normalized contribution
nonzero at the face certifying activity. -/
theorem normalizedCompleteCylinder_ne_zero_of_isActiveAt {D : StationaryModel}
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D OddFaceIndex)
    {seed x : Lattice} (hseed : OddFace seed) {ω : Environment}
    (hs : B.IsSeedSaturated) (hactive : B.IsActiveAt ⟨seed, hseed⟩ x ω) :
    ∃ hC : (complementComponent (normalizedHeight ω) seed).Finite,
      normalizedCompleteCylinder (SaturatedActualPhase.componentSeeds hseed hC) x ω ≠ 0 := by
  obtain ⟨hC, hp, _hl, _hu⟩ := hactive
  simp only [hs ⟨seed, hseed⟩] at hC hp
  refine ⟨hC, ?_⟩
  rw [normalizedCompleteCylinder_componentSeeds hseed hC]
  unfold AEActualBandData.saturatedSummand
  rw [componentPotentialOrZero_of_finite hC]
  rcases oddSpin_eq_or (normalizedHeight ω) seed with hs | hs <;> simp [hs, hp]

/-- The normalized band on the two literal checkerboard phases. -/
noncomputable def normalizedPhaseValue {D : StationaryModel}
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D OddFaceIndex)
    (σ : Phase) (x : Lattice) (ω : Environment) : ℝ :=
  AEActualBandData.normalizedValue B (x - phaseAnchor σ) (translate (phaseAnchor σ) ω)

@[simp] lemma normalizedPhaseValue_zero {D : StationaryModel}
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D OddFaceIndex)
    (x : Lattice) (ω : Environment) :
    normalizedPhaseValue B 0 x ω = AEActualBandData.normalizedValue B x ω := by
  simp [normalizedPhaseValue]

lemma normalizedPhaseValue_one {D : StationaryModel}
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D OddFaceIndex)
    (x : Lattice) (ω : Environment) :
    normalizedPhaseValue B 1 x ω = AEActualBandData.normalizedValue B
      (x - phaseOneAnchor) (translate phaseOneAnchor ω) := by
  simp [normalizedPhaseValue]

theorem measurable_normalizedPhaseValue {D : StationaryModel}
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D OddFaceIndex)
    (σ : Phase) (x : Lattice) :
    Measurable (fun ω => normalizedPhaseValue B σ x ω) :=
  (AEActualBandData.measurable_normalizedValue B (x - phaseAnchor σ)).comp
    (InfiniteVolume.measurable_translate (phaseAnchor σ))

theorem norm_normalizedPhaseValue_le {D : StationaryModel}
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D OddFaceIndex)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    ‖normalizedPhaseValue B σ x ω‖ ≤ B.sameScaleValueBound :=
  AEActualBandData.norm_normalizedValue_le_sameScaleValueBound B _ _

lemma oddFace_neg_of_odd {z : Lattice} (hz : OddFace z) : OddFace (-z) := by
  rcases hz with ⟨k, hk⟩
  exact ⟨-k - 1, by simp only [Prod.fst_neg, Prod.snd_neg]; omega⟩

lemma normalizedPhaseValue_translate_even {D : StationaryModel}
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (σ : Phase) {z : Lattice} (hz : EvenFace z)
    (x : Lattice) (ω : Environment) :
    normalizedPhaseValue B σ x (translate z ω) = normalizedPhaseValue B σ (x + z) ω := by
  let a := phaseAnchor σ
  have hcomm : translate a (translate z ω) = translate z (translate a ω) := by
    rw [translate_translate, translate_translate, add_comm]
  have hc := normalizedValue_translate_of_isSeedSaturated B hs z hz
    (x - a) (translate a ω)
  change AEActualBandData.normalizedValue B (x - a) (translate a (translate z ω)) =
    AEActualBandData.normalizedValue B (x + z - a) (translate a ω)
  calc
    AEActualBandData.normalizedValue B (x - a) (translate a (translate z ω)) =
        AEActualBandData.normalizedValue B (x - a) (translate z (translate a ω)) := by rw [hcomm]
    _ = AEActualBandData.normalizedValue B ((x - a) + z) (translate a ω) := hc
    _ = AEActualBandData.normalizedValue B (x + z - a) (translate a ω) := by
      rw [show (x - a) + z = x + z - a by abel]

/-- Full two-phase covariance follows directly from the even covariance and
parity of the two phase anchors. -/
theorem normalizedPhaseValue_translate_of_isSeedSaturated {D : StationaryModel}
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (σ : Phase) (z x : Lattice) (ω : Environment) :
    normalizedPhaseValue B (σ + phaseIncrement z) x (translate z ω) =
      normalizedPhaseValue B σ (x + z) ω := by
  rcases evenFace_or_oddFace z with hz | hz
  · rw [phaseIncrement_eq_zero_of_even hz, add_zero]
    exact normalizedPhaseValue_translate_even B hs σ hz x ω
  · rw [phaseIncrement_eq_one_of_odd hz]
    have he : OddFace phaseOneAnchor := oddFace_phaseOneAnchor
    have hne : OddFace (-phaseOneAnchor) := oddFace_neg_of_odd he
    have hodd0 : AEActualBandData.normalizedValue B
        (x - phaseOneAnchor) (translate phaseOneAnchor (translate z ω)) =
        AEActualBandData.normalizedValue B (x + z) ω := by
      have hw : EvenFace (phaseOneAnchor + z) := evenFace_add_of_odd_of_odd he hz
      have hc := normalizedValue_translate_of_isSeedSaturated B hs
        (phaseOneAnchor + z) hw (x - phaseOneAnchor) ω
      calc
        AEActualBandData.normalizedValue B (x - phaseOneAnchor)
            (translate phaseOneAnchor (translate z ω)) =
            AEActualBandData.normalizedValue B (x - phaseOneAnchor)
              (translate (phaseOneAnchor + z) ω) := by rw [translate_translate]
        _ = AEActualBandData.normalizedValue B
            ((x - phaseOneAnchor) + (phaseOneAnchor + z)) ω := hc
        _ = AEActualBandData.normalizedValue B (x + z) ω := by
          rw [show (x - phaseOneAnchor) + (phaseOneAnchor + z) = x + z by abel]
    have hodd1 : AEActualBandData.normalizedValue B x (translate z ω) =
        AEActualBandData.normalizedValue B (x + z - phaseOneAnchor)
          (translate phaseOneAnchor ω) := by
      have hw0 := evenFace_add_of_odd_of_odd hz hne
      have hw : EvenFace (z - phaseOneAnchor) := by
        simpa only [sub_eq_add_neg] using hw0
      have hcomm : translate z ω = translate (z - phaseOneAnchor)
          (translate phaseOneAnchor ω) := by
        rw [translate_translate, sub_add_cancel]
      calc
        AEActualBandData.normalizedValue B x (translate z ω) =
            AEActualBandData.normalizedValue B x
              (translate (z - phaseOneAnchor) (translate phaseOneAnchor ω)) := by rw [hcomm]
        _ = AEActualBandData.normalizedValue B (x + (z - phaseOneAnchor))
            (translate phaseOneAnchor ω) :=
          normalizedValue_translate_of_isSeedSaturated B hs (z - phaseOneAnchor) hw x _
        _ = AEActualBandData.normalizedValue B (x + z - phaseOneAnchor)
            (translate phaseOneAnchor ω) := by
          rw [show x + (z - phaseOneAnchor) = x + z - phaseOneAnchor by abel]
    rcases phase_anchor_eq_zero_or_one σ with rfl | rfl
    · simpa only [show (0 : Phase) + 1 = 1 by decide,
        normalizedPhaseValue_zero, normalizedPhaseValue_one] using hodd0
    · simpa only [show (1 : Phase) + 1 = 0 by decide,
        normalizedPhaseValue_zero, normalizedPhaseValue_one] using hodd1

/-- Package the one-copy actual band as a bounded covariant two-phase field. -/
noncomputable def toBoundedCovariantPhaseFaceField {D : StationaryModel}
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) : SaturatedActualPhase.BoundedCovariantPhaseFaceField where
  toFun σ ω x := normalizedPhaseValue B σ x ω
  measurable_toFun := measurable_normalizedPhaseValue B
  bound := B.sameScaleValueBound
  norm_le := fun σ ω x => norm_normalizedPhaseValue_le B σ x ω
  covariant σ z ω x := normalizedPhaseValue_translate_of_isSeedSaturated B hs σ z x ω

@[simp] theorem toBoundedCovariantPhaseFaceField_apply {D : StationaryModel}
    (B : _root_.SquareIce.ComponentBandBridge.AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (σ : Phase) (ω : Environment) (x : Lattice) :
    (toBoundedCovariantPhaseFaceField B hs).toFun σ ω x = normalizedPhaseValue B σ x ω := rfl

/-- The actual changing `n`-indexed family: its `n`-th member is the one-copy
normalized field on the literal dyadic band `(2^n/2, 2^n]`. -/
noncomputable def dyadicNormalizedPhaseField (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    SaturatedActualPhase.BoundedCovariantPhaseFaceField :=
  toBoundedCovariantPhaseFaceField
    (AEActualBandData.dyadicBand D hfinite n)
    (AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite)

end
end ComponentNormalized
end ComponentBandBridge
end SquareIce

namespace SquareIce.Analysis.CumulativePhysicalOrthogonality

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.ComponentBandBridge
open ComponentNormalized AugmentedCutoffSpectral

/-- One literal native normalized dyadic band in the augmented Hilbert space. -/
noncomputable def dyadicObservable (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) : H D :=
  fieldObservable D (dyadicNormalizedPhaseField D hfinite n)

end SquareIce.Analysis.CumulativePhysicalOrthogonality
