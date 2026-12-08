import SquareIce.Components.RealPlanarRadiusCutoff
import SquareIce.Components.CoherentBandMomentsAE
import SquareIce.Components.O1PhysicalCrossingInterface
import SquareIce.Components.O1UnpinnedContinuousNesting

/-!
# Moments for bands of the filled planar component radius

We relate the real-radius intervals of Proposition 3.9 to the existing
bands for the lattice radius, including the components at its smallest
possible value. We keep the dependence on the ratio of the two radii.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff

open InfiniteVolume PhaseAugmented Components ComponentNormalized TorusLimit
open ActualNormalizedArbitraryBandMoments
open CompatibleO1.CoherentConsumer O1O3CoherentBatch

noncomputable section

private def shiftedRadius (r : ℝ) : ℝ := max 1 (r - 2)

private lemma cylinder_congr_of_agree_on_radii {I J : Set ℝ}
    (hIJ : ∀ t : ℝ, 1 ≤ t → (t ∈ I ↔ t ∈ J))
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    RealRadiusCutoff.cylinder I s x ω = RealRadiusCutoff.cylinder J s x ω := by
  unfold RealRadiusCutoff.cylinder
  apply Finset.sum_congr rfl
  intro i _
  have hactive : RealRadiusCutoff.ActiveAt I i x ω ↔ RealRadiusCutoff.ActiveAt J i x ω := by
    constructor
    · rintro ⟨hC, hp, hr⟩
      exact ⟨hC, hp, (hIJ _ (one_le_dualRadius _ _ hC)).mp hr⟩
    · rintro ⟨hC, hp, hr⟩
      exact ⟨hC, hp, (hIJ _ (one_le_dualRadius _ _ hC)).mpr hr⟩
  rw [hactive]

private lemma normalizedBandBetween_eq_latticeRadiusValue
    (D : StationaryModel)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {r R : ℝ} (hr : 1 ≤ r) {M : ℕ} (hR : R ≤ (M : ℝ) + 1)
    (x : Lattice) (ω : Environment) :
    RealRadiusCutoff.value (Ioc r R) M x ω =
      normalizedBandBetween r R (intervalCylinder D hf r R x) x ω := by
  change RealRadiusCutoff.cylinder (Ioc r R) _ x ω =
    RealRadiusCutoff.cylinder (Ioc r R) _ x ω
  apply RealRadiusCutoff.cylinder_eq_of_active_subset
  · exact fun _ hi => RealRadiusCutoff.mem_candidates_of_active
      (fun _ ht => (mem_Ioc.mp ht).2.trans hR) hi
  · exact fun _ hi => mem_intervalCylinder_of_between D hf hr hi

private lemma mem_shifted_band_iff {r R t : ℝ} (ht : 1 ≤ t) :
    t ∈ Ioc (r - 2) (R - 2) ↔
      t ∈ Ioc (shiftedRadius r) (shiftedRadius R) ∪
        (if r < 3 ∧ 3 ≤ R then Iic 1 else ∅) := by
  rw [mem_union]
  rcases eq_or_lt_of_le ht with rfl | hgt
  · have hlow : ¬ shiftedRadius r < 1 := not_lt_of_ge (le_max_left _ _)
    have h₁ : r - 2 < 1 ↔ r < 3 := by constructor <;> intro h <;> linarith
    have h₂ : 1 ≤ R - 2 ↔ 3 ≤ R := by constructor <;> intro h <;> linarith
    simp only [mem_Ioc, hlow, false_and, false_or, h₁, h₂]
    split_ifs <;> simp_all
  · have hnot : t ∉ (if r < 3 ∧ 3 ≤ R then Iic (1 : ℝ) else ∅) := by
      split_ifs <;> simp [not_le_of_gt hgt]
    simp [shiftedRadius, hnot, mem_Ioc, hgt, not_le_of_gt hgt]

private theorem planarBand_eq_latticeMomentTerms
    (D : StationaryModel)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {r R : ℝ} {M : ℕ} (hR : shiftedRadius R ≤ (M : ℝ) + 1)
    (x : Lattice) (ω : Environment) :
    cylinder (Ioc r R) (RealRadiusCutoff.candidates M x) x ω =
      normalizedBandBetween (shiftedRadius r) (shiftedRadius R)
        (intervalCylinder D hf (shiftedRadius r) (shiftedRadius R) x) x ω +
      (if r < 3 ∧ 3 ≤ R then RealRadiusCutoff.value (Iic 1) 0 x ω else 0) := by
  let s := RealRadiusCutoff.candidates M x
  let I := Ioc (shiftedRadius r) (shiftedRadius R)
  let J := if r < 3 ∧ 3 ≤ R then Iic (1 : ℝ) else ∅
  have hIJ : Disjoint I J := by
    apply Set.disjoint_left.mpr
    intro t ht hj
    by_cases hc : r < 3 ∧ 3 ≤ R
    · have hlt := (le_max_left 1 (r - 2)).trans_lt (mem_Ioc.mp ht).1
      exact (not_le_of_gt hlt) (by simpa only [J, if_pos hc, mem_Iic] using hj)
    · simp [J, hc] at hj
  rw [cylinder_Ioc_eq_dual, cylinder_congr_of_agree_on_radii
    (fun t ht => mem_shifted_band_iff (r := r) (R := R) ht) s x ω,
    RealRadiusCutoff.cylinder_union I J hIJ s x ω]
  rw [show RealRadiusCutoff.cylinder I s x ω =
    normalizedBandBetween (shiftedRadius r) (shiftedRadius R)
        (intervalCylinder D hf (shiftedRadius r) (shiftedRadius R) x) x ω from
    normalizedBandBetween_eq_latticeRadiusValue D hf (le_max_left _ _) hR x ω]
  congr 1
  by_cases hc : r < 3 ∧ 3 ≤ R
  · rw [show J = Iic (1 : ℝ) by simp [J, hc], if_pos hc]
    change RealRadiusCutoff.value (Iic 1) M x ω = RealRadiusCutoff.value (Iic 1) 0 x ω
    exact RealRadiusCutoff.value_eq_of_bounds (Iic (1 : ℝ))
      (Iic_subset_Iic.mpr (le_add_of_nonneg_left (Nat.cast_nonneg M)))
      (Iic_subset_Iic.mpr (by norm_num : (1 : ℝ) ≤ (0 : ℕ) + 1)) x ω
  · simp [J, hc, RealRadiusCutoff.cylinder, RealRadiusCutoff.ActiveAt]

private theorem bandJ_shiftedRadius_le {r R : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R) :
    BandMoments.bandJ (shiftedRadius r) (shiftedRadius R) ≤ 2 * BandMoments.bandJ r R := by
  have hrpos : 0 < r := by linarith
  have hRpos := hrpos.trans_le hrR
  have hu : 1 ≤ shiftedRadius r := le_max_left _ _
  have hv : 1 ≤ shiftedRadius R := le_max_left _ _
  have hvR : shiftedRadius R ≤ R := max_le (hr.trans hrR) (by linarith)
  have hru : r / 4 ≤ shiftedRadius r := by
    by_cases hr4 : r ≤ 4
    · linarith
    · exact (show r / 4 ≤ r - 2 by linarith).trans (le_max_right _ _)
  have hq : shiftedRadius R / shiftedRadius r ≤ R / r * 4 := by
    calc
      _ ≤ R / (r / 4) :=
        div_le_div₀ (by positivity) hvR (by positivity) hru
      _ = _ := by ring
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (show 0 < shiftedRadius R / shiftedRadius r by positivity) hq
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hnon : 0 ≤ Real.logb 2 (R / r) :=
    Real.logb_nonneg (by norm_num) ((le_div_iff₀ hrpos).mpr (by simpa using hrR))
  rw [Real.logb_mul (by positivity) (by norm_num), h4] at hlog
  have hceil := Nat.ceil_mono hlog
  rw [Nat.ceil_add_ofNat hnon] at hceil
  unfold BandMoments.bandJ
  omega

/-- Every planar component has radius at least three. The cumulative field
therefore agrees with the interval field whose lower endpoint is one. -/
theorem cylinder_Iic_eq_cylinder_Ioc_one (R : ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) (ω : Environment) :
    cylinder (Iic R) s x ω = cylinder (Ioc 1 R) s x ω := by
  rw [cylinder_Iic_eq_dual, cylinder_Ioc_eq_dual]
  apply cylinder_congr_of_agree_on_radii
  intro t ht
  simp [mem_Iic, mem_Ioc, show 1 - 2 < t by linarith]

private theorem abs_add_pow_le_of_abs_right_le_one (a b : ℝ) (hb : |b| ≤ 1) (n : ℕ) :
    |a + b| ^ n ≤ 2 ^ n * (|a| ^ n + 1) := by
  have hmax : |a + b| ≤ 2 * max |a| 1 := by
    calc
      |a + b| ≤ |a| + |b| := abs_add_le _ _
      _ ≤ max |a| 1 + max |a| 1 := add_le_add (le_max_left _ _) (hb.trans (le_max_right _ _))
      _ = _ := by ring
  calc
    _ ≤ (2 * max |a| 1) ^ n := pow_le_pow_left₀ (abs_nonneg _) hmax _
    _ = 2 ^ n * max |a| 1 ^ n := mul_pow _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total |a| 1 with h | h
      · rw [max_eq_right h, one_pow]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        linarith

private theorem integral_planarBand_abs_pow_le
    (D : StationaryModel)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (p : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hband : ∀ r R : ℝ, 1 ≤ r → ∀ x : Lattice,
      (∫ ω, normalizedBandBetween r R (intervalCylinder D hf r R x) x ω ^ (2 * p) ∂D.π) ≤
        A * (BandMoments.bandJ r R : ℝ) ^ p)
    {r R : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R) (x : Lattice) :
    (∫ ω, |cylinder (Ioc r R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ (2 * p) ∂D.π) ≤
      (2 : ℝ) ^ (2 * p) * (A * 2 ^ p + 1) * (BandMoments.bandJ r R : ℝ) ^ p := by
  let u := shiftedRadius r
  let v := shiftedRadius R
  let Y := normalizedBandBetween u v (intervalCylinder D hf u v x) x
  let Z := fun ω =>
    if r < 3 ∧ 3 ≤ R then RealRadiusCutoff.value (Iic (1 : ℝ)) 0 x ω else 0
  have hv : v ≤ (⌈R⌉₊ : ℝ) + 1 := by
    apply max_le
    · linarith [Nat.le_ceil R, hr.trans hrR]
    · linarith [Nat.le_ceil R]
  have hZ (ω : Environment) : |Z ω| ≤ 1 := by
    dsimp only [Z]
    split_ifs
    · have hle := (RealRadiusCutoff.phaseField (Iic (1 : ℝ)) 0
        (Iic_subset_Iic.mpr (by norm_num))).norm_le 0 ω x
      simpa [RealRadiusCutoff.phaseField, RealRadiusCutoff.phaseValue, Real.norm_eq_abs] using hle
    · norm_num
  have hY : Integrable (fun ω => |Y ω| ^ (2 * p)) D.π := by
    simpa only [Y, BandMoments.abs_pow_two_mul] using
      integrable_normalizedBandBetween_pow_two_mul D u v (intervalCylinder D hf u v x) x p
  have hYm : (∫ ω, |Y ω| ^ (2 * p) ∂D.π) ≤
      A * (BandMoments.bandJ u v : ℝ) ^ p := by
    simpa only [Y, BandMoments.abs_pow_two_mul] using hband u v (le_max_left _ _) x
  have hJ : (BandMoments.bandJ u v : ℝ) ≤ 2 * (BandMoments.bandJ r R : ℝ) := by
    exact_mod_cast bandJ_shiftedRadius_le hr hrR
  have hJp : (BandMoments.bandJ u v : ℝ) ^ p ≤ 2 ^ p * (BandMoments.bandJ r R : ℝ) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hJ _
  have hJone : 1 ≤ (BandMoments.bandJ r R : ℝ) ^ p :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ BandMoments.bandJ r R by
      unfold BandMoments.bandJ
      omega))
  calc
    _ ≤ ∫ ω, (2 : ℝ) ^ (2 * p) * (|Y ω| ^ (2 * p) + 1) ∂D.π := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => by positivity))
        ((hY.add (integrable_const 1)).const_mul _)
      apply ae_of_all
      intro ω
      change |cylinder (Ioc r R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ (2 * p) ≤
        2 ^ (2 * p) * (|Y ω| ^ (2 * p) + 1)
      rw [planarBand_eq_latticeMomentTerms D hf hv x ω]
      exact abs_add_pow_le_of_abs_right_le_one (Y ω) (Z ω) (hZ ω) _
    _ = (2 : ℝ) ^ (2 * p) * ((∫ ω, |Y ω| ^ (2 * p) ∂D.π) + 1) := by
      rw [integral_const_mul, integral_add hY (integrable_const 1)]
      simp
    _ ≤ (2 : ℝ) ^ (2 * p) * (A * (BandMoments.bandJ u v : ℝ) ^ p + 1) := by gcongr
    _ ≤ (2 : ℝ) ^ (2 * p) *
        (A * (2 ^ p * (BandMoments.bandJ r R : ℝ) ^ p) +
          (BandMoments.bandJ r R : ℝ) ^ p) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hJp hA) hJone) (by positivity)
    _ = _ := by ring

private theorem bandJ_one_le_log {R : ℝ} (hR : 1 ≤ R) :
    (BandMoments.bandJ 1 R : ℝ) ≤ (3 + (Real.log 2)⁻¹) * (1 + Real.log (2 + R)) := by
  have hlog : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hRlog := Real.log_le_log (by linarith : 0 < R) (by linarith : R ≤ 2 + R)
  have hc := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hR)
  unfold BandMoments.bandJ
  rw [div_one]
  push_cast
  calc
    _ ≤ 3 + Real.log R / Real.log 2 := by
      simp only [Real.logb] at hc ⊢
      linarith
    _ ≤ 3 + Real.log (2 + R) / Real.log 2 :=
      add_le_add (le_refl _) (div_le_div_of_nonneg_right hRlog hlog2.le)
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      nlinarith [inv_pos.mpr hlog2]

/-- The exact planar-radius band and cumulative moment bounds of
Proposition 3.9, from the coherent component signs and the same-scale
crossing bound on the arrow law. -/
theorem exists_planarBand_and_cutoff_moment_bounds
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (r R : ℝ), 1 ≤ r → r ≤ R → ∀ x : Lattice,
        (∫ ω, |cylinder (Ioc r R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ (2 * p) ∂D.π) ≤
          C * (BandMoments.bandJ r R : ℝ) ^ p) ∧
      (∀ R : ℝ, 1 ≤ R → ∀ x : Lattice,
        (∫ ω, |cylinder (Iic R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ (2 * p) ∂D.π) ≤
          C * (1 + Real.log (2 + R)) ^ p) := by
  obtain ⟨Cₛ, hCₛ, hsource⟩ :=
    O1AECount.exists_uniform_sourceDyadicEnergy_momentBound D E hcross p
  let A := (ComponentSigns.oddDF p : ℝ) * Cₛ
  let B := (2 : ℝ) ^ (2 * p) * (A * 2 ^ p + 1)
  let K := 3 + (Real.log 2)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 1 ≤ K := by
    dsimp [K]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith [inv_pos.mpr hlog2]
  have hbound {r R : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R) (x : Lattice) :
      (∫ ω, |cylinder (Ioc r R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ (2 * p) ∂D.π) ≤
        B * (BandMoments.bandJ r R : ℝ) ^ p :=
    integral_planarBand_abs_pow_le D hf p hA (fun u v hu y =>
      (integral_normalizedBandBetween_le_of_source_bound_coherent_ae
        D E hcross S hf (R := u) (L := v) hu hp y Cₛ hCₛ.le hsource).2) hr hrR x
  refine ⟨B * K ^ p, mul_pos hB (pow_pos (by linarith) _), ?_, ?_⟩
  · intro r R hr hrR x
    refine (hbound hr hrR x).trans ?_
    have hBK := mul_le_mul_of_nonneg_left (one_le_pow₀ hK (n := p)) hB.le
    rw [mul_one] at hBK
    exact mul_le_mul_of_nonneg_right hBK (by positivity)
  · intro R hR x
    simp_rw [cylinder_Iic_eq_cylinder_Ioc_one]
    refine (hbound (le_refl (1 : ℝ)) hR x).trans ?_
    calc
      _ ≤ B * (K * (1 + Real.log (2 + R))) ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (bandJ_one_le_log hR) _) hB.le
      _ = _ := by rw [mul_pow]; dsimp only [B]; ring

/-- We use the continuous source on the same stationary law to obtain
the planar-radius bounds, with the corresponding finite components and
coherent signs. -/
theorem exists_planarBand_and_cutoff_moment_bounds_of_source
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height) (hS : CoherentE3Input D)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (r R : ℝ), 1 ≤ r → r ≤ R → ∀ x : Lattice,
        (∫ ω, |cylinder (Ioc r R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ (2 * p) ∂D.π) ≤
          C * (BandMoments.bandJ r R : ℝ) ^ p) ∧
      (∀ R : ℝ, 1 ≤ R → ∀ x : Lattice,
        (∫ ω, |cylinder (Iic R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ (2 * p) ∂D.π) ≤
          C * (1 + Real.log (2 + R)) ^ p) := by
  let E := UnpinnedDKKLM.toCrossingArmTails S
  let hf := actualOddFiniteField D E (UnpinnedDKKLM.actualRadiusCircuitInterface_of_source S)
  exact exists_planarBand_and_cutoff_moment_bounds D E
    (O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface S hf) hS hf p hp

end
end SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
