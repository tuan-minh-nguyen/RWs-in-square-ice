import SquareIce.Analysis.RealRadiusQadd
import SquareIce.Analysis.RealRadiusCumulativeBridge
import SquareIce.Probability.PaperTransverseScaleBridge

/-!
# Comparison with the height variance at real planar radii

For a planar radius `r`, we compare the dual radius `r - 2` with the
dyadic cutoff used for the height second moment at the integer part of `r`.
Both radii lie between `r / 2` and `r` when `r ≥ 4`.
-/

open scoped ENNReal
open MeasureTheory

namespace SquareIce.Analysis.RealRadiusQheight

open SquareIce.InfiniteVolume SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.FullPlaneWalk.QuenchedJ1
open RealRadiusCutoffSpectral RealPlanarRadiusSpectral RealRadiusCumulativeBridge RealRadiusQadd
open RealPlanarRadiusCutoff
open O2FiniteSpectralDensity O2SpectralTraceLimit

noncomputable section

/-- The uniform comparison at dyadic cutoffs extends to every real planar
cutoff, using the uniform dyadic second moment bound. -/
theorem exists_qheight_planarRadius_of_dyadic (D : StationaryModel)
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {K : ℝ} (hK : 0 < K) (hband : ∀ n x,
      (∫ ω, (ComponentNormalized.AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) ≤ K)
    {A : ℝ} (hA : 0 ≤ A)
    (hbase : ∀ n : ℕ, 4 ≤ n → ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      HasCovariance D (CumulativeNonperiodicSpectral.cumulativeObservable D hfinite (Nat.log 2 n)) ν ∧
      |(∫ t, transverseSymbol t ∂ν) - manuscriptHeightEnergy D.π (n : ℝ)| ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4 ≤ r →
      ∃ ν : Measure Torus, IsFiniteMeasure ν ∧ ν {0} = 0 ∧
        HasCovariance D (planarObservable D (Set.Iic r) ⌈r⌉₊ (by
          rw [preimage_add_two_Iic]
          exact Set.Iic_subset_Iic.mpr (by linarith [Nat.le_ceil r]))) ν ∧
        |(∫ t, transverseSymbol t ∂ν) - manuscriptHeightEnergy D.π r| ≤ C := by
  obtain ⟨B, hB, hadd⟩ := exists_qadd_realRadius D S hfinite hK hband
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A + B * (1 + Real.log 2), by positivity, ?_⟩
  intro r hr
  let n := ⌊r⌋₊
  let N := Nat.log 2 n
  let R := (2 : ℝ) ^ N
  let M := ⌈r⌉₊
  have hr0 : 0 ≤ r := by linarith
  have hn : 4 ≤ n := (Nat.le_floor_iff hr0).2 (by exact_mod_cast hr)
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRn : R ≤ (n : ℝ) := by
    have h := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    change (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ)
    exact_mod_cast h
  have hRr : R ≤ r := hRn.trans (Nat.floor_le hr0)
  have hr2 : r ≤ 2 * R := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
    have hnext : (n + 1 : ℝ) ≤ ((2 : ℕ) ^ (N + 1) : ℕ) := by
      exact_mod_cast (Nat.succ_le_of_lt h)
    push_cast at hnext
    rw [pow_succ, mul_comm] at hnext
    exact (Nat.lt_floor_add_one r).le.trans hnext
  have hrM : r ≤ (M : ℝ) + 1 := (Nat.le_ceil r).trans (by linarith)
  let L := r - 2
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hLr : L ≤ r := by dsimp [L]; linarith
  have hLM : L ≤ (M : ℝ) + 1 := hLr.trans hrM
  let V := planarObservable D (Set.Iic r) M
    (by rw [preimage_add_two_Iic]; exact Set.Iic_subset_Iic.mpr hLM)
  let U := observable D (Set.Iic R) M (Set.Iic_subset_Iic.mpr (hRr.trans hrM))
  have hU : U = CumulativeNonperiodicSpectral.cumulativeObservable D hfinite N :=
    fieldObservable_Iic_two_pow_eq D hfinite (hRr.trans hrM)
  obtain ⟨ν, hν, hzero, hcov⟩ := exists_planar_spectrum S hfinite
    (I := Set.Iic r) (M := M)
    (by rw [preimage_add_two_Iic]; exact Set.Iic_subset_Iic.mpr hLM)
  obtain ⟨ν₀, hν₀, hc₀, hvar⟩ := hbase n hn
  let _ : IsFiniteMeasure ν := hν
  let _ : IsFiniteMeasure ν₀ := hν₀
  have hcovU : HasCovariance D U ν₀ := by
    rw [hU]
    exact hc₀
  have hfloor : manuscriptHeightEnergy D.π (n : ℝ) = manuscriptHeightEnergy D.π r := by
    unfold manuscriptHeightEnergy
    rw [Int.floor_natCast, Int.natCast_floor_eq_floor hr0]
  have hA' : |transverseEnergy D U - manuscriptHeightEnergy D.π r| ≤ A := by
    rw [transverseEnergy_eq_integral D U ν₀ hcovU, ← hfloor]
    exact hvar
  have hshort {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ (M : ℝ) + 1)
      (hba : b ≤ 2 * a) :
      let Ua := observable D (Set.Iic a) M (Set.Iic_subset_Iic.mpr (hab.trans hb))
      let Ub := observable D (Set.Iic b) M (Set.Iic_subset_Iic.mpr hb)
      |transverseEnergy D Ub - transverseEnergy D Ua| ≤ B * (1 + Real.log 2) := by
    dsimp only
    have hc := hadd ha hab hb
    dsimp only at hc
    have ha0 : 0 < a := by linarith
    have hlog := Real.log_le_log (div_pos (ha0.trans_le hab) ha0)
      ((div_le_iff₀ ha0).2 hba)
    rw [hc.1, abs_of_nonneg hc.2.1]
    exact (hc.2.2.1.trans hc.2.2.2).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hlog]) hB.le)
  have hbound : |transverseEnergy D V - transverseEnergy D U| ≤ B * (1 + Real.log 2) := by
    have hV : V = observable D (Set.Iic L) M (Set.Iic_subset_Iic.mpr hLM) :=
      planarObservable_Iic_eq D r M hLM
    rw [hV]
    by_cases hRL : R ≤ L
    · exact hshort hR hRL hLM (hLr.trans hr2)
    · rw [abs_sub_comm]
      have hrL : r ≤ 2 * L := by dsimp [L]; linarith
      exact hshort hL (le_of_not_ge hRL) (hRr.trans hrM) (hRr.trans hrL)
  refine ⟨ν, hν, hzero 0, hcov, ?_⟩
  rw [← transverseEnergy_eq_integral D V ν hcov]
  calc
    _ ≤ |transverseEnergy D V - transverseEnergy D U| +
        |transverseEnergy D U - manuscriptHeightEnergy D.π r| := abs_sub_le ..
    _ ≤ _ := by linarith

end
end SquareIce.Analysis.RealRadiusQheight
