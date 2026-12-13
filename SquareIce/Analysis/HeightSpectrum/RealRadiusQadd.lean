import SquareIce.Analysis.HeightSpectrum.RealRadiusBandSecondMoment

/-! # Nonperiodic transverse energy at planar radii -/

open MeasureTheory

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.InfiniteVolume SquareIce.ComponentBandBridge
open PhaseAugmented
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open RealPlanarRadiusCutoff RealRadiusCutoffSpectral
open AugmentedCutoffSpectral O2FiniteSpectralDensity

noncomputable section

theorem exists_planar_spectrum {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I : Set ℝ} {M : ℕ} (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Set.Iic ((M : ℝ) + 1)) :
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧ (∀ t, ν {t} = 0) ∧
      HasCovariance D (planarObservable D I M hI) ν :=
  exists_spectrum S hfinite hI

/-- The transverse energy increment for the radii of the filled planar
components is the energy of the planar radius interval. -/
theorem planar_transverseEnergy_sub {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hL : L - 2 ≤ (M : ℝ) + 1) :
    let hR : R - 2 ≤ (M : ℝ) + 1 := (sub_le_sub_right hRL 2).trans hL
    let V₀ := planarObservable D (Set.Iic R) M
      (by rw [preimage_add_two_Iic]; exact Set.Iic_subset_Iic.mpr hR)
    let V₁ := planarObservable D (Set.Ioc R L) M
      (by rw [preimage_add_two_Ioc]; exact fun _ h => h.2.trans hL)
    let V₂ := planarObservable D (Set.Iic L) M
      (by rw [preimage_add_two_Iic]; exact Set.Iic_subset_Iic.mpr hL)
    transverseEnergy D V₂ - transverseEnergy D V₀ = transverseEnergy D V₁ ∧
      0 ≤ transverseEnergy D V₁ ∧ transverseEnergy D V₁ ≤ 4 * ‖V₁‖ ^ 2 := by
  dsimp only
  rw [planarObservable_Iic_eq D L M hL,
    planarObservable_Iic_eq D R M ((sub_le_sub_right hRL 2).trans hL),
    planarObservable_Ioc_eq D R L M hL]
  exact transverseEnergy_Iic_sub_Iic S hfinite (sub_le_sub_right hRL 2) hL

end
end SquareIce.Analysis.RealPlanarRadiusSpectral

/-! # Logarithmic transverse energy bound for real radius intervals -/

namespace SquareIce.Analysis.RealRadiusQadd

open SquareIce.InfiniteVolume SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.TorusLimit
open RealRadiusCutoffSpectral RealPlanarRadiusSpectral RealRadiusBandSecondMoment

noncomputable section

private lemma bandJ_le_log (R L : ℝ) (hR : 1 ≤ R) (hRL : R ≤ L) :
    (BandMoments.bandJ R L : ℝ) ≤
      3 * (1 + (Real.log 2)⁻¹) * (1 + Real.log (L / R)) := by
  have hpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hrat : 1 ≤ L / R := by rwa [le_div_iff₀ hpos, one_mul]
  have hlog : 0 ≤ Real.log (L / R) := Real.log_nonneg hrat
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hlog2.le
  have hlogb : Real.logb 2 (L / R) = (Real.log 2)⁻¹ * Real.log (L / R) := by
    rw [Real.logb, div_eq_mul_inv, mul_comm]
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ Real.logb 2 (L / R) by rw [hlogb]; positivity)
  rw [hlogb] at hceil
  rw [BandMoments.bandJ, Nat.cast_add, hlogb]
  norm_num at hceil ⊢
  nlinarith [mul_nonneg hinv hlog]

/-- The real dual-radius transverse energy satisfies the cutoff increment
identity and the logarithmic upper bound under a uniform dyadic second moment. -/
theorem exists_qadd_realRadius (D : StationaryModel)
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {K : ℝ} (hK : 0 < K) (hband : ∀ n x,
      (∫ ω, (ComponentNormalized.AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R L : ℝ}, 1 ≤ R → (hRL : R ≤ L) → ∀ {M : ℕ}
      (hL : L ≤ (M : ℝ) + 1),
      let V₀ := observable D (Set.Iic R) M (Set.Iic_subset_Iic.mpr (hRL.trans hL))
      let V₁ := observable D (Set.Ioc R L) M (fun _ h => h.2.trans hL)
      let V₂ := observable D (Set.Iic L) M (fun _ h => h.trans hL)
      transverseEnergy D V₂ - transverseEnergy D V₀ = transverseEnergy D V₁ ∧
        0 ≤ transverseEnergy D V₁ ∧ transverseEnergy D V₁ ≤ 4 * ‖V₁‖ ^ 2 ∧
        4 * ‖V₁‖ ^ 2 ≤ C * (1 + Real.log (L / R)) := by
  let C := 12 * K * (1 + (Real.log 2)⁻¹)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro R L hR hRL M hL
  dsimp only
  obtain ⟨hadd, hnonneg, hupper⟩ := transverseEnergy_Iic_sub_Iic S hfinite hRL hL
  refine ⟨hadd, hnonneg, hupper, ?_⟩
  have hn := norm_observable_Ioc_sq_le S hfinite hK.le hband hR hL
  calc
    _ ≤ (4 * K) * (BandMoments.bandJ R L : ℝ) := by linarith
    _ ≤ 4 * K * (3 * (1 + (Real.log 2)⁻¹) * (1 + Real.log (L / R))) :=
      mul_le_mul_of_nonneg_left (bandJ_le_log R L hR hRL) (by positivity)
    _ = _ := by dsimp [C]; ring

private lemma norm_Iic_one_sq_le_one (D : StationaryModel) (M : ℕ)
    (hM : Set.Iic (1 : ℝ) ⊆ Set.Iic ((M : ℝ) + 1)) :
    ‖observable D (Set.Iic (1 : ℝ)) M hM‖ ^ 2 ≤ 1 := by
  apply norm_observable_sq_le_of_integral_le D hM
  intro x
  have hzero : Set.Iic (1 : ℝ) ⊆ Set.Iic ((0 : ℕ) + 1 : ℝ) :=
    Set.Iic_subset_Iic.mpr (by norm_num)
  let F := phaseField (Set.Iic (1 : ℝ)) 0 hzero
  have hω (ω : Environment) : ‖value (Set.Iic (1 : ℝ)) 0 x ω‖ ≤ 1 := by
    have h := F.norm_le 0 ω x
    simpa [F, phaseField, phaseValue, phaseAnchor] using h
  calc
    _ ≤ ∫ _ω : Environment, (1 : ℝ) ∂D.π := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
      filter_upwards [] with ω
      rw [value_eq_of_bounds _ hM hzero]
      have h := pow_le_pow_left₀ (norm_nonneg _) (hω ω) 2
      simpa only [Real.norm_eq_abs, sq_abs, one_pow] using h
    _ = _ := by simp

/-- The cutoff increment and the logarithmic bound for the radii of the
filled planar components, including the endpoints with `2 ≤ R < 3`. -/
theorem exists_qadd_planarRadius (D : StationaryModel)
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {K : ℝ} (hK : 0 < K) (hband : ∀ n x,
      (∫ ω, (ComponentNormalized.AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R L : ℝ}, 2 ≤ R → (hRL : R ≤ L) → ∀ {M : ℕ}
      (hL : L - 2 ≤ (M : ℝ) + 1),
      let V₀ := planarObservable D (Set.Iic R) M (by
        rw [RealPlanarRadiusCutoff.preimage_add_two_Iic]
        exact Set.Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hL))
      let V₁ := planarObservable D (Set.Ioc R L) M (by
        rw [RealPlanarRadiusCutoff.preimage_add_two_Ioc]
        exact fun _ h => h.2.trans hL)
      let V₂ := planarObservable D (Set.Iic L) M (by
        rw [RealPlanarRadiusCutoff.preimage_add_two_Iic]
        exact Set.Iic_subset_Iic.mpr hL)
      transverseEnergy D V₂ - transverseEnergy D V₀ = transverseEnergy D V₁ ∧
        0 ≤ transverseEnergy D V₁ ∧ transverseEnergy D V₁ ≤ 4 * ‖V₁‖ ^ 2 ∧
        4 * ‖V₁‖ ^ 2 ≤ C * (1 + Real.log (L / R)) := by
  obtain ⟨B, hB, hdual⟩ := exists_qadd_realRadius D S hfinite hK hband
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨4 + B * (1 + Real.log 3), by positivity, ?_⟩
  intro R L hR hRL M hL
  dsimp only
  obtain ⟨heq, hnon, hle⟩ := planar_transverseEnergy_sub S hfinite hRL hL
  refine ⟨heq, hnon, hle, ?_⟩
  rw [planarObservable_Ioc_eq D R L M hL]
  let a := max 1 (R - 2)
  let b := max 1 (L - 2)
  let I := Set.Iic (1 : ℝ)
  let J := Set.Ioc a b
  have hab : a ≤ b := max_le_max le_rfl (sub_le_sub_right hRL 2)
  have ha : 1 ≤ a := le_max_left _ _
  have hM : 1 ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hb : b ≤ (M : ℝ) + 1 := max_le hM hL
  have hI : I ⊆ Set.Iic ((M : ℝ) + 1) := Set.Iic_subset_Iic.mpr hM
  have hJ : J ⊆ Set.Iic ((M : ℝ) + 1) := fun _ hv => hv.2.trans hb
  have hd : Disjoint I J := Set.disjoint_left.mpr fun _ hi hj =>
    (not_lt_of_ge (hi.trans ha)) hj.1
  have hcover : Set.Ioc (R - 2) (L - 2) ⊆ I ∪ J := by
    intro t ht
    by_cases h : t ≤ 1
    · exact Or.inl h
    · exact Or.inr ⟨max_lt (lt_of_not_ge h) ht.1, ht.2.trans (le_max_right _ _)⟩
  have hmono := norm_observable_sq_le_of_subset S hfinite
    (fun _ h => h.2.trans hL) (Set.union_subset hI hJ) hcover
  rw [norm_observable_union_sq S hfinite hI hJ (Set.union_subset hI hJ) hd] at hmono
  have hsmall := norm_Iic_one_sq_le_one D M hI
  have hbig := (hdual ha hab hb).2.2.2
  have hR0 : 0 < R := by linarith
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := hR0.trans_le hRL
  have hb0 : 0 < b := ha0.trans_le hab
  have hRa : R ≤ 3 * a := by
    dsimp [a]
    linarith [le_max_left 1 (R - 2), le_max_right 1 (R - 2)]
  have hbL : b ≤ L := max_le (by linarith) (by linarith)
  have hratio : b / a ≤ 3 * (L / R) := by
    calc
      _ ≤ L / a := div_le_div_of_nonneg_right hbL ha0.le
      _ = (3 * L) / (3 * a) := by field_simp
      _ ≤ (3 * L) / R :=
        div_le_div_of_nonneg_left (by positivity) hR0 hRa
      _ = _ := by ring
  have hlog := Real.log_le_log (div_pos hb0 ha0) hratio
  rw [Real.log_mul (by norm_num) (ne_of_gt (div_pos hL0 hR0))] at hlog
  have hl0 : 0 ≤ Real.log (L / R) :=
    Real.log_nonneg (by rwa [le_div_iff₀ hR0, one_mul])
  have haux : 1 + Real.log (b / a) ≤ (1 + Real.log 3) * (1 + Real.log (L / R)) := by
    nlinarith [mul_nonneg hlog3.le hl0]
  calc
    _ ≤ 4 + B * (1 + Real.log (b / a)) := by linarith
    _ ≤ 4 * (1 + Real.log (L / R)) + B * ((1 + Real.log 3) * (1 + Real.log (L / R))) :=
      add_le_add (by linarith) (mul_le_mul_of_nonneg_left haux hB.le)
    _ = _ := by ring

end
end SquareIce.Analysis.RealRadiusQadd
