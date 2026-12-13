import SquareIce.Analysis.MassiveResponse.PhaseProjectionEnergy
import SquareIce.Analysis.HeightSpectrum.RealPlanarBandRegularization
import SquareIce.Components.Radius.RealRadiusCutoffCovariance

/-! # Lower bound for the transverse energy of planar radius bands -/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators InnerProductSpace InnerProduct ComplexConjugate

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open SquareIce.Components ComponentBandBridge
open ComponentBandBridge.RealRadiusCutoff ComponentBandBridge.RealPlanarRadiusCutoff
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open RealRadiusCutoffSpectral

noncomputable section

private lemma spaced_lInfinityDist_gt (M i j : ℕ) (hij : i ≠ j) :
    (M : ℝ) < lInfinityDist ((i * (M + 1) : ℕ), 0) ((j * (M + 1) : ℕ), 0) := by
  have hordered (i j : ℕ) (h : i < j) :
      (M : ℤ) < |((j * (M + 1) : ℕ) : ℤ) - ((i * (M + 1) : ℕ) : ℤ)| := by
    have hmul : (i + 1) * (M + 1) ≤ j * (M + 1) :=
      Nat.mul_le_mul_right (M + 1) h
    rw [Nat.add_mul, one_mul] at hmul
    have hh : ((i * (M + 1) : ℕ) : ℤ) + ((M + 1 : ℕ) : ℤ) ≤
        ((j * (M + 1) : ℕ) : ℤ) := by exact_mod_cast hmul
    rw [abs_of_nonneg (by omega)]
    omega
  unfold lInfinityDist
  apply (lt_max_iff).2
  left
  change (M : ℝ) < |((((i * (M + 1) : ℕ) : ℤ) - ((j * (M + 1) : ℕ) : ℤ) : ℤ) : ℝ)|
  rcases lt_or_gt_of_ne hij with h | h
  · have hh : (M : ℤ) < |((i * (M + 1) : ℕ) : ℤ) - ((j * (M + 1) : ℕ) : ℤ)| := by
      rw [abs_sub_comm]
      exact hordered i j h
    exact_mod_cast hh
  · exact_mod_cast (hordered j i h)

/-- The unaveraged planar band has transverse energy at least twice its
second moment minus two. The error uses the two unit bounds on the
nearest-neighbour increments of the height. -/
theorem transverseEnergy_planarObservable_lower {D : StationaryModel}
    (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I : Set ℝ} {M : ℕ} (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1)) :
    let u := planarObservable D I M hI
    2 * ‖u‖ ^ 2 - 2 ≤ transverseEnergy D u := by
  intro u
  have horth (i j : ℕ) (hij : i ≠ j) :
      ⟪phaseTranslate D ((i * (M + 1) : ℕ), 0) u,
        phaseTranslate D ((j * (M + 1) : ℕ), 0) u⟫_ℂ = 0 :=
    inner_translate_eq_zero_of_dist S hf hI (spaced_lInfinityDist_gt M i j hij)
  have h := transverseEnergy_lower_of_spaced_translates D u (M + 1) horth
  have hd (i : Fin 2) : ‖phaseDifference D (-step i) u‖ ≤ 1 := by
    change ‖translateLp D 2 (-step i) u - u‖ ≤ 1
    apply norm_translateLp_sub_planarObservable_le_one D hf hI
    fin_cases i
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hd₀ := pow_le_pow_left₀ (norm_nonneg _) (hd 0) 2
  have hd₁ := pow_le_pow_left₀ (norm_nonneg _) (hd 1) 2
  linarith only [h, hd₀, hd₁]

/-- Transfer a second-moment lower bound to an averaged planar band whose
distance from the unaveraged band is controlled in L². -/
theorem transverseEnergy_approx_planarObservable_lower {D : StationaryModel}
    (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I : Set ℝ} {M : ℕ} (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    (v : phaseH D) {ε b : ℝ} (hclose : ‖planarObservable D I M hI - v‖ ≤ ε)
    (hb : b ≤ ‖planarObservable D I M hI‖ ^ 2) :
    b - 1 - 8 * ε ^ 2 ≤ transverseEnergy D v := by
  have h := transverseEnergy_planarObservable_lower S hf hI
  have htransfer := (transverseEnergy_bounds_of_L2_approximation D
    (planarObservable D I M hI) v hclose).1
  linarith only [h, htransfer, hb]

/-- The averaged bands have zero covariance beyond three times the largest
radius, when the averaging sets lie within that radius of the origin. -/
theorem planarAverages_covariance_eq_zero_of_far {D : StationaryModel}
    (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (n m : ℕ) (K : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hK : ∀ j ∈ Finset.Ico n m, ∀ a ∈ K j, lInfinityDist a 0 ≤ (2 : ℝ) ^ m) :
    let v := ∑ j ∈ Finset.Ico n m, ∑ a ∈ K j, η j a • translateLp D 2 a (planarDyadicObservable D j)
    ∀ z : Lattice, 3 * (⌈(2 : ℝ) ^ m⌉₊ : ℝ) < lInfinityDist 0 z →
      ⟪v, translateLp D 2 z v⟫_ℂ = 0 := by
  classical
  dsimp only
  let M := ⌈(2 : ℝ) ^ m⌉₊
  let J (j : ℕ) := Ioc ((2 : ℝ) ^ j - 2) (2 ^ (j + 1) - 2)
  have hM {j : ℕ} (hj : j ∈ Finset.Ico n m) :
      (2 : ℝ) ^ (j + 1) - 2 ≤ (M : ℝ) + 1 := by
    have he : (2 : ℝ) ^ (j + 1) ≤ 2 ^ m :=
      pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hj).2
    dsimp only [M]
    linarith [Nat.le_ceil ((2 : ℝ) ^ m)]
  have hJ {j : ℕ} (hj : j ∈ Finset.Ico n m) : J j ⊆ Iic ((M : ℝ) + 1) :=
    fun _ ht => (mem_Ioc.mp ht).2.trans (hM hj)
  have hObs {j : ℕ} (hj : j ∈ Finset.Ico n m) :
      planarDyadicObservable D j = observable D (J j) M (hJ hj) := by
    have hceil : (2 : ℝ) ^ (j + 1) - 2 ≤ (⌈(2 : ℝ) ^ (j + 1)⌉₊ : ℝ) + 1 :=
      by linarith [Nat.le_ceil ((2 : ℝ) ^ (j + 1))]
    calc
      _ = observable D (J j) ⌈(2 : ℝ) ^ (j + 1)⌉₊
          (fun _ h => (mem_Ioc.mp h).2.trans hceil) := planarObservable_Ioc_eq D _ _ _ hceil
      _ = _ := observable_eq_of_bounds D _ _
  have hdisj {j k : ℕ} (hjk : j ≠ k) : Disjoint (J j) (J k) := by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact Ioc_disjoint_Ioc_of_le
        (sub_le_sub_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt) 2)
    · exact (Ioc_disjoint_Ioc_of_le
        (sub_le_sub_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hgt) 2)).symm
  intro z hz
  change 3 * (M : ℝ) < _ at hz
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_sum, map_smul, ← translateLp_add,
    sum_inner, inner_sum]
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro k hk
  apply Finset.sum_eq_zero
  intro b hb
  rw [inner_smul_left, inner_smul_right, hObs hj, hObs hk]
  by_cases he : j = k
  · subst k
    have hleft : dist (0 : Lattice) b ≤ (M : ℝ) := by
      rw [dist_comm, ← lInfinityDist_eq_dist]
      exact (hK j hk b hb).trans (Nat.le_ceil ((2 : ℝ) ^ m))
    have hright : dist (a + z) z ≤ (M : ℝ) := by
      rw [← lInfinityDist_eq_dist]
      simpa [lInfinityDist, Prod.fst_add, Prod.snd_add] using
        (hK j hj a ha).trans (Nat.le_ceil ((2 : ℝ) ^ m))
    have hfar : (M : ℝ) < lInfinityDist b (a + z) := by
      simp only [lInfinityDist_eq_dist] at hz ⊢
      linarith only [hz, hleft, hright, dist_triangle (0 : Lattice) b z,
        dist_triangle b (a + z) z]
    rw [inner_translate_eq_zero_of_dist S hf (hJ hj) hfar]
    simp
  · rw [inner_translate_eq_zero_of_disjoint S hf (hJ hk) (hJ hj) (hdisj he).symm b (a + z)]
    simp

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
