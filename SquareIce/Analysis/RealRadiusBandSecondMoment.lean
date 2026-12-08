import SquareIce.Analysis.RealRadiusCutoffSpectral
import SquareIce.Components.BandMoments

/-! # Second moments of real radius intervals from dyadic band moments -/

open scoped BigOperators
open Classical MeasureTheory

namespace SquareIce.Analysis.RealRadiusBandSecondMoment

open SquareIce.InfiniteVolume SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open RealRadiusCutoffSpectral

noncomputable section

private lemma observable_congr (D : StationaryModel) {I J : Set ℝ} {M : ℕ}
    (he : I = J) (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) (hJ : J ⊆ Set.Iic ((M : ℝ) + 1)) :
    observable D I M hI = observable D J M hJ := by
  subst J
  rfl

private lemma bounded_biUnion {s : Finset ℕ} {I : ℕ → Set ℝ} {M : ℕ}
    (hI : ∀ i, I i ⊆ Set.Iic ((M : ℝ) + 1)) :
    (⋃ i ∈ s, I i) ⊆ Set.Iic ((M : ℝ) + 1) := by
  intro r hr
  obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp hr
  exact hI i hi

private lemma norm_observable_biUnion_sq {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (s : Finset ℕ) {I : ℕ → Set ℝ} {M : ℕ} (hI : ∀ i, I i ⊆ Set.Iic ((M : ℝ) + 1))
    (hd : ∀ {i j : ℕ}, i ≠ j → Disjoint (I i) (I j)) :
    ‖observable D (⋃ i ∈ s, I i) M (bounded_biUnion hI)‖ ^ 2 =
      ∑ i ∈ s, ‖observable D (I i) M (hI i)‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [norm_observable_sq_eq_integral]
    simp [value, RealRadiusCutoff.cylinder, ActiveAt]
  | @insert i s hi ih =>
    have hu : (⋃ j ∈ insert i s, I j) = I i ∪ (⋃ j ∈ s, I j) := by
      change (⋃ j ∈ ((insert i s : Finset ℕ) : Set ℕ), I j) = _
      rw [Finset.coe_insert, Set.biUnion_insert]
      rfl
    have hd' : Disjoint (I i) (⋃ j ∈ s, I j) := by
      refine Set.disjoint_left.mpr (fun r hir hr => ?_)
      obtain ⟨j, hj, hjr⟩ := Set.mem_iUnion₂.mp hr
      have hij : i ≠ j := by
        rintro rfl
        exact hi hj
      exact Set.disjoint_left.mp (hd hij) hir hjr
    have h := norm_observable_union_sq S hfinite (hI i) (bounded_biUnion (s := s) hI)
      (Set.union_subset (hI i) (bounded_biUnion (s := s) hI)) hd'
    rw [observable_congr D hu (bounded_biUnion hI)
      (Set.union_subset (hI i) (bounded_biUnion hI)), h, ih, Finset.sum_insert hi]

/-- A uniform dyadic second moment bounds the moment on a real interval by
the number of dyadic bands meeting the interval. -/
theorem norm_observable_Ioc_sq_le {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ n x, (∫ ω, (ComponentNormalized.AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) ≤ K)
    {R L : ℝ} (hR : 1 ≤ R) {M : ℕ} (hL : L ≤ (M : ℝ) + 1) :
    ‖observable D (Set.Ioc R L) M (fun _ h => h.2.trans hL)‖ ^ 2 ≤
      K * (BandMoments.bandJ R L : ℝ) := by
  let s := BandMoments.bandIndices R L
  let I (j : ℕ) := Set.Ioc R L ∩ Set.Ioc (dyadicScale (j + 1)) (2 * dyadicScale (j + 1))
  have hI : ∀ j, I j ⊆ Set.Iic ((M : ℝ) + 1) := fun _ _ h => h.1.2.trans hL
  have hd {i j : ℕ} (hij : i ≠ j) : Disjoint (I i) (I j) := by
    apply Set.disjoint_left.mpr
    intro r hi hj
    exact hij (Nat.succ.inj (mem_dyadicScale_unique hi.2 hj.2))
  have hu : (⋃ j ∈ s, I j) = Set.Ioc R L := by
    ext r
    constructor
    · intro hr
      obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp hr
      exact hj.1
    · intro hr
      obtain ⟨j, hs, hj⟩ := BandMoments.exists_mem_bandIndices hR hr
      refine Set.mem_iUnion₂.mpr ⟨j, hs, hr, ?_⟩
      change dyadicScale (j + 1) < r ∧ r ≤ 2 * dyadicScale (j + 1)
      rw [two_mul_dyadicScale, dyadicScale_succ]
      by_cases hj0 : j = 0
      · subst j
        simpa using ⟨hR.trans_lt hr.1, (BandMoments.mem_dyadicInterval_zero.mp hj).2⟩
      · exact (BandMoments.mem_dyadicInterval_of_ne_zero hj0).mp hj
  have hsum := norm_observable_biUnion_sq S hfinite s hI hd
  rw [observable_congr D hu (bounded_biUnion hI) (fun _ h => h.2.trans hL)] at hsum
  have hband (j : ℕ) : ‖observable D (I j) M (hI j)‖ ^ 2 ≤ K := by
    let t := 2 * dyadicScale (j + 1)
    let N := max M ⌈t⌉₊
    have htN : t ≤ (N : ℝ) + 1 := by
      have h := Nat.le_ceil t
      have hn : (⌈t⌉₊ : ℝ) ≤ N := by
        exact_mod_cast (le_max_right M ⌈t⌉₊)
      linarith
    let J := Set.Ioc (dyadicScale (j + 1)) t
    have hJN : J ⊆ Set.Iic ((N : ℝ) + 1) := fun _ h => h.2.trans htN
    have hIN : I j ⊆ Set.Iic ((N : ℝ) + 1) := fun _ h => hJN h.2
    have hmove : ‖observable D (I j) M (hI j)‖ ^ 2 =
        ‖observable D (I j) N hIN‖ ^ 2 := by
      simp only [norm_observable_sq_eq_integral]
      simp_rw [value_eq_of_bounds _ (hI j) hIN]
    rw [hmove]
    apply (norm_observable_sq_le_of_subset S hfinite hIN hJN (fun _ h => h.2)).trans
    apply norm_observable_sq_le_of_integral_le D hJN
    intro x
    simpa only [J, t, value_Ioc_dyadicScale_eq D hfinite (j + 1) N htN] using hK (j + 1) x
  rw [hsum]
  calc
    _ ≤ ∑ _ ∈ s, K := Finset.sum_le_sum (fun j _ => hband j)
    _ = K * (s.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK₀
      exact_mod_cast BandMoments.card_bandIndices_le_bandJ (R := R) (L := L) hR

end
end SquareIce.Analysis.RealRadiusBandSecondMoment
