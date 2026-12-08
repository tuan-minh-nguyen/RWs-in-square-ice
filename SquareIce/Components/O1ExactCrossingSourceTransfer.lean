import SquareIce.Components.ActualOrderedCrossingStatistics
import SquareIce.Components.ContinuousArmSourceProbability
import SquareIce.Components.ActualSameScaleCrossingBridge
import SquareIce.Analysis.O2NativeCelwideFixedRatioProbability

set_option warningAsError true

/-! Exact DKKLM Lemma 19.1 source prefactor one on each orientation.
Transfer both source signs, retaining the manuscript prefactor two and q. -/

open scoped ENNReal
open MeasureTheory Set Classical
namespace SquareIce.OrderedRectangleCrossings

open SquareIce Components InfiniteVolume TorusLimit
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability

noncomputable section

private lemma signedAgreementPath_unanchor {h : Lattice → ℤ} {a κ : ℤ}
    (he : Even a) {γ : List Lattice}
    (C : SignedAgreementPath (fun z => h z - a) κ γ) :
    SignedAgreementPath h (signPow (a/2)*κ) γ := by
  refine ⟨?_, ?_⟩
  · apply List.forall_iff_forall_mem.mpr
    intro z hz
    have hspin := (List.forall_iff_forall_mem.mp C.1 z hz).2
    rw [evenSpin_sub_even h a he] at hspin
    refine ⟨(List.forall_iff_forall_mem.mp C.1 z hz).1, ?_⟩
    rcases signPow_eq_or (a/2) with hs | hs
    · simpa [hs] using hspin
    · simp only [hs, neg_one_mul] at hspin ⊢
      omega
  · apply C.2.imp_of_mem_imp
    intro u v _ _ huv
    exact (agreementDiagonal_sub_even_iff he u v).mp huv

/-- Retain the entire ordered crossing family under reanchoring; only
its initial sign may change. -/
private theorem hasOrderedCrossings_unanchor {h : Lattice → ℤ} {a : ℤ} (he : Even a)
    {x : Lattice} {n m : ℕ} {d : Fin 4}
    (H : HasOrderedCrossings (fun z => h z - a) x n d 1 m) :
    HasOrderedCrossings h x n d (signPow (a/2)) m := by
  obtain ⟨z, hz, hpaths⟩ := H
  refine ⟨z, hz, fun i => ?_⟩
  obtain ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp⟩ := hpaths i
  have hp' := signedAgreementPath_unanchor he hp
  have hsign : signPow (a/2)*(if (i : ℕ)%2 = 0 then (1 : ℤ) else -1) =
      (if (i : ℕ)%2 = 0 then signPow (a/2) else -signPow (a/2)) := by
    split <;> ring
  rw [hsign] at hp'
  exact ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp'⟩

private theorem actualOrderedCrossingZ_threshold_of_unpinned
    {ω : Environment} {h : Lattice → ℤ}
    (hh : HeightRep ω h) (he : Even (h 0))
    {x : Lattice} {t : ℝ} {d : Fin 4} {m : ℕ}
    (hm : 2*m ≤ actualOrderedCrossingZ ω x t d) :
    HasOrderedCrossings h x (crossingN t) d 1 (2*m) ∨
      HasOrderedCrossings h x (crossingN t) d (-1) (2*m) := by
  have H := (le_actualOrderedCrossingZ_iff ω x t d m).mp hm
  rw [normalizedHeight_eq_sub_origin hh] at H
  have H' := hasOrderedCrossings_unanchor he H
  rcases signPow_eq_or (h 0/2) with hs | hs
  · exact Or.inl (by simpa [hs] using H')
  · exact Or.inr (by simpa [hs] using H')

/-- DKKLM Lemma 19.1 has prefactor one on the original unpinned
source. The two possible orientations cost exactly the manuscript
prefactor two, without decreasing the exponential rate. -/
theorem measure_actualOrderedCrossingZ_le_exact_source
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {π : Measure Environment} {arrows : Ω → Environment}
    (harrows : AEMeasurable arrows μ) (hπ : Measure.map arrows μ = π)
    (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    {q : ℝ} (hq : 0 < q) (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ)
    (hplus : μ {s | HasOrderedCrossings (height s) x (crossingN t) d 1 (2*m)} ≤
      ENNReal.ofReal (q^m))
    (hminus : μ {s | HasOrderedCrossings (height s) x (crossingN t) d (-1) (2*m)} ≤
      ENNReal.ofReal (q^m)) :
    π {ω | 2*m ≤ actualOrderedCrossingZ ω x t d} ≤
      ENNReal.ofReal (2*q^m) := by
  let A : Set Ω := arrows ⁻¹' {ω | 2*m ≤ actualOrderedCrossingZ ω x t d}
  let P : Set Ω := {s | HasOrderedCrossings (height s) x (crossingN t) d 1 (2*m)}
  let N : Set Ω := {s | HasOrderedCrossings (height s) x (crossingN t) d (-1) (2*m)}
  have hsub : ∀ᵐ s ∂μ, s ∈ A → s ∈ P ∪ N := by
    filter_upwards [hheight] with s hs hA
    exact actualOrderedCrossingZ_threshold_of_unpinned hs.1 hs.2 hA
  have hZ : MeasurableSet {ω | 2*m ≤ actualOrderedCrossingZ ω x t d} :=
    measurableSet_le measurable_const (measurable_actualOrderedCrossingZ_native x t d)
  rw [← hπ, Measure.map_apply_of_aemeasurable harrows hZ]
  change μ A ≤ _
  calc
    μ A ≤ μ (P ∪ N) := measure_mono_ae hsub
    _ ≤ μ P + μ N := measure_union_le _ _
    _ ≤ ENNReal.ofReal (q^m) + ENNReal.ofReal (q^m) := add_le_add hplus hminus
    _ = ENNReal.ofReal (2*q^m) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end
end SquareIce.OrderedRectangleCrossings


/-! # A common unpinned-source probability package at `c = 1`

The following structure records, separately from the native transfer proved
above, the two per-orientation DKKLM source bounds and the exact arrow/height
marginal.  It does not assert those source bounds.  In particular `arm_plus`
and `arm_minus` retain the real radii and the clipped continuous paths from
Theorem 19.7, rather than replacing them by rounded fixed-angle arms.
-/

namespace SquareIce.UnpinnedDKKLM

open SquareIce Components InfiniteVolume ComponentBandBridge TorusLimit
open SquareIce.OrderedRectangleCrossings

noncomputable section

/-- The source law and its cited `c = 1` probability inputs used by the native
transfer.  The two rectangle hypotheses are the full-plane specialization of
DKKLM Lemma 19.1 with the whole-space exterior event.  The two arm hypotheses
are the analogous specialization of Theorem 19.7.  The source-to-arrow law and
unpinned-height assertions are hypotheses as well; none is manufactured here. -/
structure SourceInput {Ω : Type*} [MeasurableSpace Ω]
    (D : StationaryModel) (μ : Measure Ω) (arrows : Ω → Environment)
    (height : Ω → Lattice → ℤ) where
  arrows_aemeasurable : AEMeasurable arrows μ
  map_arrows : Measure.map arrows μ = D.π
  heightRep_even : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0)
  beta : ℝ
  beta_pos : 0 < beta
  q : ℝ
  q_pos : 0 < q
  q_lt_one : q < 1
  rectangle_plus : ∀ (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ),
    32 ≤ t → μ {s | HasOrderedCrossings (height s) x (crossingN t) d 1 (2*m)} ≤
      ENNReal.ofReal (q^m)
  rectangle_minus : ∀ (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ),
    32 ≤ t → μ {s | HasOrderedCrossings (height s) x (crossingN t) d (-1) (2*m)} ≤
      ENNReal.ofReal (q^m)
  arm_plus : ∀ (x : ℝ × ℝ) (R r : ℝ) (m : ℕ),
    4 ≤ r → r ≤ R / 2 → ∀ hshift : r + 1 ≤ R - 1,
      μ {s | m ≤ continuousSignedK (height s) x r R hshift 1 (-1)} ≤
        ENNReal.ofReal (Real.rpow (r / R) (beta * (m : ℝ)^2))
  arm_minus : ∀ (x : ℝ × ℝ) (R r : ℝ) (m : ℕ),
    4 ≤ r → r ≤ R / 2 → ∀ hshift : r + 1 ≤ R - 1,
      μ {s | m ≤ continuousSignedK (height s) x r R hshift (-1) 1} ≤
        ENNReal.ofReal (Real.rpow (r / R) (beta * (m : ℝ)^2))

variable {Ω : Type*} [MeasurableSpace Ω]
variable {D : StationaryModel} {μ : Measure Ω}
variable {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}

/-- Construct the actual `c = 1` tail carrier from the common unpinned source.
On the valid parameter range its arm field is exactly the real-radius clipped
continuous `K`; outside that range it is zero by convention.  Its rectangle
field is definitionally the actual physical ordered counter. -/
noncomputable def toCrossingArmTails
    (S : SourceInput D μ arrows height) :
    CrossingArmTails Environment Lattice Lattice D.π where
  beta := S.beta
  beta_pos := S.beta_pos
  q := S.q
  q_pos := S.q_pos
  q_lt_one := S.q_lt_one
  K := fun ω v R r =>
    if h : r + 1 ≤ R - 1 then
      actualContinuousK ω ((v.1 : ℝ), (v.2 : ℝ)) r R h
    else 0
  Z := actualOrderedCrossingZ
  quadratic_arm_tail := by
    intro v R r m hr hrR
    have hshift : r + 1 ≤ R - 1 := by linarith
    simp only [dif_pos hshift]
    calc
      _ ≤ 2 * ENNReal.ofReal (Real.rpow (r / R) (S.beta * (m : ℝ)^2)) :=
        measure_actualContinuousK_quadratic_tail
          S.arrows_aemeasurable S.map_arrows height S.heightRep_even
          ((v.1 : ℝ), (v.2 : ℝ)) hshift m S.beta
          (S.arm_plus ((v.1 : ℝ), (v.2 : ℝ)) R r m hr hrR hshift)
          (S.arm_minus ((v.1 : ℝ), (v.2 : ℝ)) R r m hr hrR hshift)
      _ = ENNReal.ofReal (2 * Real.rpow (r / R) (S.beta * (m : ℝ)^2)) := by
        rw [← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rectangle_crossing_tail := by
    intro x t d m ht
    exact OrderedRectangleCrossings.measure_actualOrderedCrossingZ_le_exact_source
      S.arrows_aemeasurable S.map_arrows height S.heightRep_even
      S.q_pos x t d m (S.rectangle_plus x t d m ht) (S.rectangle_minus x t d m ht)

/-- On every valid source annulus, the packaged counter is literally the
real-radius continuous counter, with no rounding or fixed-angle substitution. -/
theorem toCrossingArmTails_K_valid
    (S : SourceInput D μ arrows height) (ω : Environment) (v : Lattice)
    {R r : ℝ} (hshift : r + 1 ≤ R - 1) :
    (toCrossingArmTails S).K ω v R r =
      actualContinuousK ω ((v.1 : ℝ), (v.2 : ℝ)) r R hshift := by
  simp [toCrossingArmTails, hshift]

/-- The packaged rectangle counter is exactly the native physical counter. -/
theorem toCrossingArmTails_Z
    (S : SourceInput D μ arrows height) (ω : Environment)
    (x : Lattice) (t : ℝ) (d : Fin 4) :
    (toCrossingArmTails S).Z ω x t d = actualOrderedCrossingZ ω x t d := rfl

/-- The rectangle tail transfers to arbitrary real positions and aspect
ratios at most 48. For widths below four, the number of starting vertices
is uniformly bounded. -/
theorem exists_realRectangle_crossing_tail_of_source
    (S : SourceInput D μ arrows height) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (d : Fin 4) (a b w ℓ : ℝ), 1 ≤ w → ℓ ≤ 48 * w →
      ∀ m : ℕ, D.π {ω | 2 * m ≤ realOrderedCrossingCount (normalizedHeight ω) d a b w ℓ} ≤
        ENNReal.ofReal (2 * q ^ m) := by
  let q := max S.q (255 / 256 : ℝ)
  have hq : 0 < q := S.q_pos.trans_le (le_max_left _ _)
  have hq' : q < 1 := max_lt S.q_lt_one (by norm_num)
  refine ⟨q, hq, hq', fun d a b w ℓ hw hℓ m => ?_⟩
  let n := ⌊w⌋₊
  have hw₀ : 0 ≤ w := by linarith
  by_cases hn : 4 ≤ n
  · let x := rectangleComparisonCenter d a b w
    let t : ℝ := 8 * n
    have ht : 32 ≤ t := by dsimp [t]; exact_mod_cast (show 32 ≤ 8 * n by omega)
    have htN : crossingN t = n := by simp [crossingN, t]
    have htail := (toCrossingArmTails S).rectangle_crossing_tail x t d m ht
    change D.π {ω | 2 * m ≤ actualOrderedCrossingZ ω x t d} ≤
      ENNReal.ofReal (2 * S.q ^ m) at htail
    refine ((measure_mono ?_).trans htail).trans (ENNReal.ofReal_le_ofReal ?_)
    · intro ω hω
      apply (le_actualOrderedCrossingZ_iff ω x t d m).mpr
      rw [htN]
      exact hasOrderedCrossings_of_realRectangle hw₀ hℓ
        ((le_realOrderedCrossingCount_iff _ _ hw₀ hℓ m).mp hω)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ S.q_pos.le (le_max_left _ _) _) (by norm_num)
  · by_cases hm : m ≤ 72
    · have hsmall : (1 : ℝ) ≤ 2 * (255 / 256 : ℝ) ^ 72 := by norm_num
      have hbase : (255 / 256 : ℝ) ^ 72 ≤ q ^ 72 :=
        pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _
      have hbound : (1 : ℝ) ≤ 2 * q ^ m := hsmall.trans
        (mul_le_mul_of_nonneg_left (hbase.trans (pow_le_pow_of_le_one hq.le hq'.le hm)) (by norm_num))
      calc
        _ ≤ D.π Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
        _ ≤ _ := by simpa using ENNReal.ofReal_le_ofReal hbound
    · have hempty : {ω : Environment |
          2 * m ≤ realOrderedCrossingCount (normalizedHeight ω) d a b w ℓ} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hω
        have hp := (le_realOrderedCrossingCount_iff _ _ hw₀ hℓ m).mp hω
        have hlength := (hasOrderedCrossings_of_realRectangle hw₀ hℓ hp).length_le
        change 2 * m ≤ 48 * n + 1 at hlength
        omega
      rw [hempty, measure_empty]
      exact zero_le

/-- The exact pair-count tail record used by the existing ordered-statistics
interface, now constructed directly from the common source. -/
noncomputable def orderedCrossingPairTail
    (S : SourceInput D μ arrows height)
    (x : Lattice) {t : ℝ} (ht : 32 ≤ t) (d : Fin 4) :
    NatExponentialTail Environment D.π :=
  OrderedRectangleCrossings.actualOrderedCrossingPairTail
    D (toCrossingArmTails S) (fun _ _ _ _ => rfl) x ht d

/-- Supply the common-source comparison to the existing physical same-scale
moment client.  The remaining premise is nested physical path geometry, not a
probability tail or a counter comparison.  No nonempty band or full-plane law
is asserted by this client. -/
theorem exists_uniform_sourceSameScaleCount_momentBound_of_ordered_paths
    (S : SourceInput D μ arrows height)
    (hpaths : ∀ (ω : Environment) (x : Lattice) (t : ℝ), 32 ≤ t →
      ∃ (d : Fin 4) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
        HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
          (sourceSameScaleCount (normalizedHeight ω) x t))
    (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (t : ℝ), 1 ≤ t →
      (∫ ω, (sourceSameScaleCount (normalizedHeight ω) x t : ℝ)^p ∂D.π) ≤ Cp := by
  let E := toCrossingArmTails S
  have hcross : ActualSameScaleCrossingInterface D E :=
    actualSameScaleCrossingInterface_of_ordered_paths D E
      (fun _ _ _ _ => rfl) hpaths
  exact TorusLimit.exists_uniform_sourceSameScaleCount_momentBound D E hcross p

end

end SquareIce.UnpinnedDKKLM
