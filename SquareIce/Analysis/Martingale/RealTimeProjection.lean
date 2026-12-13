import SquareIce.Analysis.Martingale.RealTimeFiltration

/-! # Projection from completed arrivals to the observed walk

We first test the stopped process on each possible number of completed
jumps. We then remove the unfinished jump by centring its correction
conditionally on the observed holding times and choices.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
open SquareIce.InfiniteVolume
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

namespace SquareIce.FullPlaneWalk

noncomputable section

variable {ω : Environment} {start : Lattice}

private lemma setIntegral_eq_of_realTimeStrata {s : ℝ≥0} {A : Set QuenchedSpace}
    (hA : MeasurableSet[realTimeWalkFiltration s] A)
    {f g : QuenchedSpace → ℝ} (hf : Integrable f (independentQuenchedLaw ω start))
    (hg : Integrable g (independentQuenchedLaw ω start))
    (he : ∀ (k : ℕ) (B : Set QuenchedSpace), MeasurableSet[realTimeStratumPast k] B →
      (∫ z in B ∩ quenchedStraddle s k, f z ∂independentQuenchedLaw ω start) =
        ∫ z in B ∩ quenchedStraddle s k, g z ∂independentQuenchedLaw ω start) :
    (∫ z in A, f z ∂independentQuenchedLaw ω start) =
      ∫ z in A, g z ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let H (k : ℕ) := A ∩ goodRealTimeStratum s k
  have hHm : ∀ k, NullMeasurableSet (H k) P := fun k =>
    (hA.1.inter (measurableSet_goodRealTimeStratum s k)).nullMeasurableSet
  have hd : Pairwise (Function.onFun (AEDisjoint P) H) := fun _ _ h =>
    ((pairwise_disjoint_goodRealTimeStratum s h).mono
      inter_subset_right inter_subset_right).aedisjoint
  have hu : (⋃ k, H k) =ᵐ[P] A := by
    simp only [H, ← Set.inter_iUnion]
    filter_upwards [ae_mem_iUnion_goodRealTimeStratum ω start s] with z hz
    exact propext (and_iff_left hz)
  rw [← Measure.restrict_congr_set hu, integral_iUnion_ae hHm hd hf.integrableOn,
    integral_iUnion_ae hHm hd hg.integrableOn]
  apply tsum_congr
  intro k
  obtain ⟨B, hB, hAB⟩ := hA.2 k
  have hb : H k =ᵐ[P] (B ∩ quenchedStraddle s k : Set QuenchedSpace) := by
    unfold H
    rw [hAB]
    filter_upwards [goodRealTimeStratum_ae_eq_straddle ω start s k] with z hz
    exact propext (and_congr_right fun _ => Iff.of_eq hz)
  rw [Measure.restrict_congr_set hb]
  exact he k B hB

private lemma setIntegral_eq_of_stratum_condExp {s : ℝ≥0} (hs : 0 < s)
    {A : Set QuenchedSpace} (hA : MeasurableSet[realTimeWalkFiltration s] A)
    {f g : QuenchedSpace → ℝ} (hf : Integrable f (independentQuenchedLaw ω start))
    (hg : Integrable g (independentQuenchedLaw ω start))
    (he : ∀ k : ℕ,
      let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
      Q[f - g | realTimeStratumPast k] =ᵐ[Q] 0) :
    (∫ z in A, f z ∂independentQuenchedLaw ω start) =
      ∫ z in A, g z ∂independentQuenchedLaw ω start := by
  apply setIntegral_eq_of_realTimeStrata hA hf hg
  intro k B hB
  let P := independentQuenchedLaw ω start
  let E := quenchedStraddle (s : ℝ) k
  let Q := P[|E]
  have hm := realTimeStratumPast_le k
  have hb := hm _ hB
  have hi : Integrable (f - g) Q := integrable_cond_of_integrable
    (quenchedStraddle_ne_zero ω start (NNReal.coe_pos.mpr hs) k) (hf.sub hg)
  have hz : (∫ z in B, (f - g) z ∂Q) = 0 := by
    rw [← setIntegral_condExp hm hi hB, integral_congr_ae (ae_restrict_of_ae (he k))]
    simp
  have h := setIntegral_eq_measureReal_mul_cond (P := P) E (B.indicator (f - g))
  rw [integral_indicator hb, integral_indicator hb, Measure.restrict_restrict hb, hz, smul_zero] at h
  simp only [Pi.sub_apply] at h
  rw [integral_sub hf.integrableOn hg.integrableOn] at h
  exact sub_eq_zero.mp h

private lemma setIntegral_firstArrival_eq {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set QuenchedSpace} (hA : MeasurableSet[realTimeWalkFiltration s] A)
    (f : ℕ → QuenchedSpace → ℝ)
    (hi : ∀ t : ℝ≥0, Integrable (stoppedValue f (firstArrivalAfter t))
      (independentQuenchedLaw ω start))
    (he : ∀ (t : ℝ≥0) (n : ℕ),
      let P := independentQuenchedLaw ω start
      let τ := firstArrivalAfter (t : ℝ)
      stoppedProcess f τ n =ᵐ[P] P[stoppedValue f τ | completedJumpFiltration n]) :
    (∫ z in A, stoppedValue f (firstArrivalAfter s) z ∂independentQuenchedLaw ω start) =
      ∫ z in A, stoppedValue f (firstArrivalAfter t) z ∂independentQuenchedLaw ω start := by
  apply setIntegral_eq_of_realTimeStrata hA (hi s) (hi t)
  intro k B hB
  let P := independentQuenchedLaw ω start
  let E := B ∩ quenchedStraddle (s : ℝ) k
  have hm : MeasurableSet[completedJumpFiltration (k + 1)] E :=
    (completedJumpFiltration.mono (Nat.le_succ k) _
      (realTimeStratumPast_le_completedJump k _ hB)).inter
        ((measurableSet_le (measurable_quenchedArrival (Nat.le_succ k)) measurable_const).inter
          (measurableSet_lt measurable_const (measurable_quenchedArrival (le_refl (k + 1)))))
  rw [← setIntegral_condExp (completedJumpFiltration.le (k + 1)) (hi t) hm]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (he t (k + 1)),
    ae_restrict_of_ae (ae_goodRateTwoGaps_quenched ω start),
    ae_restrict_mem (completedJumpFiltration.le _ _ hm)] with z hez hg hz
  have hσ := firstArrivalAfter_eq_of_quenchedStraddle z hg hz.2
  have ht : ((k + 1 : ℕ) : WithTop ℕ) ≤ firstArrivalAfter t z :=
    hσ ▸ firstArrivalAfter_mono (NNReal.coe_le_coe.mpr hst) z
  rw [← hez, stoppedProcess_eq_of_le (i := k + 1) ht, stoppedValue, hσ]
  rfl

/-- A real-time process whose difference from the stopped completed
martingale is conditionally centred on each count stratum. -/
theorem martingale_realTimeWalk_of_projection
    {X : ℝ≥0 → QuenchedSpace → ℝ} (f : ℕ → QuenchedSpace → ℝ)
    (hf : f 0 = 0) (hX : X 0 = 0)
    (ha : StronglyAdapted realTimeWalkFiltration X)
    (hi : ∀ t : ℝ≥0, Integrable (stoppedValue f (firstArrivalAfter t))
      (independentQuenchedLaw ω start))
    (he : ∀ (t : ℝ≥0) (n : ℕ),
      let P := independentQuenchedLaw ω start
      let τ := firstArrivalAfter (t : ℝ)
      stoppedProcess f τ n =ᵐ[P] P[stoppedValue f τ | completedJumpFiltration n])
    (hXi : ∀ t : ℝ≥0, 0 < t → Integrable (X t) (independentQuenchedLaw ω start))
    (hc : ∀ (t : ℝ≥0), 0 < t → ∀ k : ℕ,
      let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (t : ℝ) k]
      Q[stoppedValue f (firstArrivalAfter t) - X t | realTimeStratumPast k] =ᵐ[Q] 0) :
    Martingale X realTimeWalkFiltration (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  have hint (t) : Integrable (X t) P := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h | h
    · rw [← h, hX]
      exact integrable_zero _ _ _
    · exact hXi t h
  refine ⟨ha, fun s t hst => ?_⟩
  have htest (u : ℝ≥0) (A) (hA : MeasurableSet[realTimeWalkFiltration u] A) :
      (∫ z in A, stoppedValue f (firstArrivalAfter u) z ∂P) = ∫ z in A, X u z ∂P := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ u) with hu | hu
    · subst u
      obtain ⟨B, hB, hAB⟩ := hA.2 0
      have hb : A =ᵐ[P] B := by
        filter_upwards [ae_goodRateTwoGaps_quenched ω start] with z hg
        have hz : z ∈ goodRealTimeStratum 0 0 := by
          refine ⟨?_, hg⟩
          simpa [quenchedStraddle, SquareIce.PoissonRestart.straddleEvent,
            SquareIce.PoissonRestart.arrival, quenchedGap] using hg.positive 0
        apply propext
        change z ∈ A ↔ z ∈ B
        simpa [hz] using Set.ext_iff.mp hAB z
      rw [Measure.restrict_congr_set hb, ← setIntegral_condExp
        (completedJumpFiltration.le 0) (hi 0) (realTimeStratumPast_le_completedJump 0 _ hB)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (he 0 0)] with z hz
      rw [← hz, stoppedProcess_eq_of_le (i := 0) (show ((0 : ℕ) : WithTop ℕ) ≤
        firstArrivalAfter (0 : ℝ≥0) z from bot_le), hX]
      exact congrFun hf z
    · exact setIntegral_eq_of_stratum_condExp hu hA (hi u) (hint u) (hc u hu)
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (realTimeWalkFiltration.le s) (hint t)
  · exact fun _ _ _ => (hint s).integrableOn
  · intro A hA _
    rw [← htest s A hA, ← htest t A (realTimeWalkFiltration.mono hst _ hA)]
    exact setIntegral_firstArrival_eq hst hA f hi he
  · exact (ha s).aestronglyMeasurable

end

end SquareIce.FullPlaneWalk
