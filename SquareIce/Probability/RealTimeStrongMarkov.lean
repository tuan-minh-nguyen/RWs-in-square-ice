import SquareIce.Probability.CanonicalNaturalFiltration
import SquareIce.Probability.CompletedArrivalOptionalStopping

/-!
# Fixed-real-time renewal of the immediate residual/choice pair

On the positive-count straddle `a+1`, the actual past consists of all gaps
through `a` and all outgoing choices through `a`.  The next experiment is the
residual clock overshoot together with choice `a+1`.  We identify its regular
conditional law given that past: it is the product of the rate-two exponential
law and the original history-dependent `nextChoiceKernel`.

This is a genuine fixed-real-time Markov slice.  The straddling gap is not
incorrectly treated as an unconditioned exponential: only its overshoot has
the residual exponential law.  No independence of the entire future skeleton
from its past is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.RealTimeStrongMarkov

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.PoissonRestart
open SquareIce.FixedTimePoisson

/-- The completed clock/choice past before jump `a+1`.  Its gap type is
literally `range (a+1)`, while the trajectory kernel uses `Iic a` for choices. -/
def realTimePast (a : ℕ) (z : RateTwoClockSpace × (ℕ → Choice)) :
    (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice) :=
  (gapPrefix quenchedGap (a + 1) z, frestrictLe a z.2)

/-- The immediate next experiment at real time: residual overshoot and the
outgoing choice at the straddling arrival. -/
def realTimeNext (s : ℝ) (a : ℕ) (z : RateTwoClockSpace × (ℕ → Choice)) :
    ℝ × Choice :=
  (quenchedOvershoot s (a + 1) z, z.2 (a + 1))

/-- The conditional residual/choice kernel.  Only the clock factor is constant;
choices retain their full original dependence on the skeleton history. -/
noncomputable def realTimeNextKernel (ω : Environment) (start : Lattice) (a : ℕ) :
    Kernel ((↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)) (ℝ × Choice) :=
  (Kernel.const _ (expMeasure (2 : ℝ))) ×ₖ
    (nextChoiceKernel ω start a).prodMkLeft ((↥(Finset.range (a + 1)) → ℝ))

instance realTimeNextKernel_isMarkov (ω : Environment) (start : Lattice) (a : ℕ) :
    IsMarkovKernel (realTimeNextKernel ω start a) := by
  unfold realTimeNextKernel
  infer_instance

lemma measurable_realTimePast (a : ℕ) : Measurable (realTimePast a) := by
  exact (measurable_gapPrefix measurable_quenchedGap (a + 1)).prodMk
    ((measurable_frestrictLe a).comp measurable_snd)

lemma measurable_realTimeNext (s : ℝ) (a : ℕ) : Measurable (realTimeNext s a) := by
  exact (measurable_quenchedOvershoot s (a + 1)).prodMk
    ((measurable_pi_apply (a + 1)).comp measurable_snd)

/-- Conditional joint clock law on the straddle: the full strict gap prefix
and the residual overshoot are independent, with rate-two residual law. -/
lemma map_gapPrefix_overshoot_cond_straddle {s : ℝ} (hs : 0 < s) (a : ℕ) :
    (rateTwoGapLaw[|straddleEvent canonicalGap s (a + 1)]).map
      (fun g ↦ (gapPrefix canonicalGap (a + 1) g, overshoot canonicalGap s (a + 1) g)) =
    ((rateTwoGapLaw[|straddleEvent canonicalGap s (a + 1)]).map
      (gapPrefix canonicalGap (a + 1))) ⊗ₘ
        Kernel.const ((↥(Finset.range (a + 1)) → ℝ)) (expMeasure (2 : ℝ)) := by
  have hTm : ∀ i, Measurable (canonicalGap i) := fun i ↦ measurable_pi_apply i
  have hi := indepFun_rateTwo_gapPrefix_overshoot_cond_straddle
    (T := canonicalGap) hs hTm hasLaw_rateTwoGap iIndepFun_rateTwoGap (a + 1)
  rw [hi.map_prod_eq_prod_map_map (measurable_gapPrefix hTm (a + 1)).aemeasurable
    (measurable_overshoot hTm s (a + 1)).aemeasurable]
  rw [(hasLaw_overshoot_cond_straddle (T := canonicalGap) (by norm_num) hs hTm
    hasLaw_rateTwoGap iIndepFun_rateTwoGap (a + 1)).map_eq, Measure.compProd_const]

/-- **Fixed-real-time residual/choice Markov kernel on a positive-count
straddle.**  Conditioning retains the actual clock and choice prefixes. -/
theorem condDistrib_realTimeNext_succ (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (a : ℕ) :
    condDistrib (realTimeNext s a) (realTimePast a)
        ((independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)]) =ᵐ[
      ((independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)]).map
        (realTimePast a)] realTimeNextKernel ω start a := by
  apply condDistrib_ae_eq_of_measure_eq_compProd (realTimePast a)
    (measurable_realTimeNext s a).aemeasurable
  rw [cond_independentQuenched_straddle]
  let P := rateTwoGapLaw[|straddleEvent canonicalGap s (a + 1)]
  let ν := skeletonLaw ω start
  have hpast : (P.prod ν).map (realTimePast a) =
      (P.map (gapPrefix canonicalGap (a + 1))).prod (ν.map (frestrictLe a)) := by
    exact (Measure.map_prod_map P ν
      (measurable_gapPrefix (fun i ↦ measurable_pi_apply i) (a + 1))
      (measurable_frestrictLe a)).symm
  have hclock := map_gapPrefix_overshoot_cond_straddle (s := s) hs a
  have hskel : ν.map (frestrictLe a) ⊗ₘ nextChoiceKernel ω start a =
      ν.map (fun C ↦ (frestrictLe a C, C (a + 1))) := by
    unfold ν skeletonLaw
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  change (P.prod ν).map (fun x ↦ (realTimePast a x, realTimeNext s a x)) =
    (P.prod ν).map (realTimePast a) ⊗ₘ realTimeNextKernel ω start a
  rw [hpast]
  unfold realTimeNextKernel
  rw [compProd_prod_kernel_eq_map_rearrange]
  rw [← hclock, hskel]
  have hclockm : Measurable (fun g : RateTwoClockSpace ↦
      (gapPrefix canonicalGap (a + 1) g, overshoot canonicalGap s (a + 1) g)) :=
    (measurable_gapPrefix (fun i ↦ measurable_pi_apply i) (a + 1)).prodMk
      (measurable_overshoot (fun i ↦ measurable_pi_apply i) s (a + 1))
  have hskelm : Measurable (fun C : ℕ → Choice ↦ (frestrictLe a C, C (a + 1))) :=
    (measurable_frestrictLe a).prodMk (measurable_pi_apply (a + 1))
  rw [Measure.map_prod_map P ν hclockm hskelm]
  rw [Measure.map_map (prodProdProdCommMeasurable _ _ _ _).symm.measurable
    (hclockm.prodMap hskelm)]
  unfold realTimeNext realTimePast
  congr 1


/-- The unfinished correction as a function of the real-time past and the
residual/choice experiment. -/
def realTimeNextCorrection (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ}
    (q : ((↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) ×
      (ℝ × Choice)) : ℂ :=
  -nextCorrectedIncrement i F ω start q.1.2 q.2.2 -
    rateTwoCenteredValue q.2.1 *
      continuousCorrectedDrift i F ω start (prefixChoices q.1.2) (a + 1)

lemma stronglyMeasurable_realTimeNextCorrection (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ} :
    StronglyMeasurable (realTimeNextCorrection i F ω start (a := a)) := by
  apply StronglyMeasurable.sub
  · exact ((measurable_of_countable (fun q : ((j : ↥(Finset.Iic a)) → Choice) × Choice ↦
      nextCorrectedIncrement i F ω start q.1 q.2)).comp
        (by fun_prop : Measurable (fun q :
          ((↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) ×
            (ℝ × Choice) ↦ (q.1.2, q.2.2)))).stronglyMeasurable.neg
  · apply StronglyMeasurable.mul
    · exact (Complex.measurable_ofReal.comp
        (measurable_const.sub measurable_snd.fst)).stronglyMeasurable
    · exact ((measurable_of_countable (fun h : (j : ↥(Finset.Iic a)) → Choice ↦
        continuousCorrectedDrift i F ω start (prefixChoices h) (a + 1))).comp
          (by fun_prop : Measurable (fun q :
            ((↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) ×
              (ℝ × Choice) ↦ q.1.2))).stronglyMeasurable

/-- The functional representation is literally the original unfinished-jump
correction on the corresponding real-time straddle. -/
lemma realTimeNextCorrection_apply (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {s : ℝ} {a : ℕ}
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    realTimeNextCorrection i F ω start (realTimePast a z, realTimeNext s a z) =
      unfinishedStraddleCorrection i F ω start s (a + 1) z := by
  have hw : walkState start (prefixChoices (frestrictLe a z.2)) (a + 1) =
      walkState start z.2 (a + 1) := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    simp [prefixChoices, frestrictLe_apply, Nat.lt_succ_iff.mp hj]
  unfold realTimeNextCorrection realTimePast realTimeNext unfinishedStraddleCorrection
  rw [nextCorrectedIncrement_eq_correctedSkeletonInnovation]
  simp only [continuousCorrectedDrift, environmentSeen, hw]

/-- Exact conditional mean against the residual/choice kernel.  The proof uses
both genuine centring identities: the history-dependent outgoing jump and the
rate-two residual holding time. -/
lemma integral_realTimeNextCorrection (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ}
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) :
    (∫ y, realTimeNextCorrection i F ω start (p, y)
      ∂realTimeNextKernel ω start a p) = 0 := by
  let dummy : ((j : ↥(Finset.Iic a)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice) :=
    (fun _ ↦ 0, p.2)
  have hK : realTimeNextKernel ω start a p =
      (expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2) := by
    rw [realTimeNextKernel, Kernel.prod_apply]
    rfl
  have hKdummy : completedJumpNextKernel ω start a dummy =
      (expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2) := by
    rw [completedJumpNextKernel, Kernel.prod_apply]
    rfl
  rw [hK, ← hKdummy]
  have hfun : (fun y ↦ realTimeNextCorrection i F ω start (p, y)) =
      (fun y ↦ -completedJumpNextInnovation i F ω start (dummy, y)) := by
    funext y
    unfold realTimeNextCorrection completedJumpNextInnovation
    dsimp [dummy]
    ring
  rw [hfun, integral_neg, integral_completedJumpNextInnovation, neg_zero]

/-- **Conditional fixed-time centre cancellation given the actual past.**  On
the `a+1` straddle, the unfinished correction has conditional mean zero given
all gaps and choices through `a`; this is stronger than its previously proved
unconditional mean zero on that straddle. -/
theorem condExp_unfinishedStraddleCorrection_succ
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (a : ℕ) :
    ((independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)])[
      unfinishedStraddleCorrection i F ω start s (a + 1) |
        MeasurableSpace.comap (realTimePast a) inferInstance] =ᵐ[
      (independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)]] 0 := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)]
  let X := realTimePast a
  let Y := realTimeNext s a
  let H := realTimeNextCorrection i F ω start (a := a)
  have hfun : unfinishedStraddleCorrection i F ω start s (a + 1) =
      (fun z ↦ H (X z, Y z)) := by
    funext z
    exact (realTimeNextCorrection_apply i F ω start z).symm
  have hfi : Integrable (fun z ↦ H (X z, Y z)) Q := by
    rw [← hfun]
    exact integrable_unfinishedStraddleCorrection_cond i F ω start hs (a + 1)
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := Q) (X := X) (Y := Y) (f := H)
    (measurable_realTimePast a) (measurable_realTimeNext s a).aemeasurable
    (stronglyMeasurable_realTimeNextCorrection i F ω start) hfi
  have hdist : condDistrib Y X Q =ᵐ[Q.map X] realTimeNextKernel ω start a :=
    condDistrib_realTimeNext_succ ω start hs a
  have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) =
      realTimeNextKernel ω start a (X z) :=
    ae_of_ae_map (measurable_realTimePast a).aemeasurable hdist
  rw [hfun]
  change Q[fun z ↦ H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[Q] 0
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_realTimeNextCorrection i F ω start (X z)


/-- The initial real-time experiment on straddle zero: residual first gap and
initial outgoing choice. -/
def initialRealTimeNext (s : ℝ) (z : RateTwoClockSpace × (ℕ → Choice)) : ℝ × Choice :=
  (quenchedOvershoot s 0 z, z.2 0)

lemma measurable_initialRealTimeNext (s : ℝ) : Measurable (initialRealTimeNext s) :=
  (measurable_quenchedOvershoot s 0).prodMk ((measurable_pi_apply 0).comp measurable_snd)

/-- **Initial-straddle residual/choice law.**  Before any completed jump there
is no skeleton history; the residual first gap and the actual initial outgoing
choice are independent with their two original laws. -/
theorem hasLaw_initialRealTimeNext_zero (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) :
    HasLaw (initialRealTimeNext s)
      ((expMeasure (2 : ℝ)).prod (choicePMF ω start).toMeasure)
      ((independentQuenchedLaw ω start)[|quenchedStraddle s 0]) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s 0]
  have hR : HasLaw (quenchedOvershoot s 0) (expMeasure (2 : ℝ)) Q :=
    hasLaw_quenchedOvershoot_cond_straddle ω start hs 0
  have hC : HasLaw (fun z : RateTwoClockSpace × (ℕ → Choice) ↦ z.2)
      (skeletonLaw ω start) Q := hasLaw_skeleton_cond_quenchedStraddle ω start hs 0
  have hC0base : HasLaw (fun C : ℕ → Choice ↦ C 0) (choicePMF ω start).toMeasure
      (skeletonLaw ω start) :=
    ⟨(measurable_pi_apply 0).aemeasurable, skeletonLaw_map_zero ω start⟩
  have hC0 : HasLaw (fun z : RateTwoClockSpace × (ℕ → Choice) ↦ z.2 0)
      (choicePMF ω start).toMeasure Q := hC0base.fun_comp hC
  have hi : IndepFun (quenchedOvershoot s 0)
      (fun z : RateTwoClockSpace × (ℕ → Choice) ↦ z.2 0) Q := by
    have h := (indepFun_skeleton_quenchedOvershoot_cond_straddle ω start hs 0).symm.comp
      measurable_id (measurable_pi_apply 0 : Measurable (fun C : ℕ → Choice ↦ C 0))
    simpa only [Function.comp_def, id_eq] using h
  exact hi.hasLaw_prod hR hC0

/-- The empty-past version of conditional centre cancellation. -/
theorem condExp_unfinishedStraddleCorrection_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) :
    ((independentQuenchedLaw ω start)[|quenchedStraddle s 0])[
      unfinishedStraddleCorrection i F ω start s 0 | ⊥] =ᵐ[
      (independentQuenchedLaw ω start)[|quenchedStraddle s 0]] 0 := by
  let _ : IsProbabilityMeasure
      ((independentQuenchedLaw ω start)[|quenchedStraddle s 0]) :=
    ProbabilityTheory.cond_isProbabilityMeasure (quenchedStraddle_ne_zero ω start hs 0)
  rw [condExp_bot, integral_unfinishedStraddleCorrection_cond i F ω start hs 0]
  exact EventuallyEq.rfl

end

end SquareIce.FullPlaneWalk.RealTimeStrongMarkov
