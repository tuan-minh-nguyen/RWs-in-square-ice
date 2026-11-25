import SquareIce.Probability.RealTimeWalkerSecondMoment

/-!
# Two-successor raw walker innovation cross-moment on a real-time stratum

On a positive real-time straddle, the raw completed-jump innovation at `a+2`
remains centred after conditioning on the genuine completed history through
`a+1`.  The straddle event is measurable for that intermediate history.  It
follows that the product of the first raw innovation and the conjugate second
one has zero conditional mean given the strict real-time past through `a`.

The first innovation retains its age--drift term.  No spatial-future
independence, iid restart, continuous-time bracket or limiting covariance is
asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.RealTimeWalkerSecondMoment

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FixedTimePoisson
open SquareIce.PoissonRestart

/-- On a positive-count real-time straddle, two successive raw innovations
have zero Hermitian conditional cross-moment given the strict pre-jump past.
The proof uses only the intermediate completed-history centring of the second
innovation and measurability of the first one and of the straddle event. -/
theorem condExp_realTimeRawInnovation_mul_conj_twoStep
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (a : ℕ) :
    ((independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)])[
      fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1) *
        conj (rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1 + 1)) |
      MeasurableSpace.comap (realTimePast a) inferInstance] =ᵐ[
      (independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)]] 0 := by
  let P := independentQuenchedLaw ω start
  let A := quenchedStraddle s (a + 1)
  let Q := P[|A]
  let m0 : MeasurableSpace (RateTwoClockSpace × (ℕ → Choice)) :=
    MeasurableSpace.comap (realTimePast a) inferInstance
  let m1 : MeasurableSpace (RateTwoClockSpace × (ℕ → Choice)) :=
    (Filtration.piLE (a + 1) (X := fun _ : ℕ => ℝ)).prod
      (Filtration.piLE (a + 1) (X := fun _ : ℕ => Choice))
  -- A local `MeasurableSpace` declaration is itself an instance candidate.
  -- Restore the actual ambient product instance after naming the two subspaces.
  let _ : MeasurableSpace (RateTwoClockSpace × (ℕ → Choice)) := Prod.instMeasurableSpace
  let I1 : RateTwoClockSpace × (ℕ → Choice) → ℂ := fun z =>
    rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)
  let I2 : RateTwoClockSpace × (ℕ → Choice) → ℂ := fun z =>
    rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1 + 1)
  let _ : IsProbabilityMeasure Q :=
    ProbabilityTheory.cond_isProbabilityMeasure (quenchedStraddle_ne_zero ω start hs (a + 1))
  have hm0 : m0 ≤ (inferInstance : MeasurableSpace (RateTwoClockSpace × (ℕ → Choice))) := by
    dsimp only [m0]
    exact (measurable_realTimePast a).comap_le
  have hm1 : m1 ≤ (inferInstance : MeasurableSpace (RateTwoClockSpace × (ℕ → Choice))) := by
    dsimp only [m1]
    exact completedJumpFiltration.le (a + 2)
  let _ : IsFiniteMeasure (Q.trim hm0) := isFiniteMeasure_trim hm0
  let _ : SigmaFinite (Q.trim hm0) := inferInstance
  let _ : IsFiniteMeasure (P.trim hm1) := isFiniteMeasure_trim hm1
  let _ : SigmaFinite (P.trim hm1) := inferInstance
  have hgap (j : ℕ) (hj : j ≤ a + 1) : Measurable[m1] (quenchedGap j) := by
    have heval : Measurable[Filtration.piLE (a + 1) (X := fun _ : ℕ => ℝ)]
        (fun T : ℕ → ℝ => T j) := by
      rw [Filtration.piLE_eq_comap_frestrictLe]
      have hm : Measurable (fun T : (k : ↥(Finset.Iic (a + 1))) → ℝ =>
          T ⟨j, Finset.mem_Iic.mpr hj⟩) := measurable_pi_apply _
      exact hm.comp (Measurable.of_comap_le le_rfl)
    exact heval.comp (Measurable.of_comap_le le_sup_left)
  have hchoice (j : ℕ) (hj : j ≤ a + 1) :
      Measurable[m1] (fun z : RateTwoClockSpace × (ℕ → Choice) => z.2 j) := by
    have heval : Measurable[Filtration.piLE (a + 1) (X := fun _ : ℕ => Choice)]
        (fun C : ℕ → Choice => C j) := by
      rw [Filtration.piLE_eq_comap_frestrictLe]
      have hm : Measurable (fun C : (k : ↥(Finset.Iic (a + 1))) → Choice =>
          C ⟨j, Finset.mem_Iic.mpr hj⟩) := measurable_pi_apply _
      exact hm.comp (Measurable.of_comap_le le_rfl)
    exact heval.comp (Measurable.of_comap_le le_sup_right)
  have hpast : Measurable[m1] (realTimePast a) := by
    unfold realTimePast
    apply Measurable.prodMk
    · change Measurable[m1] (fun z : RateTwoClockSpace × (ℕ → Choice) =>
        fun j : ↥(Finset.range (a + 1)) => z.1 j.1)
      refine @measurable_pi_lambda (RateTwoClockSpace × (ℕ → Choice))
        (↥(Finset.range (a + 1))) (fun _ => ℝ) m1 (fun _ => inferInstance) _ ?_
      intro j
      change Measurable[m1] (quenchedGap j.1)
      exact hgap j.1 (by
        have hj := Finset.mem_range.mp j.2
        omega)
    · change Measurable[m1] (fun z : RateTwoClockSpace × (ℕ → Choice) =>
        fun j : ↥(Finset.Iic a) => z.2 j.1)
      refine @measurable_pi_lambda (RateTwoClockSpace × (ℕ → Choice))
        (↥(Finset.Iic a)) (fun _ => Choice) m1 (fun _ => inferInstance) _ ?_
      intro j
      change Measurable[m1] (fun z : RateTwoClockSpace × (ℕ → Choice) => z.2 j.1)
      exact hchoice j.1 ((Finset.mem_Iic.mp j.2).trans (Nat.le_succ a))
  have hm01 : m0 ≤ m1 := hpast.comap_le
  have harrival (n : ℕ) (hn : n ≤ a + 1 + 1) :
      Measurable[m1] (fun z => arrival quenchedGap n z) := by
    unfold arrival
    apply Finset.measurable_sum
    intro j hj
    apply hgap
    have hjn := Finset.mem_range.mp hj
    omega
  have hAm : MeasurableSet[m1] A := by
    unfold A quenchedStraddle straddleEvent
    exact (measurableSet_le (harrival (a + 1) (by omega)) measurable_const).inter
      (measurableSet_lt measurable_const (harrival (a + 1 + 1) le_rfl))
  have hI1m : StronglyMeasurable[m1] I1 := by
    exact stronglyMeasurable_rawContinuousDynkinInnovation_product i F ω start (a + 1)
  have hI1mem : MemLp I1 2 P := by
    exact memLp_rawContinuousDynkinInnovation i F ω start (a + 1)
  have hI2mem : MemLp I2 2 P := by
    exact memLp_rawContinuousDynkinInnovation i F ω start (a + 1 + 1)
  have hI2starMem : MemLp (fun z => conj (I2 z)) 2 P := by
    change MemLp (star I2) 2 P
    exact hI2mem.star
  have hprodP : Integrable (fun z => I1 z * conj (I2 z)) P := by
    have hmul := hI1mem.integrable_mul hI2starMem
    change Integrable (I1 * fun z => conj (I2 z)) P at hmul
    exact hmul
  have hprodQ : Integrable (fun z => I1 z * conj (I2 z)) Q := by
    exact integrable_cond_of_integrable (quenchedStraddle_ne_zero ω start hs (a + 1)) hprodP
  have hI2int : Integrable I2 P := hI2mem.integrable one_le_two
  have hI2conjInt : Integrable (fun z => conj (I2 z)) P :=
    hI2starMem.integrable one_le_two
  have hI2zero : P[I2 | m1] =ᵐ[P] 0 := by
    exact condExp_rawContinuousDynkinInnovation_succ i F ω start (a + 1)
  have hcomm := Complex.conjCLE.toContinuousLinearMap.comp_condExp_comm
    (μ := P) (m := m1) hI2int
  have hcomm' : (fun z => conj (P[I2 | m1] z)) =ᵐ[P]
      P[fun z => conj (I2 z) | m1] := by
    filter_upwards [hcomm] with z hz
    exact hz
  have hI2conjZero : P[fun z => conj (I2 z) | m1] =ᵐ[P] 0 := by
    apply hcomm'.symm.trans
    filter_upwards [hI2zero] with z hz
    change conj (P[I2 | m1] z) = 0
    have hz' : P[I2 | m1] z = 0 := by simpa only [Pi.zero_apply] using hz
    rw [hz', map_zero]
  have hpull := condExp_bilin_of_stronglyMeasurable_left
    (μ := P) (m := m1) (ContinuousLinearMap.mul ℝ ℂ) hI1m hprodP hI2conjInt
  have hprodZero : P[fun z => I1 z * conj (I2 z) | m1] =ᵐ[P] 0 := by
    filter_upwards [hpull, hI2conjZero] with z hz hzero
    change P[fun z => I1 z * conj (I2 z) | m1] z = 0
    change P[fun z => I1 z * conj (I2 z) | m1] z =
      I1 z * P[fun z => conj (I2 z) | m1] z at hz
    rw [hz, show P[fun z => conj (I2 z) | m1] z = 0 by
      simpa only [Pi.zero_apply] using hzero, mul_zero]
  change Q[fun z => I1 z * conj (I2 z) | m0] =ᵐ[Q] 0
  have hmain : (0 : RateTwoClockSpace × (ℕ → Choice) → ℂ) =ᵐ[Q]
      Q[fun z => I1 z * conj (I2 z) | m0] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm0 hprodQ
    · intro B _hB _hfin
      exact integrable_zero _ _ _
    · intro B hB _hfin
      have hAB : MeasurableSet[m1] (B ∩ A) := (hm01 B hB).inter hAm
      have hset : (∫ z in B, I1 z * conj (I2 z) ∂P.restrict A) = 0 := by
        calc
          (∫ z in B, I1 z * conj (I2 z) ∂P.restrict A) =
              ∫ z in B ∩ A, I1 z * conj (I2 z) ∂P := by
            rw [Measure.restrict_restrict (hm0 B hB)]
          _ = ∫ z in B ∩ A, P[fun z => I1 z * conj (I2 z) | m1] z ∂P := by
            rw [setIntegral_condExp hm1 hprodP hAB]
          _ = ∫ _z in B ∩ A, (0 : ℂ) ∂P := by
            exact integral_congr_ae (ae_restrict_of_ae hprodZero)
          _ = 0 := integral_zero _ _
      simp only [Pi.zero_apply, integral_zero]
      unfold Q ProbabilityTheory.cond
      rw [Measure.restrict_smul, integral_smul_measure, hset, smul_zero]
    · exact stronglyMeasurable_zero.aestronglyMeasurable
  exact hmain.symm

end

end SquareIce.FullPlaneWalk.RealTimeWalkerSecondMoment
