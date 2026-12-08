import SquareIce.Probability.DeepCellPhaseAveraging
import SquareIce.Probability.RaySpinkaProperLimitIdentification

set_option warningAsError true
set_option autoImplicit false

/-!
# The normalized law obtained by averaging deep phases in one reflected cell

The phase index is the actual residual carrier of `deepPhaseCandidate`, not a
set of ordered pairs. The resulting finite PMF mixture is compared directly
with the common large-diamond limit supplied by finite local mixing.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.QuadReflectedAlternating
open SquareIce.RaySpinka.QuadMaxEntropy
open SquareIce.RaySpinka.TranslatedLocalMixing

noncomputable section

/-- Deep residual phases in one fixed reflected cell. The cell coordinates
are parameters of the laws below; this type contains only the two residuals. -/
abbrev FixedCellResidual (M n : ℕ) :=
  Fin (M - 2 * n - 1) × Fin (M - 2 * n - 1)

local instance alternatingSourceMeasurableSpace (M : ℕ) :
    MeasurableSpace (AlternatingSource M) := ⊤

local instance alternatingSourceMeasurableSingletonClass (M : ℕ) :
    MeasurableSingletonClass (AlternatingSource M) := inferInstance

local instance alternatingSourceNonempty (M : ℕ) : Nonempty (AlternatingSource M) :=
  squareLatticeColoringNonempty (positiveSquare M) (by decide : (0 : ZMod 3) ≠ 1)

private theorem residualNonempty {M n : ℕ} (hM : 2 * n + 2 ≤ M) :
    Nonempty (FixedCellResidual M n) :=
  ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩

/-- The normalized selected-source PMF at one actual deep phase. -/
noncomputable def fixedCellSourcePMF (M N n : ℕ) (i j : Fin 2)
    (a : FixedCellResidual M n) :
    PMF (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3) :=
  (PMF.uniformOfFintype (AlternatingSource M)).map
    (sourceSignedObservation M N (i.val : ℤ) (j.val : ℤ)
      (deepPhaseCandidate M n ((i, j), a)))

/-- The genuine uniform mixture of the normalized one-source laws on all deep
residual phases of the fixed cell. -/
noncomputable def fixedCellPhaseMixturePMF (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) :
    PMF (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3) := by
  let _ := residualNonempty hM
  exact (PMF.uniformOfFintype (FixedCellResidual M n)).bind
    (fixedCellSourcePMF M N n i j)

/-- The same normalized phase mixture as a probability measure. -/
noncomputable def fixedCellPhaseMixture (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) :
    ProbabilityMeasure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3) :=
  ⟨(fixedCellPhaseMixturePMF M N n hM i j).toMeasure, inferInstance⟩

lemma fixedCellPhaseMixture_toMeasure (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) :
    (fixedCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)) =
      (fixedCellPhaseMixturePMF M N n hM i j).toMeasure := rfl

/-- Each fibre of the mixture is literally the pre-existing normalized
`sourceSignedProbability` law. -/
theorem fixedCellSourcePMF_toMeasure (M N n : ℕ) (i j : Fin 2)
    (a : FixedCellResidual M n) :
    (fixedCellSourcePMF M N n i j a).toMeasure =
      (sourceSignedProbability M N (i.val : ℤ) (j.val : ℤ)
        (deepPhaseCandidate M n ((i, j), a)) : Measure
          (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)) := by
  rw [sourceSignedProbability_toMeasure, alternatingSourceProbability_toMeasure]
  exact (PMF.toMeasure_map _ _ (measurable_of_finite _)).symm

/-- Total mass of the actual normalized phase mixture is one. -/
theorem fixedCellPhaseMixture_univ (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) :
    (fixedCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
        Set.univ = 1 := by
  exact measure_univ

/-- Every event probability is the uniform finite expectation of the event
probabilities of the actual source laws. -/
theorem fixedCellPhaseMixture_real (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    (fixedCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E =
    𝔼 a : FixedCellResidual M n,
      (sourceSignedProbability M N (i.val : ℤ) (j.val : ℤ)
        (deepPhaseCandidate M n ((i, j), a)) : Measure
          (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E := by
  let _ := residualNonempty hM
  rw [Measure.real_def, fixedCellPhaseMixture_toMeasure]
  unfold fixedCellPhaseMixturePMF
  rw [PMF.toMeasure_bind_apply _ _ _ hE]
  rw [ENNReal.tsum_toReal_eq (fun a => by
    apply ENNReal.mul_ne_top ?_ (measure_ne_top _ _)
    rw [PMF.uniformOfFintype_apply]
    exact ENNReal.inv_ne_top.mpr (by
      exact_mod_cast (Fintype.card_ne_zero :
        Fintype.card (FixedCellResidual M n) ≠ 0)))]
  simp_rw [fixedCellSourcePMF_toMeasure]
  simp only [tsum_fintype, ENNReal.toReal_mul, PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Measure.real_def]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [div_eq_mul_inv, mul_comm]
  rw [Finset.mul_sum]

/-- Integration over a finite uniform `PMF.bind` is the finite expectation of
fibre integrals. -/
lemma integral_uniformOfFintype_bind {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (q : ι → PMF Ω)
    (f : Ω → ℝ) :
    (∫ x, f x ∂((PMF.uniformOfFintype ι).bind q).toMeasure) =
      𝔼 a : ι, ∫ x, f x ∂(q a).toMeasure := by
  classical
  simp only [PMF.integral_eq_sum, PMF.bind_apply, tsum_fintype]
  simp_rw [ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top
    (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp only [ENNReal.toReal_mul, PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [Fintype.expect_eq_sum_div_card]
  calc
    (∑ x, (∑ a, (Fintype.card ι : ℝ)⁻¹ * (q a x).toReal) * f x) =
        ∑ x, ∑ a, (Fintype.card ι : ℝ)⁻¹ * ((q a x).toReal * f x) := by
      apply Finset.sum_congr rfl
      intro x _hx
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _ha
      ring
    _ = ∑ a, ∑ x, (Fintype.card ι : ℝ)⁻¹ * ((q a x).toReal * f x) := Finset.sum_comm
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ a, ∑ x, (q a x).toReal * f x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _ha
      rw [Finset.mul_sum]
    _ = _ := by simp only [div_eq_mul_inv, mul_comm]

/-- The actual phase mixture averages every real finite observable, not just
its event indicators. -/
theorem fixedCellPhaseMixture_integral (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2)
    (f : (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3) → ℝ) :
    (∫ x, f x ∂(fixedCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))) =
    𝔼 a : FixedCellResidual M n,
      ∫ x, f x ∂(sourceSignedProbability M N (i.val : ℤ) (j.val : ℤ)
        (deepPhaseCandidate M n ((i, j), a)) : Measure
          (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)) := by
  let _ := residualNonempty hM
  rw [fixedCellPhaseMixture_toMeasure]
  unfold fixedCellPhaseMixturePMF
  rw [integral_uniformOfFintype_bind]
  apply Finset.expect_congr rfl
  intro a _ha
  rw [fixedCellSourcePMF_toMeasure]

/-- The uniform average of distances bounds the distance of the averaged
probability. This lemma is used with probabilities, not with phase masses. -/
lemma dist_fintypeExpect_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (y C : ℝ) (h : ∀ a, dist (x a) y ≤ C) :
    dist (𝔼 a, x a) y ≤ C := by
  rw [Real.dist_eq]
  calc
    |(𝔼 a, x a) - y| = |𝔼 a, (x a - y)| := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const]
    _ ≤ 𝔼 a, |x a - y| := Finset.abs_expect_le _ _
    _ ≤ 𝔼 _a : ι, C := Finset.expect_le_expect (fun a _ => by simpa [Real.dist_eq] using h a)
    _ = C := Fintype.expect_const _

/-- The normalized phase-mixture marginal, rather than an ordered-pair error,
has the same uniform local-mixing bound as every one of its good phases. -/
theorem fixedCellPhaseMixture_dist_source_real {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) {M N n k : ℕ}
    (hn : 1 ≤ n) (hNk : N ≤ k) (hkn : k ≤ n) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) (b : FixedCellResidual M n)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    dist ((fixedCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E)
      ((sourceSignedProbability M N (i.val : ℤ) (j.val : ℤ)
        (deepPhaseCandidate M n ((i, j), b)) : Measure
          (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E) ≤
      ((N + 1) ^ 2 : ℕ) * ρ (n - k) := by
  let _ := residualNonempty hM
  rw [fixedCellPhaseMixture_real M N n hM i j E hE]
  apply dist_fintypeExpect_le
  intro a
  exact sourceSignedProbability_dist_real S hn hNk hkn
    (i.val : ℤ) (j.val : ℤ)
    (deepPhaseCandidate M n ((i, j), a)) (deepPhaseCandidate M n ((i, j), b))
    (deepPhaseCandidate_deepCellGood hM i j a.1 a.2)
    (deepPhaseCandidate_deepCellGood hM i j b.1 b.2) E hE

/-- Evaluation at one coordinate preserves the uniform law on a nonempty
finite function type. -/
lemma uniformOfFintype_map_eval {ι β : Type*} [Fintype ι] [Fintype β]
    [Nonempty ι] [Nonempty β] [DecidableEq ι] [DecidableEq β] (i : ι) :
    (PMF.uniformOfFintype (ι → β)).map (fun f => f i) = PMF.uniformOfFintype β := by
  classical
  ext c
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).mp
  rw [PMF.map_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun f _ => by split <;> simp)]
  simp only [PMF.uniformOfFintype_apply, apply_ite ENNReal.toReal,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_zero]
  have hsum : (∑ f : ι → β, if f i = c then (1 : ℝ) else 0) =
      (Fintype.card β : ℝ) ^ Fintype.card {j : ι // j ≠ i} := by
    have h := sum_boole_funSplitAt (ι := ι) (β := β) (B := β) i id c
    simpa using h
  have hsumC : (∑ f : ι → β, if c = f i then (1 : ℝ) else 0) =
      (Fintype.card β : ℝ) ^ Fintype.card {j : ι // j ≠ i} := by
    calc
      _ = ∑ f : ι → β, if f i = c then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro f _hf
        by_cases h : c = f i
        · have h' : f i = c := h.symm
          rw [if_pos h, if_pos h']
        · have h' : f i ≠ c := fun hc => h hc.symm
          rw [if_neg h, if_neg h']
      _ = _ := hsum
  have hcard : Fintype.card (ι → β) =
      Fintype.card β * Fintype.card β ^ Fintype.card {j : ι // j ≠ i} := by
    calc
      Fintype.card (ι → β) = Fintype.card (β × ({j : ι // j ≠ i} → β)) :=
        Fintype.card_congr (Equiv.funSplitAt i β)
      _ = _ := by simp
  have hA : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hB : ((Fintype.card β : ℝ) ^ Fintype.card {j : ι // j ≠ i}) ≠ 0 :=
    pow_ne_zero _ hA
  simp_rw [show (fun f : ι → β => if c = f i then (Fintype.card (ι → β) : ℝ)⁻¹ else 0) =
      (fun f => (if c = f i then (1 : ℝ) else 0) * (Fintype.card (ι → β) : ℝ)⁻¹) by
        funext f; split <;> simp]
  rw [← Finset.sum_mul, hsumC, hcard]
  push_cast
  field_simp

/-- The uniform law on a finite product is a uniform mixture of its fibres. -/
lemma uniformOfFintype_prod_eq_bind {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    PMF.uniformOfFintype (α × β) = (PMF.uniformOfFintype β).bind fun b =>
      (PMF.uniformOfFintype α).map fun a => (a, b) := by
  classical
  ext x
  rcases x with ⟨a, b⟩
  simp [PMF.bind_apply, PMF.map_apply, tsum_fintype,
    Fintype.card_prod, ENNReal.mul_inv]
  simp [ite_and]
  exact mul_comm _ _

/-- Observation of the actual four-source reflected colouring, with the phase
restricted to the deep residual carrier of one genuine cell. -/
noncomputable def fixedCellQuadObservation (M N n : ℕ) (hM : 0 < M)
    (i j : Fin 2) (x : QuadSources M × FixedCellResidual M n) :
    signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3 :=
  quadSignedObservation M N hM (i.val : ℤ) (j.val : ℤ)
    (deepPhaseCandidate M n ((i, j), x.2)) x.1

/-- The normalized four-source law conditioned on the exact deep residual
carrier. All four sources and the residual phase are sampled on their actual
finite product carrier; no unrelated phase model is introduced. -/
noncomputable def fixedCellConditionedQuadPMF (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) :
    PMF (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3) := by
  let _ := residualNonempty hM
  exact (PMF.uniformOfFintype (QuadSources M × FixedCellResidual M n)).map
    (fixedCellQuadObservation M N n (by omega) i j)

/-- The four-source phase-conditioned marginal is exactly the normalized
mixture of one-source signed laws. -/
theorem fixedCellConditionedQuadPMF_eq_phaseMixture (M N n : ℕ)
    (hM : 2 * n + 2 ≤ M) (hNn : N ≤ n) (i j : Fin 2) :
    fixedCellConditionedQuadPMF M N n hM i j = fixedCellPhaseMixturePMF M N n hM i j := by
  let _ := residualNonempty hM
  have hMpos : 0 < M := by omega
  let cell : QuadCell := quadCellAt (i.val : ℤ) (j.val : ℤ)
  unfold fixedCellConditionedQuadPMF fixedCellPhaseMixturePMF
  rw [uniformOfFintype_prod_eq_bind, PMF.map_bind]
  apply congrArg ((PMF.uniformOfFintype (FixedCellResidual M n)).bind)
  funext a
  let pair : QuadSources M → QuadSources M × FixedCellResidual M n := fun f => (f, a)
  let eval : QuadSources M → AlternatingSource M := fun f => f cell
  have hobs : fixedCellQuadObservation M N n hMpos i j ∘ pair =
      sourceSignedObservation M N (i.val : ℤ) (j.val : ℤ)
        (deepPhaseCandidate M n ((i, j), a)) ∘ eval := by
    funext f
    exact quadSignedObservation_eq_source M N hMpos (i.val : ℤ) (j.val : ℤ)
      (deepPhaseCandidate M n ((i, j), a))
      (deepCellGood_cellGood hNn (i.val : ℤ) (j.val : ℤ)
        (deepPhaseCandidate M n ((i, j), a))
        (deepPhaseCandidate_deepCellGood hM i j a.1 a.2)) f
  calc
    PMF.map (fixedCellQuadObservation M N n (by omega) i j)
        (PMF.map pair (PMF.uniformOfFintype (QuadSources M))) =
        PMF.map (fixedCellQuadObservation M N n hMpos i j ∘ pair)
          (PMF.uniformOfFintype (QuadSources M)) := PMF.map_comp _ _ _
    _ = PMF.map (sourceSignedObservation M N (i.val : ℤ) (j.val : ℤ)
          (deepPhaseCandidate M n ((i, j), a)) ∘ eval)
          (PMF.uniformOfFintype (QuadSources M)) := by rw [hobs]
    _ = PMF.map (sourceSignedObservation M N (i.val : ℤ) (j.val : ℤ)
          (deepPhaseCandidate M n ((i, j), a)))
          (PMF.map eval (PMF.uniformOfFintype (QuadSources M))) :=
      (PMF.map_comp _ _ _).symm
    _ = fixedCellSourcePMF M N n i j a := by
      rw [show PMF.map eval (PMF.uniformOfFintype (QuadSources M)) =
        PMF.uniformOfFintype (AlternatingSource M) from uniformOfFintype_map_eval cell]
      rfl

/-- Probability-measure form of the actual four-source conditioned marginal. -/
noncomputable def fixedCellConditionedQuadProbability (M N n : ℕ)
    (hM : 2 * n + 2 ≤ M) (i j : Fin 2) :
    ProbabilityMeasure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3) :=
  ⟨(fixedCellConditionedQuadPMF M N n hM i j).toMeasure, inferInstance⟩

/-- The probability-measure version of the exact four-source/phase-mixture
identification. -/
theorem fixedCellConditionedQuadProbability_eq_phaseMixture (M N n : ℕ)
    (hM : 2 * n + 2 ≤ M) (hNn : N ≤ n) (i j : Fin 2) :
    fixedCellConditionedQuadProbability M N n hM i j = fixedCellPhaseMixture M N n hM i j := by
  apply ProbabilityMeasure.toMeasure_injective
  exact congrArg PMF.toMeasure (fixedCellConditionedQuadPMF_eq_phaseMixture M N n hM hNn i j)

/-- Equivalently, the average is the finite expectation of the literal ambient
finite-`FieldLaw` marginals already attached to each reflected cell. -/
theorem fixedCellPhaseMixture_real_cellAmbientMarginal (M N n : ℕ)
    (hM : 2 * n + 2 ≤ M) (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    (fixedCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E =
    𝔼 a : FixedCellResidual M n,
      (M7.FieldLaw.ambientMarginal
        ((extendedAlternatingColoringProbability
          (translateDomain (cellTranslate M (i.val : ℤ) (j.val : ℤ)
            (deepPhaseCandidate M n ((i, j), a))) (positiveSquare M))
          (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1)
            (cellTranslate M (i.val : ℤ) (j.val : ℤ)
              (deepPhaseCandidate M n ((i, j), a))))).map
          measurable_subtype_coe.aemeasurable)
        (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ))) : Measure
          (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E := by
  rw [fixedCellPhaseMixture_real M N n hM i j E hE]
  apply Finset.expect_congr rfl
  intro a _ha
  rw [sourceSignedProbability_eq_cellAmbientMarginal]

/-- A good source marginal is close to the restriction of any actual
large-diamond padded limit. The estimate is first proved against finite
large-diamond fields and only then passed to the supplied limit. -/
theorem sourceSignedProbability_dist_largeDiamondLimit_real {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) {M N n k : ℕ}
    (hn : 1 ≤ n) (hNk : N ≤ k) (hkn : k ≤ n) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun L => (largeDiamondField L).paddedLaw a₀) atTop (𝓝 π))
    (i j : ℤ) (p : Vertex (2 * M)) (hp : DeepCellGood M n i j p)
    (E : Set (signedBox N (cellSign i) (cellSign j) → ZMod 3))
    (hE : MeasurableSet E) :
    dist ((sourceSignedProbability M N i j p : Measure
      (signedBox N (cellSign i) (cellSign j) → ZMod 3)).real E)
      ((π : Measure (Lattice → ZMod 3)).real
        (cylinder (signedBox N (cellSign i) (cellSign j)) E)) ≤
      ((N + 1) ^ 2 : ℕ) * ρ (n - k) := by
  let I := signedBox N (cellSign i) (cellSign j)
  have hIk : (I : Set Lattice) ⊆ vertexBox (0 : Lattice) k :=
    fun _ hu => vertexBox_zero_mono hNk (signedBox_subset_vertexBox N _ _ hu)
  have hpN : (vertexBox (0 : Lattice) n : Set Lattice) ⊆
      (cellFieldLaw M i j p).domain :=
    vertexBox_subset_cellDomain_of_deepCellGood i j p hp
  have hpI : (I : Set Lattice) ⊆ (cellFieldLaw M i j p).domain :=
    fun _ hu => hpN (vertexBox_zero_mono hkn (hIk hu))
  have hlim : Tendsto (fun L => dist
      ((sourceSignedProbability M N i j p : Measure (I → ZMod 3)).real E)
      (((largeDiamondField L).paddedLaw a₀ : Measure
        (Lattice → ZMod 3)).real (cylinder I E))) atTop
      (𝓝 (dist ((sourceSignedProbability M N i j p : Measure (I → ZMod 3)).real E)
        ((π : Measure (Lattice → ZMod 3)).real (cylinder I E)))) :=
    tendsto_const_nhds.dist
      (SquareIce.RaySpinka.ProperLimitIdentification.tendsto_real_cylinder_of_tendsto hπ E)
  apply le_of_tendsto hlim
  have hev : ∀ᶠ L : ℕ in atTop,
      (vertexBox (0 : Lattice) n : Set Lattice) ⊆ (largeDiamondField L).domain := by
    apply (Finset.eventually_all (vertexBox (0 : Lattice) n)).2
    intro v _hv
    exact largeDiamondField_exhausts v
  filter_upwards [hev] with L hL
  have hLI : (I : Set Lattice) ⊆ (largeDiamondField L).domain :=
    fun _ hu => hL (vertexBox_zero_mono hkn (hIk hu))
  have h := M7.locallyMixing_dist_marginal_real S.locallyMixing hn hkn I hIk
    (cellFieldLaw M i j p) (largeDiamondField L)
    (cellFieldLaw_mem M i j p) (largeDiamondField_mem L) hpN hL E hE
  rw [← sourceSignedProbability_eq_cellMarginal M N i j p hpI,
    ← M7.FieldLaw.paddedLaw_cylinder_real a₀ hLI E hE] at h
  simpa only [I, card_signedBox] using h

/-- The actual normalized phase mixture is close to the same large-diamond
limit on every fixed signed observation event. -/
theorem fixedCellPhaseMixture_dist_largeDiamondLimit_real {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) {M N n k : ℕ}
    (hn : 1 ≤ n) (hNk : N ≤ k) (hkn : k ≤ n) (hM : 2 * n + 2 ≤ M)
    (a₀ : ZMod 3) {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun L => (largeDiamondField L).paddedLaw a₀) atTop (𝓝 π))
    (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    dist ((fixedCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E)
      ((π : Measure (Lattice → ZMod 3)).real
        (cylinder (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ))) E)) ≤
      ((N + 1) ^ 2 : ℕ) * ρ (n - k) := by
  let _ := residualNonempty hM
  rw [fixedCellPhaseMixture_real M N n hM i j E hE]
  apply dist_fintypeExpect_le
  intro a
  exact sourceSignedProbability_dist_largeDiamondLimit_real S hn hNk hkn a₀ hπ
    (i.val : ℤ) (j.val : ℤ) (deepPhaseCandidate M n ((i, j), a))
    (deepPhaseCandidate_deepCellGood hM i j a.1 a.2) E hE

/-- Density of deep residual phases *inside one fixed cell*. Unlike
`fixedCellDeepPhaseDensity`, whose denominator is the full four-cell torus,
this denominator is the `M²` phases belonging to the selected cell. -/
def fixedCellResidualDensity (M n : ℕ) : ℝ :=
  (((M - 2 * n - 1) ^ 2 : ℕ) : ℝ) / ((M ^ 2 : ℕ) : ℝ)

lemma fixedCellResidualDensity_eq_four_mul (M n : ℕ) :
    fixedCellResidualDensity M n = 4 * fixedCellDeepPhaseDensity M n := by
  rw [fixedCellResidualDensity, fixedCellDeepPhaseDensity]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Exact residual density as the square of one minus the excluded fraction. -/
lemma fixedCellResidualDensity_eq_one_sub {M n : ℕ} (hM : 2 * n + 1 ≤ M) :
    fixedCellResidualDensity M n =
      (1 - (((2 * n + 1 : ℕ) : ℝ) / (M : ℝ))) ^ 2 := by
  have hMpos : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  rw [fixedCellResidualDensity, show M - 2 * n - 1 = M - (2 * n + 1) by omega]
  simp only [Nat.cast_pow]
  rw [Nat.cast_sub hM]
  push_cast
  field_simp

/-- An explicit scale with deep width `2k` and separation `k`. -/
def phaseMixtureScale (k : ℕ) : ℕ := (k + 4) ^ 2

lemma phaseMixtureScale_deep (k : ℕ) : 2 * (2 * k) + 2 ≤ phaseMixtureScale k := by
  dsimp [phaseMixtureScale]
  nlinarith [Nat.zero_le k]

/-- The scaled actual phase-mixture law, with all normalization and scale
choices explicit in its type. -/
noncomputable def scaledPhaseMixture (N k : ℕ) (i j : Fin 2) :
    ProbabilityMeasure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3) :=
  fixedCellPhaseMixture (phaseMixtureScale k) N (2 * k) (phaseMixtureScale_deep k) i j

lemma scaledPhaseMixture_def (N k : ℕ) (i j : Fin 2) :
    scaledPhaseMixture N k i j =
      fixedCellPhaseMixture (phaseMixtureScale k) N (2 * k)
        (phaseMixtureScale_deep k) i j := rfl

/-- The excluded fraction along the explicit scales tends to zero. -/
lemma tendsto_phaseMixtureScale_excluded :
    Tendsto (fun k : ℕ => (((4 * k + 1 : ℕ) : ℝ) /
      (phaseMixtureScale k : ℝ))) atTop (𝓝 0) := by
  let q : ℕ → ℝ := fun k => (((4 * k + 1 : ℕ) : ℝ) /
    (phaseMixtureScale k : ℝ))
  have hq0 : ∀ k, 0 ≤ q k := by intro k; dsimp [q]; positivity
  have hq : ∀ k, q k ≤ 4 / ((k : ℝ) + 1) := by
    intro k
    dsimp [q, phaseMixtureScale]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    push_cast
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hg : Tendsto (fun k : ℕ => 4 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
  exact squeeze_zero hq0 hq hg

/-- Residual density tends to one simultaneously with separation tending to
infinity along the explicit scalable regime. -/
theorem tendsto_fixedCellResidualDensity_scalable :
    Tendsto (fun k : ℕ => fixedCellResidualDensity (phaseMixtureScale k) (2 * k))
      atTop (𝓝 1) := by
  have hrewrite : (fun k : ℕ => fixedCellResidualDensity (phaseMixtureScale k) (2 * k)) =
      (fun k : ℕ => (1 - (((4 * k + 1 : ℕ) : ℝ) /
        (phaseMixtureScale k : ℝ))) ^ 2) := by
    funext k
    rw [fixedCellResidualDensity_eq_one_sub (by
      have h := phaseMixtureScale_deep k
      omega : 2 * (2 * k) + 1 ≤ phaseMixtureScale k)]
    congr 3
    push_cast
    ring
  rw [hrewrite]
  have hconst : Tendsto (fun _k : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using (hconst.sub tendsto_phaseMixtureScale_excluded).pow 2

/-- The scalable four-source phase-mixture event probabilities converge to the
corresponding marginal of the supplied actual large-diamond limit. -/
theorem tendsto_scaledPhaseMixture_real {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (N : ℕ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun L => (largeDiamondField L).paddedLaw a₀) atTop (𝓝 π))
    (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    Tendsto (fun k : ℕ => (scaledPhaseMixture N k i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E)
      atTop (𝓝 ((π : Measure (Lattice → ZMod 3)).real
        (cylinder (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ))) E))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun k => dist_nonneg))
  · filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N] with k hk hNk
    have h := fixedCellPhaseMixture_dist_largeDiamondLimit_real S
      (M := phaseMixtureScale k) (N := N) (n := 2 * k) (k := k)
      (by omega) hNk (by omega) (phaseMixtureScale_deep k) a₀ hπ i j E hE
    simpa only [scaledPhaseMixture_def, show 2 * k - k = k by omega] using h
  · simpa only [mul_zero] using
      S.rate.tendsto_zero.const_mul (((N + 1) ^ 2 : ℕ) : ℝ)

/-- Finite local mixing supplies a nonempty common target and convergence of
the actual scaled phase-mixture marginal on every fixed signed event. -/
theorem exists_scaledPhaseMixture_tendsto {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (N : ℕ) (a₀ : ZMod 3) (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    ∃ π : ProbabilityMeasure (Lattice → ZMod 3),
      Tendsto (fun k : ℕ => (scaledPhaseMixture N k i j : Measure
        (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E)
        atTop (𝓝 ((π : Measure (Lattice → ZMod 3)).real
          (cylinder (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ))) E))) := by
  obtain ⟨π, hπ⟩ := exists_largeDiamond_paddedLimit S a₀
  exact ⟨π, tendsto_scaledPhaseMixture_real S N a₀ hπ i j E hE⟩

end

end SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase
