import SquareIce.RaySpinka.Coupling.DeepCellPhaseMixture

set_option warningAsError true
set_option autoImplicit false

/-!
# Full fixed-cell phase averaging with the excluded-phase decomposition

The good-phase mixture is not confused with the full cell law.  All `M²`
residual phases are sampled on the actual four-source carrier.  Its event
probabilities split exactly into the good density times the good-phase mixture
and an explicit excluded-phase contribution.  The latter is one minus the good
residual density, so it vanishes only in the proved scalable regime.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell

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
open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase

noncomputable section

/-- The existing finite square-lattice colouring witness, kept local to this
module just as in the one-source and four-source modules. -/
local instance fullCellAlternatingSourceNonempty (M : ℕ) :
    Nonempty (AlternatingSource M) :=
  squareLatticeColoringNonempty (positiveSquare M) (by decide : (0 : ZMod 3) ≠ 1)

/-- Nonemptiness of deep residuals is proved again here because the analogous
witness in `DeepCellPhaseMixture` is deliberately module-private. -/
theorem fixedCellResidualNonempty {M n : ℕ} (hM : 2 * n + 2 ≤ M) :
    Nonempty (FixedCellResidual M n) :=
  ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩

/-- Every residual phase in a fixed cell, including boundary/bad phases. -/
abbrev FullCellResidual (M : ℕ) := Fin M × Fin M

/-- Axis phase at an arbitrary residual of the selected cell. -/
def fullCellAxisPhase (M : ℕ) (i : Fin 2) (a : Fin M) : ZMod (2 * M) :=
  i.val * M + a.val

/-- The actual full residual phase carrier of a fixed reflected cell. -/
def fullCellPhaseCandidate (M : ℕ) (i j : Fin 2) : FullCellResidual M → Vertex (2 * M) :=
  fun a => (fullCellAxisPhase M i a.1, fullCellAxisPhase M j a.2)

/-- Inclusion of the deep residual carrier into the full cell carrier. -/
def deepResidualEmbedding (M n : ℕ) (hM : 2 * n + 2 ≤ M) :
    FixedCellResidual M n → FullCellResidual M :=
  fun a => (⟨n + 1 + a.1.val, by have ha := a.1.isLt; omega⟩,
    ⟨n + 1 + a.2.val, by have ha := a.2.isLt; omega⟩)

lemma deepResidualEmbedding_injective (M n : ℕ) (hM : 2 * n + 2 ≤ M) :
    Function.Injective (deepResidualEmbedding M n hM) := by
  intro a b hab
  have hx := congrArg (fun r : FullCellResidual M => r.1.val) hab
  have hy := congrArg (fun r : FullCellResidual M => r.2.val) hab
  apply Prod.ext
  · apply Fin.ext
    dsimp [deepResidualEmbedding] at hx ⊢
    omega
  · apply Fin.ext
    dsimp [deepResidualEmbedding] at hy ⊢
    omega

/-- The deep inclusion recovers exactly the previously used deep candidate. -/
lemma fullCellPhaseCandidate_deepResidualEmbedding (M n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) (a : FixedCellResidual M n) :
    fullCellPhaseCandidate M i j (deepResidualEmbedding M n hM a) =
      deepPhaseCandidate M n ((i, j), a) := by
  apply Prod.ext <;>
    simp [fullCellPhaseCandidate, fullCellAxisPhase, deepResidualEmbedding,
      deepPhaseCandidate, deepAxisPhase, deepOffset, Nat.add_assoc]

/-- The good residual phases as a finite subset of the full cell carrier. -/
noncomputable def goodFullCellResidualFinset (M n : ℕ) (hM : 2 * n + 2 ≤ M) :
    Finset (FullCellResidual M) :=
  Finset.univ.image (deepResidualEmbedding M n hM)

/-- A normalized four-source observation at one phase, whether good or bad. -/
noncomputable def phaseQuadSourcePMF (M N : ℕ) (hM : 0 < M) (i j : Fin 2)
    (p : Vertex (2 * M)) :
    PMF (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3) :=
  (PMF.uniformOfFintype (QuadSources M)).map (quadSignedObservation M N hM
    (i.val : ℤ) (j.val : ℤ) p)

/-- Probability-measure form of a single four-source phase observation. -/
noncomputable def phaseQuadSourceProbability (M N : ℕ) (hM : 0 < M) (i j : Fin 2)
    (p : Vertex (2 * M)) :
    ProbabilityMeasure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3) :=
  ⟨(phaseQuadSourcePMF M N hM i j p).toMeasure, inferInstance⟩

/-- The actual four-source law averaged over every residual phase in one cell. -/
noncomputable def fullCellPhaseMixturePMF (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) :
    PMF (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3) := by
  let _ : Nonempty (FullCellResidual M) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
  exact (PMF.uniformOfFintype (FullCellResidual M)).bind fun a =>
    phaseQuadSourcePMF M N (by omega) i j (fullCellPhaseCandidate M i j a)

/-- Probability-measure form of the full-cell normalized phase mixture. -/
noncomputable def fullCellPhaseMixture (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) :
    ProbabilityMeasure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3) :=
  ⟨(fullCellPhaseMixturePMF M N n hM i j).toMeasure, inferInstance⟩

lemma fullCellPhaseMixture_toMeasure (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) :
    (fullCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)) =
      (fullCellPhaseMixturePMF M N n hM i j).toMeasure := rfl

/-- Total mass one for the full-cell law. -/
theorem fullCellPhaseMixture_univ (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) :
    (fullCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
        Set.univ = 1 := measure_univ

/-- Generic real-event formula for a normalized finite `PMF.bind`. -/
lemma uniformOfFintype_bind_real {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] (q : ι → PMF Ω) (E : Set Ω) (hE : MeasurableSet E) :
    (((PMF.uniformOfFintype ι).bind q).toMeasure).real E =
      𝔼 a : ι, ((q a).toMeasure).real E := by
  rw [Measure.real_def, PMF.toMeasure_bind_apply _ _ _ hE]
  rw [ENNReal.tsum_toReal_eq (fun a => by
    apply ENNReal.mul_ne_top ?_ (measure_ne_top _ _)
    rw [PMF.uniformOfFintype_apply]
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero))]
  simp only [tsum_fintype, ENNReal.toReal_mul, PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Measure.real_def]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [div_eq_mul_inv, mul_comm]
  rw [Finset.mul_sum]

/-- Full-cell observation event probabilities are averages of the actual
four-source phase observations. -/
theorem fullCellPhaseMixture_real (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    (fullCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E =
    𝔼 a : FullCellResidual M,
      (phaseQuadSourceProbability M N (by omega) i j
        (fullCellPhaseCandidate M i j a) : Measure
          (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E := by
  let _ : Nonempty (FullCellResidual M) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
  rw [fullCellPhaseMixture_toMeasure]
  unfold fullCellPhaseMixturePMF
  exact uniformOfFintype_bind_real _ E hE

/-- On a deep phase, the single four-source observation is exactly the
normalized selected-source signed law. -/
theorem phaseQuadSourcePMF_deep (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (hNn : N ≤ n) (i j : Fin 2) (a : FixedCellResidual M n) :
    phaseQuadSourcePMF M N (by omega) i j (deepPhaseCandidate M n ((i, j), a)) =
      fixedCellSourcePMF M N n i j a := by
  let cell : QuadCell := quadCellAt (i.val : ℤ) (j.val : ℤ)
  let eval : QuadSources M → AlternatingSource M := fun f => f cell
  have hobs : quadSignedObservation M N (by omega) (i.val : ℤ) (j.val : ℤ)
      (deepPhaseCandidate M n ((i, j), a)) =
      sourceSignedObservation M N (i.val : ℤ) (j.val : ℤ)
        (deepPhaseCandidate M n ((i, j), a)) ∘ eval := by
    funext f
    exact quadSignedObservation_eq_source M N (by omega) (i.val : ℤ) (j.val : ℤ)
      (deepPhaseCandidate M n ((i, j), a))
      (deepCellGood_cellGood hNn (i.val : ℤ) (j.val : ℤ)
        (deepPhaseCandidate M n ((i, j), a))
        (deepPhaseCandidate_deepCellGood hM i j a.1 a.2)) f
  unfold phaseQuadSourcePMF
  rw [hobs]
  calc
    _ = PMF.map (sourceSignedObservation M N (i.val : ℤ) (j.val : ℤ)
          (deepPhaseCandidate M n ((i, j), a)))
          (PMF.map eval (PMF.uniformOfFintype (QuadSources M))) :=
      (PMF.map_comp _ _ _).symm
    _ = fixedCellSourcePMF M N n i j a := by
      rw [show PMF.map eval (PMF.uniformOfFintype (QuadSources M)) =
        PMF.uniformOfFintype (AlternatingSource M) from uniformOfFintype_map_eval cell]
      rfl

/-- Measure-level version of the deep single-phase identification. -/
theorem phaseQuadSourceProbability_deep (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (hNn : N ≤ n) (i j : Fin 2) (a : FixedCellResidual M n) :
    phaseQuadSourceProbability M N (by omega) i j (deepPhaseCandidate M n ((i, j), a)) =
      sourceSignedProbability M N (i.val : ℤ) (j.val : ℤ)
        (deepPhaseCandidate M n ((i, j), a)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (phaseQuadSourcePMF M N (by omega) i j
    (deepPhaseCandidate M n ((i, j), a))).toMeasure = _
  rw [phaseQuadSourcePMF_deep M N n hM hNn i j a]
  exact fixedCellSourcePMF_toMeasure M N n i j a

section ExpectImage

/-- Classical equality is scoped to the generic statement below, so its
literal hypotheses remain unchanged and no phase definition is affected. -/
local instance expectImageDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α

/-- Uniform expectation over a finite type splits into the normalized good
image average and the exact indicator-weighted excluded contribution. -/
lemma expect_image_add_excluded {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (e : κ → ι) (he : Function.Injective e) (F : ι → ℝ) :
    (𝔼 r : ι, F r) = ((Fintype.card κ : ℝ) / (Fintype.card ι : ℝ)) *
      (𝔼 a : κ, F (e a)) +
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ r : ι, if r ∉ Finset.univ.image e then F r else 0 := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : ι => r ∈ Finset.univ.image e) F
  simp only [Finset.sum_filter] at hsplit
  have hfilter : Finset.univ.filter (fun r : ι => r ∈ Finset.univ.image e) =
      Finset.univ.image e := by ext r; simp
  have hgood : (∑ r : ι, if r ∈ Finset.univ.image e then F r else 0) =
      ∑ a : κ, F (e a) := by
    rw [← Finset.sum_filter, hfilter]
    exact Finset.sum_image (fun a ha b hb heq => he heq)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← hsplit, hgood]
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hι : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end ExpectImage

/-- The exact unnormalized excluded-phase event contribution on the full
four-source carrier. -/
noncomputable def excludedCellPhaseContribution (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)) : ℝ :=
  ((M ^ 2 : ℕ) : ℝ)⁻¹ * ∑ a : FullCellResidual M,
    if a ∉ goodFullCellResidualFinset M n hM then
      (phaseQuadSourceProbability M N (by omega) i j
        (fullCellPhaseCandidate M i j a) : Measure
          (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E
    else 0

/-- **Correct good/excluded decomposition of the full-cell law.** No bound for
excluded phases is obtained by pretending that they are good. -/
theorem fullCellPhaseMixture_real_decomposition (M N n : ℕ)
    (hM : 2 * n + 2 ≤ M) (hNn : N ≤ n) (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    (fullCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E =
      fixedCellResidualDensity M n *
        (fixedCellPhaseMixture M N n hM i j : Measure
          (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E +
      excludedCellPhaseContribution M N n hM i j E := by
  let _ : Nonempty (FullCellResidual M) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
  let _ := fixedCellResidualNonempty hM
  let F : FullCellResidual M → ℝ := fun a =>
    (phaseQuadSourceProbability M N (by omega) i j
      (fullCellPhaseCandidate M i j a) : Measure
        (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E
  rw [fullCellPhaseMixture_real M N n hM i j E hE]
  change (𝔼 a : FullCellResidual M, F a) = _
  rw [expect_image_add_excluded (deepResidualEmbedding M n hM)
    (deepResidualEmbedding_injective M n hM) F]
  have hgood : (𝔼 a : FixedCellResidual M n,
      F (deepResidualEmbedding M n hM a)) =
      (fixedCellPhaseMixture M N n hM i j : Measure
        (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E := by
    rw [fixedCellPhaseMixture_real M N n hM i j E hE]
    apply Finset.expect_congr rfl
    intro a _ha
    dsimp [F]
    rw [fullCellPhaseCandidate_deepResidualEmbedding, phaseQuadSourceProbability_deep M N n hM hNn]
  rw [hgood]
  congr 1
  · rw [fixedCellResidualDensity]
    simp only [Fintype.card_prod, Fintype.card_fin, pow_two]
  · simp [F, goodFullCellResidualFinset, excludedCellPhaseContribution, pow_two]

/-- The excluded contribution is nonnegative. -/
lemma excludedCellPhaseContribution_nonneg (M N n : ℕ) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)) :
    0 ≤ excludedCellPhaseContribution M N n hM i j E := by
  unfold excludedCellPhaseContribution
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro a _ha
  split
  · exact measureReal_nonneg
  · exact le_rfl

/-- Event and complement contributions add exactly on each excluded phase,
hence also after averaging. This uses complement on the same phase law. -/
lemma excludedCellPhaseContribution_add_compl (M N n : ℕ)
    (hM : 2 * n + 2 ≤ M) (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    excludedCellPhaseContribution M N n hM i j E +
      excludedCellPhaseContribution M N n hM i j (Set.univ \ E) =
        excludedCellPhaseContribution M N n hM i j Set.univ := by
  unfold excludedCellPhaseContribution
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _ha
  split_ifs
  · simp
  · rw [← compl_eq_univ_sdiff, measureReal_compl hE]
    ring

/-- Consequently, its exact mass is one minus the good residual density. -/
theorem excludedCellPhaseContribution_eq_one_sub (M N n : ℕ)
    (hM : 2 * n + 2 ≤ M) (hNn : N ≤ n) (i j : Fin 2) :
    excludedCellPhaseContribution M N n hM i j Set.univ =
      1 - fixedCellResidualDensity M n := by
  have h := fullCellPhaseMixture_real_decomposition M N n hM hNn i j Set.univ
    MeasurableSet.univ
  have hf : (fullCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real
        Set.univ = 1 := by simp [Measure.real_def]
  have hg : (fixedCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real
        Set.univ = 1 := by simp [Measure.real_def]
  rw [hf, hg, mul_one] at h
  linarith

/-- The eventwise excluded remainder is at most its exact total mass. -/
theorem excludedCellPhaseContribution_le_one_sub (M N n : ℕ)
    (hM : 2 * n + 2 ≤ M) (hNn : N ≤ n) (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    excludedCellPhaseContribution M N n hM i j E ≤
      1 - fixedCellResidualDensity M n := by
  have hsplit := excludedCellPhaseContribution_add_compl M N n hM i j E hE
  have hnon := excludedCellPhaseContribution_nonneg M N n hM i j (Set.univ \ E)
  have huniv := excludedCellPhaseContribution_eq_one_sub M N n hM hNn i j
  rw [huniv] at hsplit
  linarith

lemma fixedCellResidualDensity_nonneg (M n : ℕ) :
    0 ≤ fixedCellResidualDensity M n := by
  unfold fixedCellResidualDensity
  positivity

lemma fixedCellResidualDensity_le_one {M n : ℕ} (hM : 2 * n + 2 ≤ M) :
    fixedCellResidualDensity M n ≤ 1 := by
  have hMpos : 0 < M := by omega
  rw [fixedCellResidualDensity, div_le_one (by positivity)]
  exact_mod_cast Nat.pow_le_pow_left (show M - 2 * n - 1 ≤ M by omega) 2

/-- Comparison of the full-cell law: the good-phase error is weighted by its
actual density and the separate excluded contribution costs its exact mass. -/
theorem fullCellPhaseMixture_dist_largeDiamondLimit_real {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) {M N n k : ℕ}
    (hn : 1 ≤ n) (hNk : N ≤ k) (hkn : k ≤ n) (hM : 2 * n + 2 ≤ M)
    (a₀ : ZMod 3) {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun L => (largeDiamondField L).paddedLaw a₀) atTop (𝓝 π))
    (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    dist ((fullCellPhaseMixture M N n hM i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E)
      ((π : Measure (Lattice → ZMod 3)).real
        (cylinder (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ))) E)) ≤
      fixedCellResidualDensity M n * (((N + 1) ^ 2 : ℕ) * ρ (n - k)) +
        (1 - fixedCellResidualDensity M n) := by
  let d := fixedCellResidualDensity M n
  let A := (fixedCellPhaseMixture M N n hM i j : Measure
    (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E
  let B := excludedCellPhaseContribution M N n hM i j E
  let Q := (π : Measure (Lattice → ZMod 3)).real
    (cylinder (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ))) E)
  have hdecomp := fullCellPhaseMixture_real_decomposition M N n hM (hNk.trans hkn) i j E hE
  change dist ((fullCellPhaseMixture M N n hM i j : Measure
    (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E) Q ≤ _
  rw [hdecomp]
  change dist (d * A + B) Q ≤ d * (((N + 1) ^ 2 : ℕ) * ρ (n - k)) + (1 - d)
  have hgood : dist A Q ≤ ((N + 1) ^ 2 : ℕ) * ρ (n - k) := by
    exact fixedCellPhaseMixture_dist_largeDiamondLimit_real S hn hNk hkn hM a₀ hπ i j E hE
  have hd0 : 0 ≤ d := fixedCellResidualDensity_nonneg M n
  have hd1 : d ≤ 1 := fixedCellResidualDensity_le_one hM
  have hA0 : 0 ≤ A := measureReal_nonneg
  have hA1 : A ≤ 1 := measureReal_le_one
  have hB0 : 0 ≤ B := excludedCellPhaseContribution_nonneg M N n hM i j E
  have hBd : B ≤ 1 - d :=
    excludedCellPhaseContribution_le_one_sub M N n hM (hNk.trans hkn) i j E hE
  have hQ0 : 0 ≤ Q := measureReal_nonneg
  have hQ1 : Q ≤ 1 := measureReal_le_one
  have hmid : dist (d * A + B) (d * Q + B) = d * dist A Q := by
    rw [Real.dist_eq, Real.dist_eq]
    have heq : d * A + B - (d * Q + B) = d * (A - Q) := by ring
    rw [heq, abs_mul, abs_of_nonneg hd0]
  have hshift : dist (d * Q + B) (d * Q + (1 - d) * Q) =
      dist B ((1 - d) * Q) := by
    rw [Real.dist_eq, Real.dist_eq]
    congr 1
    ring
  have hbad : dist B ((1 - d) * Q) ≤ 1 - d := by
    rw [Real.dist_eq, abs_le]
    constructor
    · nlinarith
    · nlinarith
  calc
    dist (d * A + B) Q = dist (d * A + B) (d * Q + (1 - d) * Q) := by
      apply congrArg (dist (d * A + B))
      ring
    _ ≤ dist (d * A + B) (d * Q + B) + dist (d * Q + B) (d * Q + (1 - d) * Q) :=
      dist_triangle _ _ _
    _ = d * dist A Q + dist B ((1 - d) * Q) := by rw [hmid, hshift]
    _ ≤ d * (((N + 1) ^ 2 : ℕ) * ρ (n - k)) + (1 - d) :=
      add_le_add (mul_le_mul_of_nonneg_left hgood hd0) hbad

end

end SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell
