import SquareIce.Probability.RaySpinkaActualInitialDomains
import SquareIce.Probability.RaySpinkaDiamondLimit
import SquareIce.Probability.RaySpinkaSourceProcessEstimate

set_option warningAsError true
set_option autoImplicit false

/-!
# A proper full-plane limit from protected finite histories

Whole-region comparisons at successively larger fixed source domains make every
finite-cylinder marginal Cauchy.  Compactness then constructs one proper
full-plane law.  At each observation scale, the actual retained finite history
is passed through its second large-domain resampling.  No limiting law or
whole-region disagreement bound is assumed in the final theorem.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess.HistoryLimit

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.SecondLargeDomain
open SquareIce.RaySpinka.SecondLargeDomain.Client
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.InitialLoopPosterior
open LoopGeometry

noncomputable section

/-- The actual smaller diamond is eventually strictly included in the actual
larger diamond, with every nearest neighbour retained. -/
private lemma eventually_strict_small_large (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, StrictColoringDomainInclusion
      (sourceSmallDiamond (8 * k)).enclosed (sourceLargeDiamond 0 n).enclosed := by
  apply eventually_atTop.mpr
  refine ⟨k, ?_⟩
  intro n hn
  change StrictColoringDomainInclusion (diamond (2 * ((8 * k) / 8)))
    (diamond (2 * (0 + n + 2)))
  have hdiv : (8 * k) / 8 = k := by omega
  rw [hdiv]
  simp only [zero_add]
  exact strictColoringDomainInclusion_diamond (by omega)

/-- The geometry and conditional estimates for one retained exploration. -/
structure ProtectedHistoryInput
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : @Measure Ω (inferInstance : MeasurableSpace Ω)) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    {v : Lattice} (prime : ℕ → Ω → Option (Finset Lattice))
    (success : ℕ → Ω → Prop)
    (colors : Ω → (Lattice → ZMod 3) × (Lattice → ZMod 3))
    (C₀ r q L : ℕ) (C c b : ℝ) : Prop where
  commonAgreement : ∀ᵐ ω ∂μ, ∀ i D, success i ω → prime i ω = some D →
    ∀ z ∈ D, (colors ω).1 z = (colors ω).2 z
  scaleMonotone : ∀ i ω,
    sourceScale v (prime (i + 1) ω) ≤ sourceScale v (prime i ω)
  initialEnclosure : ∀ ω, ∃ D, prime 0 ω = some D ∧
    vertexBox v (2 ^ (q + L)) ⊆ D
  initialThreshold : C₀ * r ≤ 2 ^ q
  lossMeasurable : ∀ i, StronglyMeasurable[ℱ (i + 1)]
    (fun ω => (sourceLoss v prime i ω : ℝ))
  conditionalDecrement : ∀ i, ∀ᵐ ω ∂(μ.trim (ℱ.le i)), ∀ u : ℕ,
    (condExpKernel (mΩ := inferInstance) μ (ℱ i) ω).real
      {ω' | 2 * u + 1 ≤ sourceLoss v prime i ω'} ≤ C * Real.exp (-c * u)
  successMeasurable : ∀ n j, j ≤ n → MeasurableSet[ℱ n] {ω | success j ω}
  gateMeasurable : ∀ n j, j ≤ n →
    MeasurableSet[ℱ n] {ω | DyadicScaleGate v C₀ r (prime j ω)}
  twoAttempt : ∀ j, ∀ᵐ ω ∂(μ.restrict
      (protectedNonSuccessEvent v prime success C₀ r (2 * j))),
    b ≤ (condExpKernel (mΩ := inferInstance) μ (ℱ (2 * j)) ω).real
      {ω' | protectedTau success (2 * (j + 1)) ω' ≤ 2 * (j + 1)}

/-- The canonical protected proof turns the literal history inputs into the
whole-observation estimate.  This is a theorem, not a field of the input. -/
private theorem disagreement_le_of_protectedHistoryInput
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : @Measure Ω (inferInstance : MeasurableSpace Ω)) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    {v : Lattice} {prime : ℕ → Ω → Option (Finset Lattice)}
    {success : ℕ → Ω → Prop}
    {colors : Ω → (Lattice → ZMod 3) × (Lattice → ZMod 3)}
    {I : Finset Lattice} {C₀ r q L rObs t : ℕ}
    {C c theta b epsilon K : ℝ}
    (H : ProtectedHistoryInput (v := v) μ ℱ prime success colors C₀ r q L C c b)
    (hI : I ⊆ vertexBox v r)
    (hC₀ : 1 ≤ C₀) (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (hC : 1 ≤ C) (hc : 0 < c) (hθ : 0 < theta) (hθc : theta < c / 4)
    (hb0 : 0 < b) (hb1 : b < 1) (hepsilon : 0 < epsilon)
    (hepsM : epsilon * Real.log (1 + (2 * C * Real.exp c) * theta /
      (c / 4 - theta)) ≤ theta / 2)
    (hscale : -Real.log ((rObs : ℝ) / t) / Real.log 2 ≤ (L : ℝ) + K) :
    μ.real {ω | colors ω ∈ interiorDisagreement I} ≤
      protectedPowerConstant theta b epsilon K *
        ((rObs : ℝ) / t) ^ protectedPowerAlpha theta b epsilon := by
  have h := measureReal_finalDisagreement_le_power_after_initial_steps_of_ae_agreement
    (initialSteps := 0) (ell := (L : ℝ)) hI H.commonAgreement H.scaleMonotone
    H.initialEnclosure H.initialThreshold le_rfl H.lossMeasurable hC hc hθ hθc
    H.conditionalDecrement H.successMeasurable H.gateMeasurable
    (by
      intro j
      let bound (i n : ℕ) : Prop :=
        ∀ᵐ ω ∂(μ.restrict (protectedNonSuccessEvent v prime success C₀ r i)),
          b ≤ (condExpKernel (mΩ := inferInstance) μ (ℱ i) ω).real
            {ω' | protectedTau success n ω' ≤ n}
      change bound (0 + 2 * j) (0 + 2 * (j + 1))
      rw [Nat.zero_add, Nat.zero_add]
      exact H.twoAttempt j) hC₀ hrObs hrt hb0 hb1
    hepsilon hepsM (Nat.cast_nonneg _) hscale
  simpa only [pow_zero, one_mul, protectedPowerConstant] using h

/-- Reindex one finite history after a finite prefix.  Eventual strict
inclusion, exterior factorization and protected estimates therefore suffice;
the limit and both marginals are unchanged. -/
private theorem nonempty_coupling_of_eventualActualHistory
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSingletonClass (Ω n)]
    (D : ℕ → Finset Lattice) (E : Finset Lattice)
    [∀ n, MeasurableSpace (Coloring (squareLatticeModel (D n) 0 1))]
    [∀ n, MeasurableSingletonClass (Coloring (squareLatticeModel (D n) 0 1))]
    [MeasurableSpace (Coloring (squareLatticeModel E 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel E 0 1))]
    (law : ∀ n, PMF (Ω n))
    (f : ∀ n, Ω n → Coloring (squareLatticeModel (D n) 0 1))
    (g : ∀ n, Ω n → Coloring (squareLatticeModel E 0 1))
    (hf : ∀ n, (law n).map (f n) =
      squareLatticeUniformLaw (D n) (by decide : (0 : ZMod 3) ≠ 1))
    (hDE : ∀ᶠ n in atTop, StrictColoringDomainInclusion E (D n))
    (μ : ProbabilityMeasure ProperColoring) (C : Set Lattice)
    (I : Finset Lattice) (ε : ℝ)
    (hμ : Tendsto (fun n => extendedColoringProbability (D n)) atTop (𝓝 μ))
    (hD : ∀ z : Lattice, ∀ᶠ n in atTop, z ∈ D n)
    (hind : ∀ᶠ n in atTop, ∀ (u : (↥((D n : Set Lattice) \ C) → ZMod 3) → ℝ)
        (w : Coloring (squareLatticeModel E 0 1) → ℝ),
      Coupling.expect (law n) (fun ω =>
        u (fun z => extendColor (D n) (f n ω) z.1) * w (g n ω)) =
      Coupling.expect (law n) (fun ω => u (fun z => extendColor (D n) (f n ω) z.1)) *
        Coupling.expect (law n) (fun ω => w (g n ω)))
    (hbound : ∀ᶠ n in atTop, (law n).toMeasure.real {ω |
      (extendColor (D n) (f n ω), extendColor E (g n ω)) ∈
        interiorDisagreement I} ≤ ε) :
    Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ C) I (2 * ε)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hDE.and (hind.and hbound))
  let D' : ℕ → Finset Lattice := fun n => D (n + N)
  let law' : ∀ n, PMF (Ω (n + N)) := fun n => law (n + N)
  let f' : ∀ n, Ω (n + N) → Coloring (squareLatticeModel (D' n) 0 1) :=
    fun n => f (n + N)
  let g' : ∀ n, Ω (n + N) → Coloring (squareLatticeModel E 0 1) := fun n => g (n + N)
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  let _ : ∀ n, Nonempty (Coloring (squareLatticeModel (D' n) 0 1)) := fun n =>
    squareLatticeColoringNonempty _ (by decide : (0 : ZMod 3) ≠ 1)
  apply nonempty_properInteriorExteriorCoupling_of_actualFiniteHistory
    D' E (fun n => (hN (n + N) (by omega)).1) law' f' g'
    (fun n => hf (n + N)) μ C I ε
  · exact hμ.comp hshift
  · intro z
    exact hshift.eventually (hD z)
  · intro n
    exact (hN (n + N) (by omega)).2.1
  · exact Filter.Eventually.of_forall fun n => (hN (n + N) (by omega)).2.2

/-- From the finite history laws at separated scales we construct a proper
full-plane limit and the whole-region couplings. The loss budget uses the
initial width at each pair of scales. At bounded ratios we use the independent
product of the limiting law. -/
theorem exists_properLimit_and_protectedHistoryCouplings
    {Ω : ℕ → ℕ → ℕ → Type*}
    [∀ ρ k n, Fintype (Ω ρ k n)] [∀ ρ k n, MeasurableSpace (Ω ρ k n)]
    [∀ ρ k n, MeasurableSingletonClass (Ω ρ k n)]
    [∀ ρ k n, StandardBorelSpace (Ω ρ k n)]
    (law : ∀ ρ k n, PMF (Ω ρ k n))
    (f : ∀ ρ k n, Ω ρ k n → Coloring
      (squareLatticeModel (sourceLargeDiamond 0 n).enclosed 0 1))
    (g : ∀ ρ k n, Ω ρ k n → Coloring
      (squareLatticeModel (sourceSmallDiamond (8 * k)).enclosed 0 1))
    [∀ n, MeasurableSpace (Coloring
      (squareLatticeModel (sourceLargeDiamond 0 n).enclosed 0 1))]
    [∀ n, MeasurableSingletonClass (Coloring
      (squareLatticeModel (sourceLargeDiamond 0 n).enclosed 0 1))]
    [∀ k, MeasurableSpace (Coloring
      (squareLatticeModel (sourceSmallDiamond (8 * k)).enclosed 0 1))]
    [∀ k, MeasurableSingletonClass (Coloring
      (squareLatticeModel (sourceSmallDiamond (8 * k)).enclosed 0 1))]
    (hf : ∀ ρ k n, (law ρ k n).map (f ρ k n) =
      squareLatticeUniformLaw (sourceLargeDiamond 0 n).enclosed
        (by decide : (0 : ZMod 3) ≠ 1))
    (hg : ∀ ρ k n, (law ρ k n).map (g ρ k n) =
      squareLatticeUniformLaw (sourceSmallDiamond (8 * k)).enclosed
        (by decide : (0 : ZMod 3) ≠ 1))
    (ℱ : ∀ ρ k n, Filtration ℕ (inferInstance : MeasurableSpace (Ω ρ k n)))
    (prime : ∀ ρ k n, ℕ → Ω ρ k n → Option (Finset Lattice))
    (success : ∀ ρ k n, ℕ → Ω ρ k n → Prop)
    (S : ℕ → Set Lattice) (v : Lattice)
    {C₀ : ℕ} {C c theta b epsilon : ℝ}
    (hind : ∀ ρ k, 0 < ρ → 128 * (C₀ * ρ) ≤ k → ∀ᶠ n in atTop,
      ∀ (u : (↥(((sourceLargeDiamond 0 n).enclosed : Set Lattice) \ S k) → ZMod 3) → ℝ)
        (w : Coloring (squareLatticeModel (sourceSmallDiamond (8 * k)).enclosed 0 1) → ℝ),
      Coupling.expect (law ρ k n) (fun ω =>
        u (fun z => extendColor (sourceLargeDiamond 0 n).enclosed (f ρ k n ω) z.1) *
          w (g ρ k n ω)) =
      Coupling.expect (law ρ k n) (fun ω =>
        u (fun z => extendColor (sourceLargeDiamond 0 n).enclosed (f ρ k n ω) z.1)) *
      Coupling.expect (law ρ k n) (fun ω => w (g ρ k n ω)))
    (hdata : ∀ ρ k, 0 < ρ → 128 * (C₀ * ρ) ≤ k →
      let q := Nat.clog 2 (C₀ * (ρ + 1))
      let L := Nat.log 2 (k / 16) - q
      ∀ᶠ n in atTop,
        ProtectedHistoryInput (v := v) (law ρ k n).toMeasure (ℱ ρ k n)
          (prime ρ k n) (success ρ k n)
          (fun ω => (extendColor (sourceLargeDiamond 0 n).enclosed (f ρ k n ω),
            extendColor (sourceSmallDiamond (8 * k)).enclosed (g ρ k n ω)))
          C₀ ρ q L C c b)
    (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hθ : 0 < theta) (hθc : theta < c / 4)
    (hb0 : 0 < b) (hb1 : b < 1) (hepsilon : 0 < epsilon)
    (hepsM : epsilon * Real.log (1 + (2 * C * Real.exp c) * theta /
      (c / 4 - theta)) ≤ theta / 2) :
    let α := protectedPowerAlpha theta b epsilon
    let K := Real.log (128 * (C₀ : ℝ)) / Real.log 2
    let A := max (2 * protectedPowerConstant theta b epsilon K) ((128 * (C₀ : ℝ)) ^ α)
    ∃ μ : ProbabilityMeasure ProperColoring,
      Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ) ∧
      0 < α ∧ 0 < A ∧
      ∀ ρ, 0 < ρ →
        (∀ k : ℕ, ρ ≤ k → ∀ I : Finset Lattice, (I : Set Lattice) ⊆ vertexBox v ρ →
          Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ S k) I
            (A * ((ρ : ℝ) / k) ^ α))) ∧
        Tendsto (fun k : ℕ => A * ((ρ : ℝ) / k) ^ α) atTop (𝓝 0) := by
  classical
  dsimp only
  let α := protectedPowerAlpha theta b epsilon
  let K := Real.log (128 * (C₀ : ℝ)) / Real.log 2
  let P := protectedPowerConstant theta b epsilon K
  let A := max (2 * P) ((128 * (C₀ : ℝ)) ^ α)
  let D : ℕ → Finset Lattice := fun n => (sourceLargeDiamond 0 n).enclosed
  let E : ℕ → Finset Lattice := fun k => (sourceSmallDiamond (8 * k)).enclosed
  let δ : ℕ → ℕ → ℝ := fun ρ k => P * ((ρ : ℝ) / k) ^ α
  have hα : 0 < α := protectedPowerAlpha_pos hθ hb0 hb1 hepsilon
  have hC₀pos : 0 < (C₀ : ℝ) := by exact_mod_cast (show 0 < C₀ by omega)
  have hA : 0 < A :=
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) hC₀pos) α).trans_le (le_max_right _ _)
  have hδ : ∀ ρ, 0 < ρ → Tendsto (δ ρ) atTop (𝓝 0) := by
    intro ρ _hρ
    exact tendsto_protectedRate (P := P) hα ρ
  have hfailure (I : Finset Lattice) {ρ k : ℕ} (hρ : 0 < ρ)
      (hlarge : 128 * (C₀ * ρ) ≤ k)
      (hI : (I : Set Lattice) ⊆ vertexBox v ρ) : ∀ᶠ n in atTop,
        (law ρ k n).toMeasure.real {ω |
          (extendColor (D n) (f ρ k n ω), extendColor (E k) (g ρ k n ω)) ∈
            interiorDisagreement I} ≤ δ ρ k := by
    have hCρ : ρ ≤ C₀ * ρ := by simpa using Nat.mul_le_mul_right ρ hC₀
    have hk : ρ ≤ k := by omega
    let q := Nat.clog 2 (C₀ * (ρ + 1))
    let L := Nat.log 2 (k / 16) - q
    have hgeometry : k ≤ 128 * (C₀ * ρ) * 2 ^ L :=
      (sourceScaleParameters C₀ ρ k hC₀ hρ hlarge).2.2
    have hlog : -Real.log ((ρ : ℝ) / k) / Real.log 2 ≤ (L : ℝ) + K :=
      sourceScale_log_ratio hC₀ hρ (hρ.trans_le hk) hgeometry
    filter_upwards [hdata ρ k hρ hlarge] with n H
    exact disagreement_le_of_protectedHistoryInput (law ρ k n).toMeasure (ℱ ρ k n)
      H hI hC₀ hρ hk hC hc hθ hθc hb0 hb1 hepsilon hepsM hlog
  have hlimit : ∃ μ : ProbabilityMeasure ProperColoring,
      Tendsto (fun n => extendedColoringProbability (D n)) atTop (𝓝 μ) := by
    apply exists_properLargeLawLimit_of_comparisons D E v δ hδ
    intro I F ρ hρ hI
    filter_upwards [eventually_ge_atTop (128 * (C₀ * ρ))] with k hk
    filter_upwards [hfailure I hρ hk hI] with n hn
    exact (rawCylinder_dist_le_history (D n) (E k) (law ρ k n) (f ρ k n) (g ρ k n)
      (hf ρ k n) (hg ρ k n) I F).trans hn
  obtain ⟨μ, hμ⟩ := hlimit
  refine ⟨μ, hμ, hα, hA, ?_⟩
  intro ρ hρ
  constructor
  · intro k hk I hI
    have hp : 0 ≤ ((ρ : ℝ) / k) ^ α :=
      Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    by_cases hlarge : 128 * (C₀ * ρ) ≤ k
    · obtain ⟨Q⟩ := nonempty_coupling_of_eventualActualHistory
        D (E k) (law ρ k) (f ρ k) (g ρ k) (hf ρ k) (eventually_strict_small_large k)
        μ (S k) I (δ ρ k) hμ (sourceLargeDiamond_exhausts 0)
        (hind ρ k hρ hlarge) (hfailure I hρ hlarge hI)
      have hle : 2 * δ ρ k ≤ A * ((ρ : ℝ) / k) ^ α := by
        rw [show 2 * δ ρ k = (2 * P) * ((ρ : ℝ) / k) ^ α by simp only [δ, mul_assoc]]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp
      exact ⟨⟨Q.law, Q.map_fst, Q.map_snd, Q.independent, Q.disagreement_le.trans hle⟩⟩
    · have hsmall := one_le_small_sourceScale_power (C₀ := C₀) hρ (hρ.trans_le hk)
        hα.le (le_of_lt (Nat.lt_of_not_ge hlarge))
      have hle : 1 ≤ A * ((ρ : ℝ) / k) ^ α :=
        hsmall.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
      have hone : ((μ.prod μ : ProbabilityMeasure _) : Measure _).real
          (properInteriorDisagreement I) ≤ 1 := measureReal_le_one
      refine ⟨{ law := μ.prod μ
                map_fst := by
                  simp only [ProbabilityMeasure.toMeasure_prod, Measure.map_fst_prod,
                    measure_univ, one_smul]
                map_snd := by
                  simp only [ProbabilityMeasure.toMeasure_prod, Measure.map_snd_prod,
                    measure_univ, one_smul]
                independent := ?_
                disagreement_le := hone.trans hle }⟩
      exact ProbabilityTheory.indepFun_prod
        (μ := (μ : Measure ProperColoring)) (ν := (μ : Measure ProperColoring))
        (X := fun (ω : ProperColoring) (z : ↥(Set.univ \ S k)) => ω.1 z.1) (Y := id)
        (measurable_pi_lambda _ fun z => (measurable_pi_apply z.1).comp measurable_subtype_coe)
        measurable_id
  · exact tendsto_protectedRate (P := A) hα ρ

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess.HistoryLimit
