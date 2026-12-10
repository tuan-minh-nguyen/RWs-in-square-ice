import SquareIce.Probability.RaySpinkaCitedLocalMixing
import SquareIce.Probability.RaySpinkaWholeInteriorTranslation
import SquareIce.Probability.RaySpinkaWholeInteriorCovariance
import SquareIce.Probability.RaySpinkaProtectedWholeBoxGeometry
import SquareIce.InfiniteVolume.PhaseConditioning
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Proposition 3.12 on the checkerboard-augmented square-ice law. We use
the Ray–Spinka finite exploration inputs and finite local mixing, and retain
the full exterior arrow field and all observables in `L^q`, `q > 2`. -/

set_option autoImplicit false
set_option warningAsError true

open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Set

namespace SquareIce.RaySpinka

open SquareIce InfiniteVolume PhaseAugmented TorusLimit TorusLimit.M7
open FiniteNativeLawBridge
open ProtectedIteration ProtectedIteration.SourceProcess
open NativeCellCovariance NativeColoringCoupling CenteredWholeInteriorCoupling
open WholeInteriorLimit WholeInteriorPower

noncomputable section

private def productColoringCoupling (μ : ProbabilityMeasure ProperColoring)
    (S : Set Lattice) (I : Finset Lattice) {ε : ℝ} (hε : 1 ≤ ε) :
    ProperInteriorExteriorCoupling μ S I ε where
  law := μ.prod μ
  map_fst := by
    simp only [ProbabilityMeasure.toMeasure_prod, Measure.map_fst_prod, measure_univ, one_smul]
  map_snd := by
    simp only [ProbabilityMeasure.toMeasure_prod, Measure.map_snd_prod, measure_univ, one_smul]
  independent := indepFun_prod (measurable_pi_lambda _ fun _ =>
    (measurable_pi_apply _).comp measurable_subtype_coe) measurable_id
  disagreement_le := measureReal_le_one.trans hε

private theorem exists_centered_couplings_of_RaySpinka
    (D : StationaryModel)
    (hlim : Filter.Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n))
      Filter.atTop (𝓝 (shiftedColoringLaw ⟨D.π, inferInstance⟩)))
    {C₀ : ℕ} {C c b : ℝ} (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ t n, 16 ≤ t → ∃ N, Nonempty (RaySpinkaExploration t n N C₀ C c b)) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ (a : Lattice) (r t : ℝ), 1 ≤ r → 2 * r ≤ t →
      Nonempty (ProperInteriorExteriorCoupling (shiftedColoringLaw ⟨D.π, inferInstance⟩)
        (outsideColorCube a (⌊t⌋₊ - 1)) (observationColorSupport a ⌊r⌋₊)
        (A * (r / t) ^ α)) := by
  obtain ⟨α, A, hα, hA, hcouple⟩ := exists_properColoringCoupling_of_RaySpinka
    (shiftedColoringLaw ⟨D.π, inferInstance⟩) hlim hC₀ hC hc hb hb₁ hexplore
  let B : ℝ := 8 * 128 * C₀
  let A' := max (A * (8 : ℝ) ^ α) (B ^ α)
  refine ⟨α, A', hα, (by positivity : 0 < A * (8 : ℝ) ^ α).trans_le (le_max_left _ _), ?_⟩
  intro a r t hr ht
  let R := ⌊r⌋₊
  let T := ⌊t⌋₊
  have hr₀ : 0 < r := by linarith
  have hT : 2 ≤ T := by
    apply Nat.le_floor
    norm_num
    linarith
  have ht₀ : 0 < t := by linarith
  have hT₀ : 0 < ((T - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < T - 1 by omega)
  have hRr : ((R + 1 : ℕ) : ℝ) ≤ 2 * r := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ r by linarith)]
  have hTt : t ≤ 4 * ((T - 1 : ℕ) : ℝ) := by
    have hT' : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have ht' : t < (T : ℝ) + 1 := Nat.lt_floor_add_one t
    rw [Nat.cast_sub (show 1 ≤ T by omega), Nat.cast_one]
    linarith
  by_cases hbig : 128 * (C₀ * (R + 1)) ≤ T - 1
  · obtain ⟨p⟩ := hcouple (R + 1) (T - 1) (by omega) hbig
    have hsubset : observationColorSupport 0 R ⊆ vertexBox 0 (R + 1) := by
      rw [vertexBox_eq_colorCube]
      exact arrowObservationBox_biUnion_arrowColorSupport_subset_colorCube_succ 0 R
    have hratio : ((R + 1 : ℕ) : ℝ) / (T - 1 : ℕ) ≤ 8 * (r / t) := by
      apply (div_le_iff₀ hT₀).mpr
      calc
        _ ≤ 2 * r := hRr
        _ = 2 * (r / t) * t := by rw [mul_assoc, div_mul_cancel₀ _ ht₀.ne']
        _ ≤ 2 * (r / t) * (4 * ((T - 1 : ℕ) : ℝ)) := by gcongr
        _ = _ := by ring
    have hp : A * (((R + 1 : ℕ) : ℝ) / (T - 1 : ℕ)) ^ α ≤ A' * (r / t) ^ α := by
      calc
        _ ≤ A * (8 * (r / t)) ^ α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hratio hα.le) hA.le
        _ = (A * (8 : ℝ) ^ α) * (r / t) ^ α := by
          rw [Real.mul_rpow (by norm_num : 0 ≤ (8 : ℝ)) (by positivity), mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hext : Set.univ \ (↑(vertexBox 0 (T - 1)) : Set Lattice) =
        outsideColorCube 0 (T - 1) := by
      rw [outsideColorCube_eq_univ_diff, vertexBox_eq_colorCube]
    rw [hext] at p
    let p' : ProperInteriorExteriorCoupling (shiftedColoringLaw ⟨D.π, inferInstance⟩)
        (outsideColorCube 0 (T - 1)) (observationColorSupport 0 R) (A' * (r / t) ^ α) :=
      { law := p.law
        map_fst := p.map_fst
        map_snd := p.map_snd
        independent := p.independent
        disagreement_le := by
          refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (p.disagreement_le.trans hp)
          intro z hz
          obtain ⟨x, hx, hne⟩ := mem_properInteriorDisagreement_iff.mp hz
          exact mem_properInteriorDisagreement_iff.mpr ⟨x, hsubset hx, hne⟩ }
    exact ⟨ProperInteriorExteriorCoupling.translateZeroTo (Rext := T) a
      (measurePreserving_nativeColorTranslate_shiftedColoringLaw ⟨D.π, inferInstance⟩ (-a) (D.stationary (-a))) p'⟩
  · have hsmall : ((T - 1 : ℕ) : ℝ) ≤ 128 * (C₀ : ℝ) * (↑(R + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show T - 1 ≤ 128 * C₀ * (R + 1) by
        rw [Nat.mul_assoc]
        exact (lt_of_not_ge hbig).le)
    have hgeom : t ≤ B * r := by
      calc
        t ≤ 4 * ((T - 1 : ℕ) : ℝ) := hTt
        _ ≤ 4 * (128 * (C₀ : ℝ) * (↑(R + 1 : ℕ) : ℝ)) := by gcongr
        _ ≤ 4 * (128 * (C₀ : ℝ) * (2 * r)) := by gcongr
        _ = B * r := by dsimp [B]; ring
    have hbase : 1 ≤ B * (r / t) := by rw [← mul_div_assoc, le_div_iff₀ ht₀, one_mul]; exact hgeom
    have hrate : 1 ≤ A' * (r / t) ^ α := by
      calc
        _ ≤ (B * (r / t)) ^ α := Real.one_le_rpow hbase hα.le
        _ = B ^ α * (r / t) ^ α := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact ⟨productColoringCoupling (shiftedColoringLaw ⟨D.π, inferInstance⟩) _ _ hrate⟩

/-- Arrows at the specified vertices, with the checkerboard phase. -/
def phaseArrowObservation (V : Set Lattice) (ω : PhaseAugmented.Ω) :
    Phase × (↥{j : Axis × Lattice | j.2 ∈ V} → ℤ) :=
  (ω.2, fun j => arrow j.1.1 ω.1 j.1.2)

private theorem measurable_phaseArrowObservation (V : Set Lattice) :
    Measurable (phaseArrowObservation V) :=
  measurable_snd.prodMk (measurable_pi_lambda _ fun j =>
    (measurable_arrow j.1.1 j.1.2).comp measurable_fst)

/-- The conditional `L^q` covariance bound of Proposition 3.12. We interpret
each real-radius lattice box using its integer part. -/
def ConditionalLocalMixing (D : StationaryModel) : Prop :=
  let μ := law D
  ∃ α : ℝ, 0 < α ∧ ∀ q : ℝ, 2 < q → ∃ Cq : ℝ, 0 < Cq ∧
    ∀ (a : Lattice) (r t : ℝ), 1 ≤ r → 2 * r ≤ t →
    ∀ (F G : PhaseAugmented.Ω → ℝ),
    Measurable[MeasurableSpace.comap (phaseArrowObservation (colorCube a ⌊r⌋₊)) inferInstance] F →
    Measurable[MeasurableSpace.comap (phaseArrowObservation (outsideColorCube a ⌊t⌋₊))
      inferInstance] G →
    MemLp F (ENNReal.ofReal q) μ → MemLp G (ENNReal.ofReal q) μ →
    ∀ᵐ ω ∂μ,
      |μ[F * G | phaseSigma] ω - μ[F | phaseSigma] ω * μ[G | phaseSigma] ω| ≤
      Cq * (μ[(fun η => |F η| ^ q) | phaseSigma] ω) ^ (1 / q) *
        (μ[(fun η => |G η| ^ q) | phaseSigma] ω) ^ (1 / q) * (r / t) ^ (α * (1 - 2 / q))

/-- Using the finite source exploration, we prove the conditional covariance
bound after passing to the full-plane colouring law. -/
theorem exists_conditional_covariance_of_RaySpinka
    (D : StationaryModel)
    (hlim : Filter.Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n))
      Filter.atTop (𝓝 (shiftedColoringLaw ⟨D.π, inferInstance⟩)))
    {C₀ : ℕ} {C c b : ℝ} (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ t n, 16 ≤ t → ∃ N, Nonempty (RaySpinkaExploration t n N C₀ C c b)) : ConditionalLocalMixing D := by
  unfold ConditionalLocalMixing
  obtain ⟨α, A, hα, hA, hcouple⟩ := exists_centered_couplings_of_RaySpinka
    D hlim hC₀ hC hc hb hb₁ hexplore
  refine ⟨α, hα, fun q hq => ⟨2 * A ^ (1 - 2 / q), by positivity, ?_⟩⟩
  intro a r t hr ht F G hF hG hFp hGp
  let R := ⌊r⌋₊
  let T := ⌊t⌋₊
  let J := arrowObservationBox a R
  let V := outsideColorCube a T
  let W := outsideColorCube a (T - 1)
  obtain ⟨p⟩ := hcouple a r t hr ht
  obtain ⟨f, hf, hfdef⟩ := hF.exists_eq_measurable_comp
  obtain ⟨g, hg, hgdef⟩ := hG.exists_eq_measurable_comp
  have hr₀ : 0 < r := by linarith
  have ht₀ : 0 < t := by linarith
  have hT : 1 ≤ T := by
    apply Nat.le_floor
    norm_num
    linarith
  have hsupp (j : Axis × Lattice) (hj : j ∈ J) :
      j.2 ∈ observationColorSupport a R ∧ j.2 - arrowPrevious j.1 ∈ observationColorSupport a R :=
    ⟨Finset.mem_biUnion.mpr ⟨j, hj, mem_arrowColorSupport_self j⟩,
      Finset.mem_biUnion.mpr ⟨j, hj, mem_arrowColorSupport_previous j⟩⟩
  let extIndex (j : ↥{j : Axis × Lattice | j.2 ∈ V}) : ↥(Set.univ \ arrowUnsupportedBy W) :=
    ⟨j.1, mem_retained_arrows_of_not_mem_colorCube hT j.2⟩
  have hμ : Measure.map environmentOfColoring (shiftedColoringLaw ⟨D.π, inferInstance⟩ : Measure ProperColoring) = D.π :=
    congrArg ProbabilityMeasure.toMeasure (anchoredEnvironmentLaw_shiftedColoringLaw ⟨D.π, inferInstance⟩)
  have hq₀ : 0 < q := by linarith
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq.le
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq2
  have hqne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq₀).ne'
  have hnorm (s : Phase) (X : PhaseAugmented.Ω → ℝ)
      (hX : MemLp X (ENNReal.ofReal q) (law D)) :
      lpNorm (fun z => X (z, s)) (ENNReal.ofReal q) D.π =
        (∫ z, |X (z, s)| ^ q ∂D.π) ^ (1 / q) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hqne ENNReal.ofReal_ne_top
      (memLp_phase_section D hX s).1, ENNReal.toReal_ofReal hq₀.le, one_div]
    simp only [Real.norm_eq_abs]
  have hcov (s : Phase) :
      |(∫ z, F (z, s) * G (z, s) ∂D.π) - (∫ z, F (z, s) ∂D.π) * (∫ z, G (z, s) ∂D.π)| ≤
        2 * A ^ (1 - 2 / q) * (∫ z, |F (z, s)| ^ q ∂D.π) ^ (1 / q) *
          (∫ z, |G (z, s)| ^ q ∂D.π) ^ (1 / q) * (r / t) ^ (α * (1 - 2 / q)) := by
    let Ge (v : ↥(Set.univ \ arrowUnsupportedBy W) → ℤ) := g (s, fun j => v (extIndex j))
    have hGe : Measurable Ge := hg.comp (measurable_const.prodMk
      (measurable_pi_lambda _ fun j => measurable_pi_apply (extIndex j)))
    have hGdef (z : Environment) : G (z, s) = Ge (fun j => arrow j.1.1 z j.1.2) := by
      exact congrFun hgdef (z, s)
    have hFm : Measurable (fun z : Environment => F (z, s)) :=
      (hF.mono (measurable_phaseArrowObservation _).comap_le le_rfl).comp measurable_prodMk_right
    have hloc (x y : Environment) (hxy : ∀ j ∈ J, arrow j.1 x j.2 = arrow j.1 y j.2) :
        F (x, s) = F (y, s) := by
      rw [hfdef]
      apply congrArg f
      apply Prod.ext
      · rfl
      · funext j
        exact hxy j.1 (Finset.mem_product.mpr ⟨Finset.mem_univ _, j.2⟩)
    simpa only [hnorm s F hFp, hnorm s G hGp] using
      abs_covariance_le_of_properInteriorExteriorCoupling_q_power D _ hμ W _ J _ hsupp p
        (fun z => F (z, s)) (fun z => G (z, s)) Ge hGe hGdef hFm hq hA.le
        (by positivity : 0 ≤ r / t) (memLp_phase_section D hFp s)
        (memLp_phase_section D hGp s) hloc (le_refl (A * (r / t) ^ α))
  have hprod : Integrable (F * G) (law D) :=
    (hFp.mono_exponent hq2).integrable_mul (hGp.mono_exponent hq2)
  have hmoment (X : PhaseAugmented.Ω → ℝ) (hX : MemLp X (ENNReal.ofReal q) (law D)) :
      Integrable (fun z => |X z| ^ q) (law D) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq₀.le] using
      hX.integrable_norm_rpow hqne ENNReal.ofReal_ne_top
  filter_upwards [condExp_phase_eq D hprod, condExp_phase_eq D (hFp.integrable hq1),
    condExp_phase_eq D (hGp.integrable hq1), condExp_phase_eq D (hmoment F hFp),
    condExp_phase_eq D (hmoment G hGp)] with ω hfg hf' hg' hFq hGq
  rw [hfg, hf', hg', hFq, hGq]
  exact hcov ω.2

end
end SquareIce.RaySpinka
