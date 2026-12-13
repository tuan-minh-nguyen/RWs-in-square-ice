import Mathlib.MeasureTheory.Order.Group.Lattice
import SquareIce.Components.Signs.FullPlaneActualSignStationarity
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Exhaustion of the actual finite-cylinder sign model

The radius cutoffs in `FullPlaneActualSignStationarity` are monotone and, on
its finite-component good event, exhaust every finite component cylinder.  This
file proves the corresponding almost-sure convergence, an extended-real
monotone energy limit, and dominated `Lp`/variance limits under an explicit
second-moment hypothesis on the sum of the absolute component potentials.
No finiteness or moment assumption is made for infinite components: their
potential remains zero.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators ENNReal NNReal Topology
open Finset MeasureTheory ProbabilityTheory Filter

namespace SquareIce
namespace ComponentBandBridge
namespace AEActualBandData

open Components ComponentTranslation InfiniteVolume

noncomputable section

variable {D : StationaryModel} {ι : Type*} [DecidableEq ι]
  (B : AEActualBandData D ι)

/-- The complete finite-cylinder signed random variable.  Infinite components
still contribute zero through `componentPotentialOrZero`. -/
noncomputable def fullCylinder (s : Finset ι) (x : Lattice) :
    Environment × (s → Bool) → ℝ :=
  fun z => ComponentSigns.band Finset.univ
    (fun c => (componentPotentialOrZero (normalizedHeight z.1)
      (B.seed c.1) x : ℝ)) z.2

/-- The complete finite-cylinder variable lifted to the projective sign law. -/
noncomputable def restrictedFull (s : Finset ι) (x : Lattice) :
    Environment × (ι → Bool) → ℝ :=
  fun z => B.fullCylinder s x (z.1, s.restrict z.2)

/-- The complete conditional sign energy of the finite component cylinder. -/
noncomputable def fullEnergy (s : Finset ι) (x : Lattice)
    (ω : Environment) : ℝ :=
  ∑ c : s, (componentPotentialOrZero (normalizedHeight ω)
    (B.seed c.1) x : ℝ) ^ 2

/-- A single pointwise dominating function for every radius cutoff and for the
complete finite-cylinder variable. -/
noncomputable def cylinderDominant (s : Finset ι) (x : Lattice) :
    Environment × (s → Bool) → ℝ :=
  fun z => ∑ c : s, |(componentPotentialOrZero (normalizedHeight z.1)
    (B.seed c.1) x : ℝ)|

/-- The dominating function lifted to the projective sign law. -/
noncomputable def restrictedDominant (s : Finset ι) (x : Lattice) :
    Environment × (ι → Bool) → ℝ :=
  fun z => B.cylinderDominant s x (z.1, s.restrict z.2)

lemma isCutoffActiveAt_mono {R L : ℝ} (hRL : R ≤ L) (i : ι) (ω : Environment)
    (h : B.IsCutoffActiveAt i R ω) : B.IsCutoffActiveAt i L ω := by
  obtain ⟨hC, hr⟩ := h
  exact ⟨hC, hr.trans hRL⟩

/-- Radius cutoffs are nested on the actual finite-component events. -/
lemma cutoffComponents_subset {R L : ℝ} (hRL : R ≤ L) (s : Finset ι)
    (ω : Environment) : B.cutoffComponents s R ω ⊆ B.cutoffComponents s L ω := by
  classical
  intro c hc
  exact (B.mem_cutoffComponents s L ω).2
    (B.isCutoffActiveAt_mono hRL c.1 ω
      ((B.mem_cutoffComponents s R ω).1 hc))

/-- On a good cylinder, every sufficiently large radius retains every
component.  This is finite-pointwise stabilization, not a moment assertion. -/
lemma eventually_cutoffComponents_eq_univ (s : Finset ι) {ω : Environment}
    (hgood : B.GoodCylinder s ω) :
    ∀ᶠ L : ℝ in atTop, B.cutoffComponents s L ω = Finset.univ := by
  classical
  have hactive : ∀ᶠ L : ℝ in atTop, ∀ c : s,
      B.IsCutoffActiveAt c.1 L ω := by
    rw [Filter.eventually_all]
    intro c
    exact (eventually_ge_atTop
      (dualRadius (normalizedHeight ω) (B.seed c.1) (hgood c))).mono
        (fun L hL => ⟨hgood c, hL⟩)
  filter_upwards [hactive] with L hL
  apply Finset.eq_univ_iff_forall.2
  intro c
  exact (B.mem_cutoffComponents s L ω).2 (hL c)

lemma cutoffComponents_eq_univ_of_mem (s : Finset ι) {ω : Environment}
    (hgood : B.GoodCylinder s ω) :
    ∃ N : ℝ, ∀ L ≥ N, B.cutoffComponents s L ω = Finset.univ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (B.eventually_cutoffComponents_eq_univ s hgood)
  exact ⟨N, hN⟩

/-- The finite signed cutoff stabilizes to its complete finite-cylinder value
at every good environment and every sign vector. -/
lemma tendsto_cylinderCutoff_of_good (s : Finset ι) {ω : Environment}
    (hgood : B.GoodCylinder s ω) (x : Lattice) (ε : s → Bool) :
    Tendsto (fun L : ℝ => B.cylinderCutoff s L x (ω, ε)) atTop
      (𝓝 (B.fullCylinder s x (ω, ε))) := by
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [B.eventually_cutoffComponents_eq_univ s hgood] with L hL
  unfold cylinderCutoff fullCylinder
  rw [hL]

/-- The retained conditional energy likewise stabilizes to the literal full
finite-cylinder energy. -/
lemma tendsto_cutoffEnergy_of_good (s : Finset ι) {ω : Environment}
    (hgood : B.GoodCylinder s ω) (x : Lattice) :
    Tendsto (fun L : ℝ => B.cutoffEnergy s L x ω) atTop
      (𝓝 (B.fullEnergy s x ω)) := by
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [B.eventually_cutoffComponents_eq_univ s hgood] with L hL
  unfold cutoffEnergy fullEnergy
  rw [hL]

lemma cutoffEnergy_eq_sum (s : Finset ι) (L : ℝ) (x : Lattice)
    (ω : Environment) :
    B.cutoffEnergy s L x ω = ∑ c : s,
      if c ∈ B.cutoffComponents s L ω then
        (componentPotentialOrZero (normalizedHeight ω) (B.seed c.1) x : ℝ) ^ 2
      else 0 := by
  classical
  simp [cutoffEnergy, cutoffComponents, Finset.sum_filter]

lemma measurable_fullCylinder (s : Finset ι) (x : Lattice) :
    Measurable (B.fullCylinder s x) := by
  classical
  change Measurable (fun z => B.fullCylinder s x z)
  unfold fullCylinder ComponentSigns.band
  apply Finset.measurable_sum
  intro c _hc
  have hp : Measurable (fun z : Environment × (s → Bool) =>
      (componentPotentialOrZero (normalizedHeight z.1) (B.seed c.1) x : ℝ)) :=
    Int.cast_continuous.measurable.comp
      ((measurable_componentPotentialOrZero (B.seed c.1) x).comp measurable_fst)
  have he : Measurable (fun z : Environment × (s → Bool) => z.2 c) :=
    (measurable_pi_apply c).comp measurable_snd
  exact hp.mul ((measurable_of_finite
    (fun b : Bool => ComponentSigns.spin b)).comp he)

lemma measurable_restrictedFull (s : Finset ι) (x : Lattice) :
    Measurable (B.restrictedFull s x) :=
  (B.measurable_fullCylinder s x).comp (by fun_prop)

lemma measurable_cutoffEnergy (s : Finset ι) (L : ℝ) (x : Lattice) :
    Measurable (B.cutoffEnergy s L x) := by
  classical
  change Measurable (fun ω => B.cutoffEnergy s L x ω)
  simp only [B.cutoffEnergy_eq_sum]
  apply Finset.measurable_sum
  intro c _hc
  have hc : MeasurableSet {ω | c ∈ B.cutoffComponents s L ω} :=
    B.measurableSet_mem_cutoffComponents s L c
  apply Measurable.ite hc
  · exact (Int.cast_continuous.measurable.comp
      (measurable_componentPotentialOrZero (B.seed c.1) x)).pow_const 2
  · exact measurable_const

lemma measurable_fullEnergy (s : Finset ι) (x : Lattice) :
    Measurable (B.fullEnergy s x) := by
  classical
  unfold fullEnergy
  apply Finset.measurable_sum
  intro c _hc
  exact (Int.cast_continuous.measurable.comp
    (measurable_componentPotentialOrZero (B.seed c.1) x)).pow_const 2

lemma measurable_cylinderDominant (s : Finset ι) (x : Lattice) :
    Measurable (B.cylinderDominant s x) := by
  classical
  change Measurable (fun z => B.cylinderDominant s x z)
  unfold cylinderDominant
  apply Finset.measurable_sum
  intro c _hc
  exact (Int.cast_continuous.measurable.comp
    ((measurable_componentPotentialOrZero (B.seed c.1) x).comp measurable_fst)).abs

lemma measurable_restrictedDominant (s : Finset ι) (x : Lattice) :
    Measurable (B.restrictedDominant s x) :=
  (B.measurable_cylinderDominant s x).comp (by fun_prop)

lemma cylinderDominant_nonneg (s : Finset ι) (x : Lattice)
    (z : Environment × (s → Bool)) : 0 ≤ B.cylinderDominant s x z := by
  classical
  unfold cylinderDominant
  positivity

lemma restrictedDominant_nonneg (s : Finset ι) (x : Lattice)
    (z : Environment × (ι → Bool)) : 0 ≤ B.restrictedDominant s x z :=
  B.cylinderDominant_nonneg s x (z.1, s.restrict z.2)

/-- The explicit absolute-potential sum dominates every cutoff, uniformly in
`L`, even off the good event. -/
lemma abs_cylinderCutoff_le_cylinderDominant (s : Finset ι) (L : ℝ)
    (x : Lattice) (z : Environment × (s → Bool)) :
    |B.cylinderCutoff s L x z| ≤ B.cylinderDominant s x z := by
  classical
  rw [B.cylinderCutoff_eq_sum]
  unfold cylinderDominant
  calc
    _ ≤ ∑ c : s, |if c ∈ B.cutoffComponents s L z.1 then
        (componentPotentialOrZero (normalizedHeight z.1) (B.seed c.1) x : ℝ) *
          ComponentSigns.spin (z.2 c) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _hc
      split_ifs <;> simp [abs_mul, ComponentSigns.spin_abs]

lemma abs_fullCylinder_le_cylinderDominant (s : Finset ι) (x : Lattice)
    (z : Environment × (s → Bool)) :
    |B.fullCylinder s x z| ≤ B.cylinderDominant s x z := by
  classical
  unfold fullCylinder ComponentSigns.band cylinderDominant
  calc
    _ ≤ ∑ c : s, |(componentPotentialOrZero (normalizedHeight z.1)
        (B.seed c.1) x : ℝ) * ComponentSigns.spin (z.2 c)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _hc
      simp [abs_mul, ComponentSigns.spin_abs]

lemma abs_restrictedCutoff_le_restrictedDominant (s : Finset ι) (L : ℝ)
    (x : Lattice) (z : Environment × (ι → Bool)) :
    |B.restrictedCutoff s L x z| ≤ B.restrictedDominant s x z :=
  B.abs_cylinderCutoff_le_cylinderDominant s L x (z.1, s.restrict z.2)

lemma abs_restrictedFull_le_restrictedDominant (s : Finset ι) (x : Lattice)
    (z : Environment × (ι → Bool)) :
    |B.restrictedFull s x z| ≤ B.restrictedDominant s x z :=
  B.abs_fullCylinder_le_cylinderDominant s x (z.1, s.restrict z.2)

lemma cutoffEnergy_mono (s : Finset ι) {R L : ℝ} (hRL : R ≤ L)
    (x : Lattice) (ω : Environment) :
    B.cutoffEnergy s R x ω ≤ B.cutoffEnergy s L x ω := by
  classical
  unfold cutoffEnergy
  exact Finset.sum_le_sum_of_subset_of_nonneg (B.cutoffComponents_subset hRL s ω)
    (fun _ _ _ => sq_nonneg _)

lemma fullEnergy_nonneg (s : Finset ι) (x : Lattice) (ω : Environment) :
    0 ≤ B.fullEnergy s x ω := by
  classical
  unfold fullEnergy
  positivity

lemma ae_tendsto_cylinderCutoff (s : Finset ι) (x : Lattice) :
    ∀ᵐ z ∂environmentCylinderMeasure D s,
      Tendsto (fun L : ℝ => B.cylinderCutoff s L x z) atTop
        (𝓝 (B.fullCylinder s x z)) := by
  have hgood : ∀ᵐ z ∂environmentCylinderMeasure D s,
      B.GoodCylinder s z.1 := by
    exact MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (B.ae_goodCylinder s)
  filter_upwards [hgood] with z hz
  exact B.tendsto_cylinderCutoff_of_good s hz x z.2

lemma ae_tendsto_restrictedCutoff (s : Finset ι) (x : Lattice) :
    ∀ᵐ z ∂environmentJointMeasure D ι,
      Tendsto (fun L : ℝ => B.restrictedCutoff s L x z) atTop
        (𝓝 (B.restrictedFull s x z)) := by
  have hgood : ∀ᵐ z ∂environmentJointMeasure D ι,
      B.GoodCylinder s z.1 := by
    exact MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (B.ae_goodCylinder s)
  filter_upwards [hgood] with z hz
  exact B.tendsto_cylinderCutoff_of_good s hz x (s.restrict z.2)

lemma ae_tendsto_cutoffEnergy (s : Finset ι) (x : Lattice) :
    ∀ᵐ ω ∂D.π, Tendsto (fun L : ℝ => B.cutoffEnergy s L x ω) atTop
      (𝓝 (B.fullEnergy s x ω)) := by
  filter_upwards [B.ae_goodCylinder s] with ω hgood
  exact B.tendsto_cutoffEnergy_of_good s hgood x

section Dominated

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- One real-valued `Lp` dominator gives uniform integrability for an arbitrary
family, with no restriction on its index set. -/
lemma unifIntegrable_of_memLp_dominates {κ : Type*} {p : ℝ≥0∞}
    {f : κ → α → ℝ} {F : α → ℝ} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hF : MemLp F p μ) (hfF : ∀ i, ∀ᵐ a ∂μ, ‖f i a‖ ≤ F a) :
    UnifIntegrable f p μ := by
  intro ε hε
  obtain ⟨δ, hδ, hFδ⟩ := hF.eLpNorm_indicator_le hp hp' hε
  refine ⟨δ, hδ, fun i t ht hμt => (eLpNorm_mono_ae_real ?_).trans (hFδ t ht hμt)⟩
  filter_upwards [hfF i] with a ha
  by_cases hat : a ∈ t
  · simpa only [Set.indicator_of_mem hat] using ha
  · simp [Set.indicator_of_notMem hat]

/-- Dominated `Lp` convergence along the full real cutoff filter.  The proof
reduces the countably generated filter to sequences and applies the ordinary
uniform-integrability convergence theorem along each sequence. -/
lemma tendsto_eLpNorm_atTop_of_memLp_dominates {p : ℝ≥0∞}
    [IsFiniteMeasure μ] {f : ℝ → α → ℝ} {G F : α → ℝ}
    (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : ∀ L, AEStronglyMeasurable (f L) μ) (hGmeas : AEStronglyMeasurable G μ)
    (hF : MemLp F p μ) (hfF : ∀ L, ∀ᵐ a ∂μ, ‖f L a‖ ≤ F a)
    (hGF : ∀ᵐ a ∂μ, ‖G a‖ ≤ F a)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun L => f L a) atTop (𝓝 (G a))) :
    Tendsto (fun L => eLpNorm (f L - G) p μ) atTop (𝓝 0) := by
  have hG : MemLp G p μ := hF.mono' hGmeas hGF
  apply tendsto_of_seq_tendsto
  intro u hu
  have hui : UnifIntegrable (fun n => f (u n)) p μ :=
    unifIntegrable_of_memLp_dominates hp hp' hF (fun n => hfF (u n))
  have hlim' : ∀ᵐ a ∂μ, Tendsto (fun n => f (u n) a) atTop (𝓝 (G a)) := by
    filter_upwards [hlim] with a ha
    exact ha.comp hu
  change Tendsto (fun n => eLpNorm (f (u n) - G) p μ) atTop (𝓝 0)
  exact tendsto_Lp_finite_of_tendsto_ae hp hp' (fun n => hf (u n)) hG hui hlim'

end Dominated

/-- No moment hypothesis is needed for this extended-real monotone limit. -/
theorem tendsto_lintegral_cutoffEnergy (s : Finset ι) (x : Lattice) :
    Tendsto (fun n : ℕ => ∫⁻ ω,
      ENNReal.ofReal (B.cutoffEnergy s (n : ℝ) x ω) ∂D.π) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (B.fullEnergy s x ω) ∂D.π)) := by
  apply lintegral_tendsto_of_tendsto_of_monotone
  · intro n
    exact (ENNReal.measurable_ofReal.comp
      (B.measurable_cutoffEnergy s (n : ℝ) x)).aemeasurable
  · filter_upwards with ω
    intro m n hmn
    apply ENNReal.ofReal_le_ofReal
    apply B.cutoffEnergy_mono s (R := (m : ℝ)) (L := (n : ℝ)) _ x ω
    exact_mod_cast hmn
  · filter_upwards [B.ae_tendsto_cutoffEnergy s x] with ω hω
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (hω.comp tendsto_natCast_atTop_atTop)

/-- Transport the cylinder dominator to the projective sign law using the
exact restriction measure, not an asserted change of measure. -/
lemma memLp_restrictedDominant_of_memLp {p : ℝ≥0∞} (s : Finset ι)
    (x : Lattice)
    (hD : MemLp (B.cylinderDominant s x) p (environmentCylinderMeasure D s)) :
    MemLp (B.restrictedDominant s x) p (environmentJointMeasure D ι) := by
  let r : Environment × (ι → Bool) → Environment × (s → Bool) :=
    fun z => (z.1, s.restrict z.2)
  have hr : Measurable r := by fun_prop
  have hmap : MemLp (B.cylinderDominant s x) p
      (Measure.map r (environmentJointMeasure D ι)) := by
    rw [map_restrict_environmentJointMeasure D s]
    exact hD
  change MemLp (B.cylinderDominant s x ∘ r) p (environmentJointMeasure D ι)
  exact hmap.comp_of_map hr.aemeasurable

/-- Dominated `Lp` convergence for the literal finite-sign cylinder. -/
theorem tendsto_eLpNorm_cylinderCutoff {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (s : Finset ι) (x : Lattice)
    (hD : MemLp (B.cylinderDominant s x) p (environmentCylinderMeasure D s)) :
    Tendsto (fun L : ℝ => eLpNorm
      (B.cylinderCutoff s L x - B.fullCylinder s x) p
        (environmentCylinderMeasure D s)) atTop (𝓝 0) := by
  apply tendsto_eLpNorm_atTop_of_memLp_dominates hp hp'
    (fun L => (B.measurable_cylinderCutoff s L x).aestronglyMeasurable)
    (B.measurable_fullCylinder s x).aestronglyMeasurable hD
  · intro L
    exact ae_of_all _ (fun z => by
      simpa only [Real.norm_eq_abs] using
        B.abs_cylinderCutoff_le_cylinderDominant s L x z)
  · exact ae_of_all _ (fun z => by
      simpa only [Real.norm_eq_abs] using B.abs_fullCylinder_le_cylinderDominant s x z)
  · exact B.ae_tendsto_cylinderCutoff s x

/-- The same dominated `Lp` limit under the full arbitrary-index sign law. -/
theorem tendsto_eLpNorm_restrictedCutoff {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (s : Finset ι) (x : Lattice)
    (hD : MemLp (B.cylinderDominant s x) p (environmentCylinderMeasure D s)) :
    Tendsto (fun L : ℝ => eLpNorm
      (B.restrictedCutoff s L x - B.restrictedFull s x) p
        (environmentJointMeasure D ι)) atTop (𝓝 0) := by
  have hDJ := B.memLp_restrictedDominant_of_memLp s x hD
  apply tendsto_eLpNorm_atTop_of_memLp_dominates hp hp'
    (fun L => (B.measurable_restrictedCutoff s L x).aestronglyMeasurable)
    (B.measurable_restrictedFull s x).aestronglyMeasurable hDJ
  · intro L
    exact ae_of_all _ (fun z => by
      simpa only [Real.norm_eq_abs] using
        B.abs_restrictedCutoff_le_restrictedDominant s L x z)
  · exact ae_of_all _ (fun z => by
      simpa only [Real.norm_eq_abs] using B.abs_restrictedFull_le_restrictedDominant s x z)
  · exact B.ae_tendsto_restrictedCutoff s x

/-- The complete conditional fair-sign average vanishes on every environment. -/
theorem expect_fullCylinder (s : Finset ι) (x : Lattice) (ω : Environment) :
    (𝔼 ε : s → Bool, B.fullCylinder s x (ω, ε)) = 0 := by
  unfold fullCylinder
  exact ComponentSigns.expect_band_zero Finset.univ
    (fun c : s => (componentPotentialOrZero (normalizedHeight ω)
      (B.seed c.1) x : ℝ))

/-- The complete conditional second moment is exactly the full component
energy, including the zero contributions of infinite components. -/
theorem expect_fullCylinder_sq (s : Finset ι) (x : Lattice) (ω : Environment) :
    (𝔼 ε : s → Bool, (B.fullCylinder s x (ω, ε)) ^ 2) =
      B.fullEnergy s x ω := by
  classical
  simpa only [fullCylinder, fullEnergy, pow_two, Finset.inter_self] using
    ComponentSigns.expect_band_mul (Finset.univ : Finset s) Finset.univ
      (fun c => (componentPotentialOrZero (normalizedHeight ω)
        (B.seed c.1) x : ℝ))
      (fun c => (componentPotentialOrZero (normalizedHeight ω)
        (B.seed c.1) x : ℝ))

/-- The dominator places the complete cylinder variable in the same `Lp`
space. -/
lemma memLp_fullCylinder {p : ℝ≥0∞} (s : Finset ι) (x : Lattice)
    (hD : MemLp (B.cylinderDominant s x) p (environmentCylinderMeasure D s)) :
    MemLp (B.fullCylinder s x) p (environmentCylinderMeasure D s) := by
  apply hD.mono' (B.measurable_fullCylinder s x).aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    simpa only [Real.norm_eq_abs] using B.abs_fullCylinder_le_cylinderDominant s x z)

lemma memLp_restrictedFull {p : ℝ≥0∞} (s : Finset ι) (x : Lattice)
    (hD : MemLp (B.cylinderDominant s x) p (environmentCylinderMeasure D s)) :
    MemLp (B.restrictedFull s x) p (environmentJointMeasure D ι) := by
  have hDJ := B.memLp_restrictedDominant_of_memLp s x hD
  apply hDJ.mono' (B.measurable_restrictedFull s x).aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    simpa only [Real.norm_eq_abs] using B.abs_restrictedFull_le_restrictedDominant s x z)

/-- The complete finite-cylinder random variable remains centered under the
full environment/projective-sign law. -/
theorem integral_restrictedFull (s : Finset ι) (x : Lattice)
    (hD : MemLp (B.cylinderDominant s x) 2 (environmentCylinderMeasure D s)) :
    (∫ z, B.restrictedFull s x z ∂environmentJointMeasure D ι) = 0 := by
  have hrestrict : Measurable (fun z : Environment × (ι → Bool) =>
      (z.1, s.restrict z.2)) := by fun_prop
  have hfull : Integrable (B.fullCylinder s x) (environmentCylinderMeasure D s) :=
    (B.memLp_fullCylinder s x hD).integrable (by norm_num)
  calc
    _ = ∫ w, B.fullCylinder s x w ∂environmentCylinderMeasure D s := by
      rw [← map_restrict_environmentJointMeasure D s]
      exact (integral_map hrestrict.aemeasurable
        (B.measurable_fullCylinder s x).aestronglyMeasurable).symm
    _ = ∫ ω, ∫ ε, B.fullCylinder s x (ω, ε) ∂finiteSignMeasure s ∂D.π := by
      exact integral_prod _ hfull
    _ = 0 := by
      simp_rw [integral_finiteSignMeasure]
      apply integral_eq_zero_of_ae
      exact ae_of_all _ (fun ω => by
        simpa only [Pi.zero_apply] using B.expect_fullCylinder s x ω)

/-- Exact full second moment; this is not an assumed upper bound. -/
theorem integral_restrictedFull_sq (s : Finset ι) (x : Lattice)
    (hD : MemLp (B.cylinderDominant s x) 2 (environmentCylinderMeasure D s)) :
    (∫ z, (B.restrictedFull s x z) ^ 2 ∂environmentJointMeasure D ι) =
      ∫ ω, B.fullEnergy s x ω ∂D.π := by
  have hrestrict : Measurable (fun z : Environment × (ι → Bool) =>
      (z.1, s.restrict z.2)) := by fun_prop
  have hfullsq : Integrable (fun z => (B.fullCylinder s x z) ^ 2)
      (environmentCylinderMeasure D s) := (B.memLp_fullCylinder s x hD).integrable_sq
  calc
    _ = ∫ w, (B.fullCylinder s x w) ^ 2 ∂environmentCylinderMeasure D s := by
      rw [← map_restrict_environmentJointMeasure D s]
      exact (integral_map hrestrict.aemeasurable
        ((B.measurable_fullCylinder s x).pow_const 2).aestronglyMeasurable).symm
    _ = ∫ ω, ∫ ε, (B.fullCylinder s x (ω, ε)) ^ 2
        ∂finiteSignMeasure s ∂D.π := by
      exact integral_prod _ hfullsq
    _ = _ := by
      simp_rw [integral_finiteSignMeasure]
      apply integral_congr_ae
      exact ae_of_all _ (B.expect_fullCylinder_sq s x)

/-- Literal full finite-cylinder variance, with no normalization or surrogate
energy inserted. -/
theorem variance_restrictedFull (s : Finset ι) (x : Lattice)
    (hD : MemLp (B.cylinderDominant s x) 2 (environmentCylinderMeasure D s)) :
    variance (B.restrictedFull s x) (environmentJointMeasure D ι) =
      ∫ ω, B.fullEnergy s x ω ∂D.π := by
  rw [variance_of_integral_eq_zero
    (B.measurable_restrictedFull s x).aemeasurable
    (B.integral_restrictedFull s x hD), B.integral_restrictedFull_sq s x hD]

/-- Dominated convergence of the actual joint second moments along the real
radius filter. -/
theorem tendsto_integral_restrictedCutoff_sq (s : Finset ι) (x : Lattice)
    (hD : MemLp (B.cylinderDominant s x) 2 (environmentCylinderMeasure D s)) :
    Tendsto (fun L : ℝ => ∫ z, (B.restrictedCutoff s L x z) ^ 2
      ∂environmentJointMeasure D ι) atTop
      (𝓝 (∫ z, (B.restrictedFull s x z) ^ 2 ∂environmentJointMeasure D ι)) := by
  have hDJ := B.memLp_restrictedDominant_of_memLp s x hD
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z => (B.restrictedDominant s x z) ^ 2)
  · exact Filter.Eventually.of_forall (fun L =>
      ((B.measurable_restrictedCutoff s L x).pow_const 2).aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun L => ae_of_all _ (fun z => by
      rw [norm_pow]
      gcongr
      simpa only [Real.norm_eq_abs] using
        B.abs_restrictedCutoff_le_restrictedDominant s L x z))
  · exact hDJ.integrable_sq
  · filter_upwards [B.ae_tendsto_restrictedCutoff s x] with z hz
    exact hz.pow 2

/-- Under the same explicit second-moment input, the real environment-energy
integrals converge.  The extended-real version above needs no such input. -/
theorem tendsto_integral_cutoffEnergy (s : Finset ι) (x : Lattice)
    (hD : MemLp (B.cylinderDominant s x) 2 (environmentCylinderMeasure D s)) :
    Tendsto (fun L : ℝ => ∫ ω, B.cutoffEnergy s L x ω ∂D.π) atTop
      (𝓝 (∫ ω, B.fullEnergy s x ω ∂D.π)) := by
  simpa only [B.integral_restrictedCutoff_sq,
    B.integral_restrictedFull_sq s x hD] using
      B.tendsto_integral_restrictedCutoff_sq s x hD

/-- Literal cutoff variances converge to the complete finite-cylinder
variance under the stated (and otherwise unproved) second-moment hypothesis. -/
theorem tendsto_variance_restrictedCutoff (s : Finset ι) (x : Lattice)
    (hD : MemLp (B.cylinderDominant s x) 2 (environmentCylinderMeasure D s)) :
    Tendsto (fun L : ℝ => variance (B.restrictedCutoff s L x)
      (environmentJointMeasure D ι)) atTop
      (𝓝 (variance (B.restrictedFull s x) (environmentJointMeasure D ι))) := by
  simpa only [B.variance_restrictedCutoff, B.variance_restrictedFull s x hD] using
    B.tendsto_integral_cutoffEnergy s x hD

end
end AEActualBandData
end ComponentBandBridge
end SquareIce
