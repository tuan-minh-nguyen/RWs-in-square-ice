import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Weak convergence from restrictions to bounded time intervals

We suppose that a point outside a closed set is separated from the
restrictions of the set on every sufficiently large interval. Testing
the restricted laws on the closures of the restricted sets, we prove
the closed-set inequality for the full paths.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace SquareIce.FullPlaneWalk.QuenchedJ1

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {F : ℕ → Type*} [∀ n, TopologicalSpace (F n)] [∀ n, MeasurableSpace (F n)]
    [∀ n, BorelSpace (F n)]

/-- We choose measurable versions of all the restrictions simultaneously,
modifying the full path on one null set. -/
private lemma aemeasurable_of_restrictions {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → E} (r : ∀ n, E → F n)
    (hclosed : ∀ A : Set E, IsClosed A → ∀ x, x ∉ A →
      ∀ᶠ n in atTop, r n x ∉ closure (r n '' A))
    (h : ∀ n, AEMeasurable (fun z => r n (Y z)) μ) : AEMeasurable Y μ := by
  classical
  choose g hg he using h
  have hall : ∀ᵐ z ∂μ, ∀ n, r n (Y z) = g n z := ae_all_iff.mpr he
  obtain ⟨N, hsub, hN, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  let Z := N.piecewise (fun _ => Y z₀) Y
  have hr (n : ℕ) : Measurable (fun z => r n (Z z)) := by
    have heq : (fun z => r n (Z z)) = N.piecewise (fun _ => r n (Y z₀)) (g n) := by
      funext z
      by_cases hz : z ∈ N
      · simp [Z, hz]
      have hp : ∀ m, r m (Y z) = g m z := by
        by_contra hbad
        exact hz (hsub hbad)
      simp [Z, hz, hp n]
    rw [heq]
    exact measurable_const.piecewise hN (hg n)
  refine ⟨Z, measurable_of_isClosed fun A hA => ?_, ?_⟩
  · have heq : Z ⁻¹' A = ⋂ n, (fun z => r n (Z z)) ⁻¹' closure (r n '' A) := by
      ext z
      rw [mem_iInter]
      constructor
      · exact fun hz n => subset_closure ⟨Z z, hz, rfl⟩
      · intro hz
        by_contra hbad
        obtain ⟨n, hn⟩ := (hclosed A hA (Z z) hbad).exists
        exact hn (hz n)
    rw [heq]
    exact MeasurableSet.iInter fun n => hr n isClosed_closure.measurableSet
  · filter_upwards [show ∀ᵐ z ∂μ, z ∉ N by simpa [ae_iff] using hzero] with z hz
    simp [Z, hz]

/-- If the restrictions eventually separate each point from each closed
set not containing it, convergence in distribution of every restriction
suffices for convergence in distribution on the full space. -/
theorem tendstoInDistribution_of_restrictions
    {ι Ω Ξ : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [∀ n, HasOuterApproxClosed (F n)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {Y : ι → Ω → E} {W : Ξ → E} (r : ∀ n, E → F n)
    (hclosed : ∀ A : Set E, IsClosed A → ∀ x, x ∉ A →
      ∀ᶠ n in atTop, r n x ∉ closure (r n '' A))
    (h : ∀ n, TendstoInDistribution (fun i z => r n (Y i z)) l
      (fun z => r n (W z)) (fun _ => μ) ν) :
    TendstoInDistribution Y l W (fun _ => μ) ν := by
  have hY (i) : AEMeasurable (Y i) μ :=
    aemeasurable_of_restrictions r hclosed (fun n => (h n).forall_aemeasurable i)
  have hW : AEMeasurable W ν :=
    aemeasurable_of_restrictions r hclosed (fun n => (h n).aemeasurable_limit)
  refine ⟨hY, hW, ?_⟩
  apply tendsto_of_forall_isClosed_limsup_le'
  intro A hA
  let D (n : ℕ) := closure (r n '' A)
  let C (k : ℕ) := ⋃ n, ⋃ (_ : k ≤ n), (fun z => r n (W z)) ⁻¹' D n
  have hm (k) : NullMeasurableSet (C k) ν := by
    exact NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ =>
      (h n).aemeasurable_limit.nullMeasurableSet_preimage isClosed_closure.measurableSet
  have hanti : Antitone C := by
    intro i j hij
    apply iUnion_mono
    exact fun n => iUnion_subset fun hn => subset_iUnion_of_subset (hij.trans hn) Subset.rfl
  change limsup (fun i => (μ.map (Y i)) A) l ≤ (ν.map W) A
  rw [Measure.map_apply_of_aemeasurable hW hA.measurableSet]
  refine le_trans (b := ν (⋂ k, C k)) ?_ ?_
  · rw [hanti.measure_iInter hm ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun n => ?_
    have hD : IsClosed (D n) := isClosed_closure
    have hu : limsup (fun i => (μ.map (fun z => r n (Y i z))) (D n)) l ≤
        (ν.map (fun z => r n (W z))) (D n) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (h n).tendsto hD
    refine le_trans (limsup_le_limsup ?_) (hu.trans ?_)
    · filter_upwards with i
      rw [Measure.map_apply_of_aemeasurable (hY i) hA.measurableSet,
        Measure.map_apply_of_aemeasurable ((h n).forall_aemeasurable i) hD.measurableSet]
      exact measure_mono fun z hz => subset_closure ⟨Y i z, hz, rfl⟩
    · rw [Measure.map_apply_of_aemeasurable (h n).aemeasurable_limit hD.measurableSet]
      exact measure_mono (subset_iUnion_of_subset n (subset_iUnion_of_subset le_rfl Subset.rfl))
  · apply measure_mono
    intro z hz
    by_contra hbad
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hclosed A hA (W z) hbad)
    obtain ⟨n, hn⟩ := mem_iUnion.mp (mem_iInter.mp hz k)
    obtain ⟨hkn, hzn⟩ := mem_iUnion.mp hn
    exact hk n hkn hzn

end SquareIce.FullPlaneWalk.QuenchedJ1
