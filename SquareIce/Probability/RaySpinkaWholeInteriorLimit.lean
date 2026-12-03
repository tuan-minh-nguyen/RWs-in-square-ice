/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaProperLimitIdentification

/-!
# Whole-interior disagreement in the full-plane limiting coupling

The older `LimitCoupling.ExteriorCoupling` retains one estimate per coordinate.
This module retains the single probability of disagreement somewhere in a
fixed finite interior.  No sum over that interior and no pointwise rate is
used.  Product compactness and the generated-process independence argument are
reused from `RaySpinkaLimitCoupling`; the only new weak-limit input is that the
finite disagreement event is clopen.

The proper-colouring lift uses the two exact marginal supports and the
measurable inverse of the closed subtype embedding.  It does not choose proper
extensions of arbitrary raw configurations and takes no intersection over
lattice coordinates.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal Topology

namespace SquareIce.RaySpinka.WholeInteriorLimit

open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7
open SquareIce.RaySpinka LimitCoupling NativeColoringCoupling NativeCellCovariance

noncomputable section
set_option warningAsError true

/-- Disagreement somewhere in a finite observation region.  This is literally
`CovarianceL4.finiteDisagreement`, the event consumed by the existing
covariance estimates. -/
def interiorDisagreement {ι A : Type*} (I : Finset ι) :
    Set ((ι → A) × (ι → A)) := CovarianceL4.finiteDisagreement I

@[simp] theorem mem_interiorDisagreement_iff {ι A : Type*} {I : Finset ι}
    {z : (ι → A) × (ι → A)} :
    z ∈ interiorDisagreement I ↔ ∃ v ∈ I, z.1 v ≠ z.2 v := by
  simp [interiorDisagreement, CovarianceL4.finiteDisagreement,
    LimitCoupling.disagreementAt]

/-- A fixed finite-interior disagreement event is clopen in the cylinder
topology.  Finiteness, rather than compactness of the observation alphabet
alone, is essential here. -/
theorem isClopen_interiorDisagreement {ι A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (I : Finset ι) : IsClopen (interiorDisagreement (A := A) I) := by
  unfold interiorDisagreement CovarianceL4.finiteDisagreement
  exact isClopen_biUnion_finset fun v _hv => isClopen_disagreementAt (A := A) v

/-- The limiting coupling required by the manuscript's finite-to-full-plane
step: exact full-field marginals, independence of the retained first exterior
from the whole second field, and one bound for the whole interior event. -/
structure InteriorExteriorCoupling {ι A : Type*} [Countable ι] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (μ ν : ProbabilityMeasure (ι → A)) (D C : Set ι) (I : Finset ι) (ε : ℝ) where
  law : ProbabilityMeasure ((ι → A) × (ι → A))
  map_fst : law.map measurable_fst.aemeasurable = μ
  map_snd : law.map measurable_snd.aemeasurable = ν
  independent : IndepFun
    (fun (ω : (ι → A) × (ι → A)) (s : ↥(D \ C)) => ω.1 s.1)
    Prod.snd (law : Measure _)
  disagreement_le : (law : Measure ((ι → A) × (ι → A))).real
    (interiorDisagreement I) ≤ ε

/-- The whole-interior interface also gives the old pointwise interface with
unit rates.  This conversion is only for compatibility; it discards the
quantitative interior estimate and is never used to recover it. -/
def InteriorExteriorCoupling.toUnitExteriorCoupling {ι A : Type*} [Countable ι]
    [Finite A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    [BorelSpace A] {μ ν : ProbabilityMeasure (ι → A)} {D C : Set ι}
    {I : Finset ι} {ε : ℝ} (c : InteriorExteriorCoupling μ ν D C I ε) :
    ExteriorCoupling μ ν D C (fun _ => 1) where
  law := c.law
  map_fst := c.map_fst
  map_snd := c.map_snd
  independent := c.independent
  disagreement_le := fun _ => measureReal_le_one

/-- Extract a subsequential full-plane coupling while retaining the exact
marginals, full generated exterior independence, and the probability of the
*whole* finite-interior disagreement event. -/
theorem exists_subseq_interiorExteriorCoupling
    {ι A : Type*} [Countable ι] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (Q : ℕ → ProbabilityMeasure ((ι → A) × (ι → A)))
    (μ ν : ProbabilityMeasure (ι → A)) (D : ℕ → Set ι) (D₀ C : Set ι)
    (I : Finset ι) (ε : ℝ)
    (hfst : Tendsto (fun n => (Q n).map measurable_fst.aemeasurable) atTop (𝓝 μ))
    (hsnd : Tendsto (fun n => (Q n).map measurable_snd.aemeasurable) atTop (𝓝 ν))
    (hD : ∀ s ∈ D₀, ∀ᶠ n in atTop, s ∈ D n)
    (hind : ∀ n, IndepFun
      (fun (ω : (ι → A) × (ι → A)) (s : ↥(D n \ C)) => ω.1 s.1)
      Prod.snd (Q n : Measure _))
    (hbound : ∀ᶠ n in atTop,
      (Q n : Measure ((ι → A) × (ι → A))).real (interiorDisagreement I) ≤ ε) :
    ∃ (c : InteriorExteriorCoupling μ ν D₀ C I ε) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (Q ∘ φ) atTop (𝓝 c.law) := by
  obtain ⟨π, φ, hφ, hlim, hf, hs⟩ :=
    exists_subseq_probabilityMeasure_prod_marginals Q μ ν hfst hsnd
  have hD' : ∀ s ∈ D₀, ∀ᶠ n in atTop, s ∈ (D ∘ φ) n := by
    intro s hs
    exact hφ.tendsto_atTop.eventually (hD s hs)
  have hi : IndepFun
      (fun (ω : (ι → A) × (ι → A)) (s : ↥(D₀ \ C)) => ω.1 s.1)
      Prod.snd (π : Measure _) :=
    indepFun_exterior_of_tendsto_probabilityMeasure hlim (D ∘ φ) D₀ C hD'
      (fun n => hind (φ n))
  have hb : (π : Measure ((ι → A) × (ι → A))).real (interiorDisagreement I) ≤ ε := by
    apply measureReal_le_of_tendsto_probabilityMeasure hlim
      (isClopen_interiorDisagreement I) ε
    exact hφ.tendsto_atTop.eventually hbound
  let c : InteriorExteriorCoupling μ ν D₀ C I ε :=
    { law := π, map_fst := hf, map_snd := hs,
      independent := hi, disagreement_le := hb }
  exact ⟨c, φ, hφ, by simpa only [c] using hlim⟩

/-- The raw pair map underlying the proper subtype embedding. -/
def properValCouplingMap : ProperColoring × ProperColoring →
    (Lattice → ZMod 3) × (Lattice → ZMod 3) :=
  Prod.map Subtype.val Subtype.val

lemma measurable_properValCouplingMap : Measurable properValCouplingMap :=
  measurable_subtype_coe.prodMap measurable_subtype_coe

lemma continuous_properValCouplingMap : Continuous properValCouplingMap :=
  continuous_subtype_val.prodMap continuous_subtype_val

/-- Whole-interior disagreement on the full proper-colouring subtype, defined
by the raw event so that no arbitrary proper extension is involved. -/
def properInteriorDisagreement (I : Finset Lattice) :
    Set (ProperColoring × ProperColoring) :=
  properValCouplingMap ⁻¹' interiorDisagreement I

lemma isClopen_properInteriorDisagreement (I : Finset Lattice) :
    IsClopen (properInteriorDisagreement I) :=
  (isClopen_interiorDisagreement I).preimage continuous_properValCouplingMap

@[simp] theorem mem_properInteriorDisagreement_iff {I : Finset Lattice}
    {z : ProperColoring × ProperColoring} :
    z ∈ properInteriorDisagreement I ↔ ∃ v ∈ I, z.1.1 v ≠ z.2.1 v := by
  exact mem_interiorDisagreement_iff

/-- The proper-subtype version of the full-plane coupling. -/
structure ProperInteriorExteriorCoupling (μ : ProbabilityMeasure ProperColoring)
    (S : Set Lattice) (I : Finset Lattice) (ε : ℝ) where
  law : ProbabilityMeasure (ProperColoring × ProperColoring)
  map_fst : (law : Measure (ProperColoring × ProperColoring)).map Prod.fst = μ
  map_snd : (law : Measure (ProperColoring × ProperColoring)).map Prod.snd = μ
  independent : IndepFun
    (fun (z : ProperColoring × ProperColoring) (x : S) => z.1.1 x.1)
    Prod.snd (law : Measure _)
  disagreement_le : (law : Measure _).real (properInteriorDisagreement I) ≤ ε

/-- Lift a raw whole-interior coupling to the actual proper-colouring subtype.
The two marginal supports are used separately; no countable almost-everywhere
intersection and no arbitrary padding appear. -/
noncomputable def properInteriorExteriorCouplingOfRaw
    (μ : ProbabilityMeasure ProperColoring) (C : Set Lattice)
    (I : Finset Lattice) (ε : ℝ)
    (c : InteriorExteriorCoupling
      (μ.map measurable_subtype_coe.aemeasurable)
      (μ.map measurable_subtype_coe.aemeasurable) Set.univ C I ε) :
    ProperInteriorExteriorCoupling μ (Set.univ \ C) I ε := by
  letI : Nonempty ProperColoring := μ.nonempty
  let base := nativeColoringExteriorCouplingOfRaw μ C (fun _ => 1)
    c.toUnitExteriorCoupling
  have hrawfst : (c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))).map
      (Prod.fst : (Lattice → ZMod 3) × (Lattice → ZMod 3) → (Lattice → ZMod 3)) =
        Measure.map (Subtype.val : ProperColoring → (Lattice → ZMod 3))
          (μ : Measure ProperColoring) := by
    exact congrArg ProbabilityMeasure.toMeasure c.map_fst
  have hrawsnd : (c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))).map
      (Prod.snd : (Lattice → ZMod 3) × (Lattice → ZMod 3) → (Lattice → ZMod 3)) =
        Measure.map (Subtype.val : ProperColoring → (Lattice → ZMod 3))
          (μ : Measure ProperColoring) := by
    exact congrArg ProbabilityMeasure.toMeasure c.map_snd
  have hproperFst : ∀ᵐ z ∂(c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))),
      z.1 ∈ Set.range (Subtype.val : ProperColoring → (Lattice → ZMod 3)) := by
    apply (ae_map_iff measurable_fst.aemeasurable measurableSet_range_properColoring).mp
    rw [hrawfst]
    exact MeasureTheory.ae_map_mem_range _ measurableSet_range_properColoring _
  have hproperSnd : ∀ᵐ z ∂(c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))),
      z.2 ∈ Set.range (Subtype.val : ProperColoring → (Lattice → ZMod 3)) := by
    apply (ae_map_iff measurable_snd.aemeasurable measurableSet_range_properColoring).mp
    rw [hrawsnd]
    exact MeasureTheory.ae_map_mem_range _ measurableSet_range_properColoring _
  have hproper {u : Lattice → ZMod 3}
      (hu : u ∈ Set.range (Subtype.val : ProperColoring → (Lattice → ZMod 3))) :
      IsProperColoring u := by
    rcases hu with ⟨d, rfl⟩
    exact d.2
  refine
    { law := base.law
      map_fst := base.map_fst
      map_snd := base.map_snd
      independent := base.independent
      disagreement_le := ?_ }
  change (Measure.map properColoringInvCouplingMap (c.law : Measure _)).real
    (properInteriorDisagreement I) ≤ ε
  rw [map_measureReal_apply measurable_properColoringInvCouplingMap
    (isClopen_properInteriorDisagreement I).1.measurableSet]
  have hsets : properColoringInvCouplingMap ⁻¹' properInteriorDisagreement I =ᵐ[
      (c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3)))]
      interiorDisagreement I := by
    filter_upwards [hproperFst, hproperSnd] with z hz₁ hz₂
    apply propext
    change properValCouplingMap (properColoringInvCouplingMap z) ∈
      interiorDisagreement I ↔ z ∈ interiorDisagreement I
    have hval : properValCouplingMap (properColoringInvCouplingMap z) = z := by
      apply Prod.ext
      · exact val_properColoringEmbedding_invFun z.1 (hproper hz₁)
      · exact val_properColoringEmbedding_invFun z.2 (hproper hz₂)
    rw [hval]
  exact (measureReal_congr hsets).trans_le c.disagreement_le

/-- Complete finite-to-full-plane limiting mechanism on the proper subtype.
The hypotheses are precisely faithful finite full-field couplings: both raw
marginals converge to the raw image of one proper law, every fixed exterior
coordinate is eventually visible, and the finite couplings have the required
exterior independence and uniform whole-interior bound. -/
theorem nonempty_properInteriorExteriorCoupling
    (Q : ℕ → ProbabilityMeasure ((Lattice → ZMod 3) × (Lattice → ZMod 3)))
    (μ : ProbabilityMeasure ProperColoring) (D : ℕ → Set Lattice) (C : Set Lattice)
    (I : Finset Lattice) (ε : ℝ)
    (hfst : Tendsto (fun n => (Q n).map measurable_fst.aemeasurable) atTop
      (𝓝 (μ.map measurable_subtype_coe.aemeasurable)))
    (hsnd : Tendsto (fun n => (Q n).map measurable_snd.aemeasurable) atTop
      (𝓝 (μ.map measurable_subtype_coe.aemeasurable)))
    (hD : ∀ s : Lattice, ∀ᶠ n in atTop, s ∈ D n)
    (hind : ∀ n, IndepFun
      (fun (ω : (Lattice → ZMod 3) × (Lattice → ZMod 3))
        (s : ↥(D n \ C)) => ω.1 s.1)
      Prod.snd (Q n : Measure _))
    (hbound : ∀ᶠ n in atTop,
      (Q n : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))).real
        (interiorDisagreement I) ≤ ε) :
    Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ C) I ε) := by
  obtain ⟨c, -, -, -⟩ := exists_subseq_interiorExteriorCoupling
    Q (μ.map measurable_subtype_coe.aemeasurable)
      (μ.map measurable_subtype_coe.aemeasurable) D Set.univ C I ε
      hfst hsnd (fun s _hs => hD s) hind hbound
  exact ⟨properInteriorExteriorCouplingOfRaw μ C I ε c⟩

/-- Compatibility with the old native colouring interface, at the trivial
unit pointwise rate.  The stronger interior estimate remains a separate field
and is transported independently below. -/
def ProperInteriorExteriorCoupling.toUnitNativeColoringExteriorCoupling
    {μ : ProbabilityMeasure ProperColoring} {S : Set Lattice}
    {I : Finset Lattice} {ε : ℝ} (c : ProperInteriorExteriorCoupling μ S I ε) :
    NativeColoringExteriorCoupling μ S (fun _ => 1) where
  law := c.law
  map_fst := c.map_fst
  map_snd := c.map_snd
  independent := c.independent
  disagreement_le := fun _ => measureReal_le_one

/-- Native square-ice coupling with exact common marginal and a single bound
on disagreement somewhere in a finite set of arrows. -/
structure NativeInteriorExteriorCoupling (D : StationaryModel)
    (E C : Set (Axis × Lattice)) (J : Finset (Axis × Lattice)) (ε : ℝ) where
  law : ProbabilityMeasure (Environment × Environment)
  map_fst : (law : Measure (Environment × Environment)).map Prod.fst = D.π
  map_snd : (law : Measure (Environment × Environment)).map Prod.snd = D.π
  independent : IndepFun
    (fun (z : Environment × Environment) (q : ↥(E \ C)) =>
      arrow q.1.1 z.1 q.1.2) Prod.snd (law : Measure _)
  disagreement_le : (law : Measure _).real
    (NativeCellCovariance.finiteArrowDisagreement J) ≤ ε

/-- Transport a proper whole-interior coupling to native arrows.  If every
arrow in `J` has both supporting colours in `K`, its disagreement event is
contained in the one colour-interior failure event; there is no sum over `J`. -/
noncomputable def nativeInteriorExteriorCouplingOfColoring
    (D : StationaryModel) (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (S : Set Lattice) (K : Finset Lattice) (J : Finset (Axis × Lattice)) (ε : ℝ)
    (hJK : ∀ q ∈ J, q.2 ∈ K ∧ q.2 - arrowPrevious q.1 ∈ K)
    (c : ProperInteriorExteriorCoupling μ S K ε) :
    NativeInteriorExteriorCoupling D Set.univ (arrowUnsupportedBy S) J ε := by
  let base := nativeExteriorCouplingOfColoring D μ hμ S (fun _ => 1)
    c.toUnitNativeColoringExteriorCoupling
  refine
    { law := base.law
      map_fst := base.map_fst
      map_snd := base.map_snd
      independent := base.independent
      disagreement_le := ?_ }
  change (Measure.map environmentCouplingMap (c.law : Measure _)).real
    (NativeCellCovariance.finiteArrowDisagreement J) ≤ ε
  have hA : MeasurableSet (NativeCellCovariance.finiteArrowDisagreement J) := by
    apply Finset.measurableSet_biUnion
    intro q _hq
    exact measurableSet_arrowDisagreementAt q
  rw [map_measureReal_apply measurable_environmentCouplingMap hA]
  apply (measureReal_mono ?_ (measure_ne_top _ _)).trans c.disagreement_le
  intro z hz
  change environmentCouplingMap z ∈
    ⋃ q ∈ J, arrowDisagreementAt q at hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨q, hq, hzq⟩ := hz
  have hzq' : z ∈ environmentCouplingMap ⁻¹' arrowDisagreementAt q := hzq
  have hz' := preimage_arrowDisagreementAt_subset q hzq'
  rcases hz' with hz' | hz'
  · exact mem_properInteriorDisagreement_iff.mpr
      ⟨q.2, (hJK q hq).1, hz'⟩
  · exact mem_properInteriorDisagreement_iff.mpr
      ⟨q.2 - arrowPrevious q.1, (hJK q hq).2, hz'⟩

/-- Native fourth-moment covariance with the literal whole-arrow failure
mass.  Unlike the pointwise-rate estimate, this has no `sqrt(J.card)` factor. -/
theorem abs_covariance_le_of_nativeInteriorExteriorCoupling
    (D : StationaryModel) {E C : Set (Axis × Lattice)}
    {J : Finset (Axis × Lattice)} {ε : ℝ}
    (c : NativeInteriorExteriorCoupling D E C J ε)
    (F H : Environment → ℝ)
    (He : (↥(E \ C) → ℤ) → ℝ) (hHe : Measurable He)
    (hHdef : ∀ ω, H ω = He (fun q : ↥(E \ C) => arrow q.1.1 ω q.1.2))
    (hFmeas : Measurable F) (hF4 : MemLp F 4 D.π) (hH4 : MemLp H 4 D.π)
    (hlocal : ∀ ω η, (∀ q ∈ J, arrow q.1 ω q.2 = arrow q.1 η q.2) →
      F ω = F η) :
    |(∫ ω, F ω * H ω ∂D.π) - (∫ ω, F ω ∂D.π) *
        (∫ ω, H ω ∂D.π)| ≤
      2 * Real.sqrt (Real.sqrt (∫ ω, F ω ^ 4 ∂D.π) *
        Real.sqrt (∫ ω, H ω ^ 4 ∂D.π)) * Real.sqrt ε := by
  let A : Set (Environment × Environment) :=
    NativeCellCovariance.finiteArrowDisagreement J
  have hA : MeasurableSet A := by
    apply Finset.measurableSet_biUnion
    intro q _hq
    exact measurableSet_arrowDisagreementAt q
  have hagree : ∀ z ∉ A, F z.1 = F z.2 := by
    intro z hz
    apply hlocal
    intro q hq
    by_contra hne
    apply hz
    change z ∈ ⋃ q ∈ J, arrowDisagreementAt q
    simp only [Set.mem_iUnion]
    exact ⟨q, ⟨hq, hne⟩⟩
  have hind : IndepFun (fun z : Environment × Environment => H z.1)
      (fun z => F z.2) (c.law : Measure ((Environment × Environment))) := by
    have hi := c.independent.comp hHe hFmeas
    change IndepFun
      (He ∘ (fun (z : Environment × Environment) (q : ↥(E \ C)) =>
        arrow q.1.1 z.1 q.1.2)) (F ∘ Prod.snd)
      (c.law : Measure (Environment × Environment)) at hi
    apply hi.congr
    · exact ae_of_all _ fun z => by
        simp only [Function.comp_apply]
        exact (hHdef z.1).symm
    · exact ae_of_all _ fun z => rfl
  exact CovarianceL4.abs_covariance_le_two_mul_moment_mul_sqrt_failure
    F H A hA c.map_fst c.map_snd hF4 hH4 hind hagree |>.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt c.disagreement_le)
        (by positivity : 0 ≤ 2 * Real.sqrt (Real.sqrt (∫ ω, F ω ^ 4 ∂D.π) *
          Real.sqrt (∫ ω, H ω ^ 4 ∂D.π))))

end

end SquareIce.RaySpinka.WholeInteriorLimit
