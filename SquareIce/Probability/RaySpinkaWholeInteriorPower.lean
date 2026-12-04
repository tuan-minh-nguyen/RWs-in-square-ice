/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaSecondLargeDomainResamplingClient
import SquareIce.Probability.RaySpinkaProtectedFinitePowerClient

/-!
# Whole-interior power covariance and its native cell transport

This module records the exact identification between the protected finite
whole-arrow event and the full-plane proper-interior event, generalises the
native whole-interior covariance estimate to every real `q > 2`, and transports
proper-colouring couplings to native square ice. No coordinate union bound is
used.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.WholeInteriorPower

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.TorusLimit.M7
open InfiniteVolume.PhaseAugmented InfiniteVolume.StationaryCellTrial
open SquareIce.CellGrid FiniteCell FiniteCell.Grid
open SquareIce.ComponentBandBridge ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.RaySpinka NativeCellCovariance NativeColoringCoupling
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.RaySpinka.WholeRegionCovariance
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.SecondLargeDomain.Client

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The two existing presentations of disagreement somewhere in one finite
colour region are literally the same event on proper colourings. -/
theorem finiteColoringDisagreement_eq_properInteriorDisagreement
    (I : Finset Lattice) :
    finiteColoringDisagreement I = properInteriorDisagreement I := by
  ext z
  constructor
  · intro hz
    change z ∈ ⋃ x ∈ I, coloringDisagreementAt x at hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hx, hne⟩ := hz
    exact mem_properInteriorDisagreement_iff.mpr ⟨x, hx, hne⟩
  · intro hz
    obtain ⟨x, hx, hne⟩ := mem_properInteriorDisagreement_iff.mp hz
    change z ∈ ⋃ x ∈ I, coloringDisagreementAt x
    simp only [Set.mem_iUnion]
    exact ⟨x, hx, hne⟩

/-- The protected whole-arrow event is the preimage of the proper-interior
event for all colours supporting the observation box. -/
theorem protectedArrowSupportDisagreement_eq_preimage
    {Ω : Type*} (success : ℕ → Ω → Prop)
    (colors : ℕ → Ω → ProperColoring × ProperColoring)
    (v : Lattice) (r m : ℕ) :
    protectedArrowSupportDisagreement success colors v r m =
      protectedColoringOutput success colors m ⁻¹'
        properInteriorDisagreement
          ((arrowObservationBox v r).biUnion arrowColorSupport) := by
  rw [protectedArrowSupportDisagreement,
    finiteColoringDisagreement_eq_properInteriorDisagreement]
  rfl

/-- Push the protected estimate forward to the proper-colouring pair. This is
an event/law transport only: it does not manufacture the finite `PMF` and
comparison maps required by the second large-domain resampler. -/
theorem measureReal_map_protectedColoringOutput_properInteriorDisagreement_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    {success : ℕ → Ω → Prop}
    {colors : ℕ → Ω → ProperColoring × ProperColoring}
    {v : Lattice} {r m : ℕ} {ε : ℝ}
    (houtput : Measurable (protectedColoringOutput success colors m))
    (hbound : μ.real (protectedArrowSupportDisagreement success colors v r m) ≤ ε) :
    (μ.map (protectedColoringOutput success colors m)).real
      (properInteriorDisagreement
        ((arrowObservationBox v r).biUnion arrowColorSupport)) ≤ ε := by
  have hmap : (μ.map (protectedColoringOutput success colors m)).real
      (properInteriorDisagreement
        ((arrowObservationBox v r).biUnion arrowColorSupport)) =
      μ.real (protectedColoringOutput success colors m ⁻¹'
        properInteriorDisagreement
          ((arrowObservationBox v r).biUnion arrowColorSupport)) := by
    rw [Measure.real, Measure.real, Measure.map_apply houtput
      (isClopen_properInteriorDisagreement _).1.measurableSet]
  rw [hmap, ← protectedArrowSupportDisagreement_eq_preimage]
  exact hbound

/-- Proper-colouring values of a finite padded pair.  Properness is proved
from the larger-domain padding alone, so no arbitrary proper completion is
chosen. -/
def finiteProtectedColors {X Y : Type*}
    (pad : X → Lattice → ZMod 3) (cmp : Y → X)
    (hproper : ∀ x, IsProperColoring (pad x)) :
    ℕ → X × Y → ProperColoring × ProperColoring :=
  fun _ xy => (⟨pad xy.1, hproper xy.1⟩,
    ⟨pad (cmp xy.2), hproper (cmp xy.2)⟩)

/-- On genuine finite proper padding, the protected stopped event is exactly
the raw whole-interior event consumed by the second resampler. -/
theorem protectedArrowSupportDisagreement_finite_eq
    {X Y : Type*} (success : ℕ → X × Y → Prop)
    (pad : X → Lattice → ZMod 3) (cmp : Y → X)
    (hproper : ∀ x, IsProperColoring (pad x)) (v : Lattice) (r m : ℕ) :
    protectedArrowSupportDisagreement success
        (finiteProtectedColors pad cmp hproper) v r m =
      (fun xy : X × Y => (xy.1, cmp xy.2)) ⁻¹'
        ((Prod.map pad pad) ⁻¹' interiorDisagreement
          ((arrowObservationBox v r).biUnion arrowColorSupport)) := by
  rw [protectedArrowSupportDisagreement,
    finiteColoringDisagreement_eq_properInteriorDisagreement]
  ext xy
  change protectedColoringOutput success
      (finiteProtectedColors pad cmp hproper) m xy ∈
      properInteriorDisagreement
        ((arrowObservationBox v r).biUnion arrowColorSupport) ↔
    (pad xy.1, pad (cmp xy.2)) ∈ interiorDisagreement
      ((arrowObservationBox v r).biUnion arrowColorSupport)
  constructor <;> intro h
  · obtain ⟨z, hz, hne⟩ := mem_properInteriorDisagreement_iff.mp h
    exact mem_interiorDisagreement_iff.mpr ⟨z, hz, hne⟩
  · obtain ⟨z, hz, hne⟩ := mem_interiorDisagreement_iff.mp h
    exact mem_properInteriorDisagreement_iff.mpr ⟨z, hz, hne⟩

/-- Finite PMF probability of the raw padding failure is the real measure of
the protected stopped event; this is an equation, not a bound hypothesis. -/
theorem couplingProbability_finiteProtected_eq
    {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF (X × Y)) (success : ℕ → X × Y → Prop)
    (pad : X → Lattice → ZMod 3) (hpad : Measurable pad) (cmp : Y → X)
    (hproper : ∀ x, IsProperColoring (pad x)) (v : Lattice) (r m : ℕ) :
    Coupling.probability (p.map fun xy => (xy.1, cmp xy.2))
        ((Prod.map pad pad) ⁻¹' interiorDisagreement
          ((arrowObservationBox v r).biUnion arrowColorSupport)) =
      p.toMeasure.real (protectedArrowSupportDisagreement success
        (finiteProtectedColors pad cmp hproper) v r m) := by
  have hS : MeasurableSet ((fun xy : X × Y => (xy.1, cmp xy.2)) ⁻¹'
      ((Prod.map pad pad) ⁻¹' interiorDisagreement
        ((arrowObservationBox v r).biUnion arrowColorSupport))) := by
    apply measurable_of_finite
    exact (hpad.prodMap hpad) (isClopen_interiorDisagreement _).1.measurableSet
  rw [SecondLargeDomain.probability_map_preimage,
    SecondLargeDomain.probability_eq_toMeasure_real p hS,
    ← protectedArrowSupportDisagreement_finite_eq]

/-- Direct protected-to-second-resampling composition.  Every statistical
hypothesis is the original protected-process input; no separate finite
whole-interior bound is assumed.  Properness of the finite padding identifies
the protected event with the raw resampling event. -/
theorem rawSecondResampling_real_protected_le_two_power
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF (X × Y))
    (pad : X → Lattice → ZMod 3) (hpad : Measurable pad) (cmp : Y → X)
    (hproper : ∀ x, IsProperColoring (pad x))
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace (X × Y))} {v : Lattice}
    {prime : ℕ → X × Y → Option (Finset Lattice)}
    {success : ℕ → X × Y → Prop} {C₀ r : ℕ}
    {state : ℕ → X × Y → AdaptiveLoopState v}
    {high low : ℕ → X × Y → (Lattice → ℤ)}
    {rObs t : ℕ} {theta M b epsilon ell K : ℝ}
    (hprime : ∀ i ω, (state i ω).prime = prime i ω)
    (hsuccess : ∀ i ω, success i ω →
      CommonZeroHeightLoop (state i ω) (high i ω) (low i ω))
    (hcolors : ∀ i ω z,
      ((finiteProtectedColors pad cmp hproper i ω).1.1 z =
        (((commonZeroHeightPair (state i ω) (high i ω) (low i ω)).1 z : ℤ) :
          ZMod 3)) ∧
      ((finiteProtectedColors pad cmp hproper i ω).2.1 z =
        (((commonZeroHeightPair (state i ω) (high i ω) (low i ω)).2 z : ℤ) :
          ZMod 3)))
    (hB : ∀ j, MeasurableSet[ℱ (2 * j)]
      (protectedNonSuccessEvent v prime success C₀ (r + 1) (2 * j)))
    (hcond : ∀ j, ∀ᵐ ω ∂(p.toMeasure.restrict
        (protectedNonSuccessEvent v prime success C₀ (r + 1) (2 * j))),
      (condExpKernel (mΩ := inferInstance) p.toMeasure (ℱ (2 * j)) ω).real
        (protectedNonSuccessEvent v prime success C₀ (r + 1) (2 * (j + 1))) ≤ 1 - b)
    (hscaleExit : p.toMeasure.real (protectedScaleExitEvent v prime success C₀ (r + 1)
        (protectedHorizon epsilon ell)) ≤
      Real.exp (-theta * ell) * M ^ (protectedHorizon epsilon ell))
    (hC : 1 ≤ C₀) (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (htheta : 0 < theta) (hM : 1 ≤ M)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hepsilon : 0 < epsilon) (hepsM : epsilon * Real.log M ≤ theta / 2)
    (hell : 0 ≤ ell)
    (hscale : -Real.log ((rObs : ℝ) / t) / Real.log 2 ≤ ell + K) :
    (rawSecondResampling p pad hpad : Measure
      ((Lattice → ZMod 3) × (Lattice → ZMod 3))).real
      (interiorDisagreement
        ((arrowObservationBox v r).biUnion arrowColorSupport)) ≤
      2 * (protectedPowerConstant theta b epsilon K *
        ((rObs : ℝ) / t) ^ (protectedPowerAlpha theta b epsilon)) := by
  have hpower : p.toMeasure.real (protectedArrowSupportDisagreement success
      (finiteProtectedColors pad cmp hproper) v r (protectedHorizon epsilon ell)) ≤
      protectedPowerConstant theta b epsilon K *
        ((rObs : ℝ) / t) ^ (protectedPowerAlpha theta b epsilon) := by
    exact measureReal_protectedArrowSupportDisagreement_le_power
      (μ := p.toMeasure) (ℱ := ℱ)
      (colors := finiteProtectedColors pad cmp hproper)
      hprime hsuccess hcolors hB hcond hscaleExit hC hrObs hrt htheta hM hb0 hb1
      hepsilon hepsM hell hscale
  apply rawSecondResampling_real_interiorDisagreement_le p pad hpad cmp
    ((arrowObservationBox v r).biUnion arrowColorSupport)
  rw [couplingProbability_finiteProtected_eq p success pad hpad cmp hproper]
  exact hpower

/-- General-`q` native covariance from a single whole-arrow failure event.
The exponent is exactly `1 - 2/q`, with no observation-cardinality factor. -/
theorem abs_covariance_le_of_nativeInteriorExteriorCoupling_q
    (D : StationaryModel) {E C : Set (Axis × Lattice)}
    {J : Finset (Axis × Lattice)} {ε : ℝ}
    (c : NativeInteriorExteriorCoupling D E C J ε)
    (F H : Environment → ℝ)
    (He : (↥(E \ C) → ℤ) → ℝ) (hHe : Measurable He)
    (hHdef : ∀ ω, H ω = He (fun q : ↥(E \ C) => arrow q.1.1 ω q.1.2))
    (hFmeas : Measurable F) {q : ℝ} (hq : 2 < q)
    (hFq : MemLp F (ENNReal.ofReal q) D.π)
    (hHq : MemLp H (ENNReal.ofReal q) D.π)
    (hlocal : ∀ ω η, (∀ j ∈ J, arrow j.1 ω j.2 = arrow j.1 η j.2) →
      F ω = F η) :
    |(∫ ω, F ω * H ω ∂D.π) - (∫ ω, F ω ∂D.π) *
        (∫ ω, H ω ∂D.π)| ≤
      2 * lpNorm F (ENNReal.ofReal q) D.π * lpNorm H (ENNReal.ofReal q) D.π *
        ε ^ (1 - 2 / q) := by
  let A : Set (Environment × Environment) := finiteArrowDisagreement J
  have hA : MeasurableSet A := measurableSet_finiteArrowDisagreement J
  have hagree : ∀ z ∉ A, F z.1 = F z.2 := by
    intro z hz
    apply hlocal
    intro j hj
    by_contra hne
    apply hz
    change z ∈ ⋃ j ∈ J, arrowDisagreementAt j
    simp only [Set.mem_iUnion]
    exact ⟨j, ⟨hj, hne⟩⟩
  have hind : IndepFun (fun z : Environment × Environment => H z.1)
      (fun z => F z.2) (c.law : Measure (Environment × Environment)) := by
    have hi := c.independent.comp hHe hFmeas
    change IndepFun
      (He ∘ (fun (z : Environment × Environment) (j : ↥(E \ C)) =>
        arrow j.1.1 z.1 j.1.2)) (F ∘ Prod.snd)
      (c.law : Measure (Environment × Environment)) at hi
    apply hi.congr
    · exact ae_of_all _ fun z => by
        simp only [Function.comp_apply]
        exact (hHdef z.1).symm
    · exact ae_of_all _ fun _ => rfl
  have hmain := abs_covariance_le_of_whole_failure F H A hA
    c.map_fst c.map_snd hq hFq hHq hind hagree
  have he : 0 ≤ 1 - 2 / q := by
    have hq0 : 0 < q := by linarith
    exact sub_nonneg.mpr ((div_le_one hq0).2 (by linarith))
  exact hmain.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow measureReal_nonneg c.disagreement_le he)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) lpNorm_nonneg)
      lpNorm_nonneg))

/-- Power-law form of the general-`q` native whole-interior estimate. -/
theorem abs_covariance_le_of_nativeInteriorExteriorCoupling_q_power
    (D : StationaryModel) {E C : Set (Axis × Lattice)}
    {J : Finset (Axis × Lattice)} {ε : ℝ}
    (c : NativeInteriorExteriorCoupling D E C J ε)
    (F H : Environment → ℝ)
    (He : (↥(E \ C) → ℤ) → ℝ) (hHe : Measurable He)
    (hHdef : ∀ ω, H ω = He (fun q : ↥(E \ C) => arrow q.1.1 ω q.1.2))
    (hFmeas : Measurable F) {q C₀ ρ α : ℝ} (hq : 2 < q)
    (hC₀ : 0 ≤ C₀) (hρ : 0 ≤ ρ)
    (hFq : MemLp F (ENNReal.ofReal q) D.π)
    (hHq : MemLp H (ENNReal.ofReal q) D.π)
    (hlocal : ∀ ω η, (∀ j ∈ J, arrow j.1 ω j.2 = arrow j.1 η j.2) →
      F ω = F η)
    (hrate : ε ≤ C₀ * ρ ^ α) :
    |(∫ ω, F ω * H ω ∂D.π) - (∫ ω, F ω ∂D.π) *
        (∫ ω, H ω ∂D.π)| ≤
      2 * C₀ ^ (1 - 2 / q) * lpNorm F (ENNReal.ofReal q) D.π *
        lpNorm H (ENNReal.ofReal q) D.π * ρ ^ (α * (1 - 2 / q)) := by
  let A : Set (Environment × Environment) := finiteArrowDisagreement J
  have hA : MeasurableSet A := measurableSet_finiteArrowDisagreement J
  have hagree : ∀ z ∉ A, F z.1 = F z.2 := by
    intro z hz
    apply hlocal
    intro j hj
    by_contra hne
    apply hz
    change z ∈ ⋃ j ∈ J, arrowDisagreementAt j
    simp only [Set.mem_iUnion]
    exact ⟨j, ⟨hj, hne⟩⟩
  have hind : IndepFun (fun z : Environment × Environment => H z.1)
      (fun z => F z.2) (c.law : Measure (Environment × Environment)) := by
    have hi := c.independent.comp hHe hFmeas
    change IndepFun
      (He ∘ (fun (z : Environment × Environment) (j : ↥(E \ C)) =>
        arrow j.1.1 z.1 j.1.2)) (F ∘ Prod.snd)
      (c.law : Measure (Environment × Environment)) at hi
    apply hi.congr
    · exact ae_of_all _ fun z => by
        simp only [Function.comp_apply]
        exact (hHdef z.1).symm
    · exact ae_of_all _ fun _ => rfl
  exact abs_covariance_le_of_whole_failure_power F H A hA
    c.map_fst c.map_snd hq hC₀ hρ hFq hHq hind hagree
      (c.disagreement_le.trans hrate)

/-- Transport the general-`q` estimate through the existing proper-colouring
to native-colouring map. -/
theorem abs_covariance_le_of_properInteriorExteriorCoupling_q_power
    (D : StationaryModel) (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (S : Set Lattice) (K : Finset Lattice) (J : Finset (Axis × Lattice)) (ε : ℝ)
    (hJK : ∀ j ∈ J, j.2 ∈ K ∧ j.2 - arrowPrevious j.1 ∈ K)
    (c : ProperInteriorExteriorCoupling μ S K ε)
    (F H : Environment → ℝ)
    (He : (↥(Set.univ \ arrowUnsupportedBy S) → ℤ) → ℝ) (hHe : Measurable He)
    (hHdef : ∀ ω, H ω = He (fun j : ↥(Set.univ \ arrowUnsupportedBy S) =>
      arrow j.1.1 ω j.1.2))
    (hFmeas : Measurable F) {q C₀ ρ α : ℝ} (hq : 2 < q)
    (hC₀ : 0 ≤ C₀) (hρ : 0 ≤ ρ)
    (hFq : MemLp F (ENNReal.ofReal q) D.π)
    (hHq : MemLp H (ENNReal.ofReal q) D.π)
    (hlocal : ∀ ω η, (∀ j ∈ J, arrow j.1 ω j.2 = arrow j.1 η j.2) →
      F ω = F η)
    (hrate : ε ≤ C₀ * ρ ^ α) :
    |(∫ ω, F ω * H ω ∂D.π) - (∫ ω, F ω ∂D.π) *
        (∫ ω, H ω ∂D.π)| ≤
      2 * C₀ ^ (1 - 2 / q) * lpNorm F (ENNReal.ofReal q) D.π *
        lpNorm H (ENNReal.ofReal q) D.π * ρ ^ (α * (1 - 2 / q)) := by
  exact abs_covariance_le_of_nativeInteriorExteriorCoupling_q_power D
    (nativeInteriorExteriorCouplingOfColoring D μ hμ S K J ε hJK c)
    F H He hHe hHdef hFmeas hq hC₀ hρ hFq hHq hlocal hrate

/-- Geometric form of the whole-support exterior condition.  If every arrow
base in the second observation box is outside the radius-`T` cube about the
first centre, all its supporting colours are retained outside the radius-
`T-1` cube. -/
theorem wholeSupport_hsep_of_arrowBases_outsideColorCube
    {a z : Lattice} {T R : ℕ} (hT : 1 ≤ T)
    (hout : ∀ v ∈ arrowObservationBox z R, v.2 ∉ colorCube a T) :
    ∀ v ∈ arrowObservationBox z R,
      v ∈ Set.univ \ arrowUnsupportedBy (outsideColorCube a (T - 1)) := by
  intro v hv
  exact mem_retained_arrows_of_not_mem_colorCube hT (hout v hv)

/-- Centre-indexed proper-colouring couplings give the literal normalized
cumulative-cell covariance at the observation radius
`max U.m U.n + 1 + 2^Ncut + 1`.  The disagreement event is the complete
biUnion of arrow colour supports.  Unlike the old fixed-coupling client, the
coupling is selected at the centre of the first observable, as in the
manuscript. -/
theorem normalizedCumulativeCell_signedCovariance_le_of_properInterior_whole
    (D : StationaryModel) (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) (x y : Lattice)
    (T : ℕ) (hT : 1 ≤ T)
    {q C r₀ t₀ α : ℝ} (hq : 2 < q) (hC : 0 ≤ C) (hr : 0 ≤ r₀ / t₀)
    (c : ∀ a : Lattice, ProperInteriorExteriorCoupling μ
      (outsideColorCube a (T - 1))
      ((arrowObservationBox a (max U.m U.n + 1 + 2 ^ Ncut + 1)).biUnion
        arrowColorSupport)
      (C * (r₀ / t₀) ^ α))
    (hout : ∀ zx zy : Lattice,
      |(cellAnchor U θ x - zx).1| ≤ 1 → |(cellAnchor U θ x - zx).2| ≤ 1 →
      |(cellAnchor U θ y - zy).1| ≤ 1 → |(cellAnchor U θ y - zy).2| ≤ 1 →
      ∀ v ∈ arrowObservationBox zy (max U.m U.n + 1 + 2 ^ Ncut + 1),
        v.2 ∉ colorCube zx T) :
    (∫ ω, (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x ω -
          cumulativeCellObservableMean D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q) x) *
        (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y ω -
          cumulativeCellObservableMean D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q) y) ∂D.π) ≤
      2 * C ^ (1 - 2 / q) *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x)
          (ENNReal.ofReal q) D.π *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y)
          (ENNReal.ofReal q) D.π * (r₀ / t₀) ^ (α * (1 - 2 / q)) := by
  classical
  let R : ℕ := max U.m U.n + 1 + 2 ^ Ncut + 1
  let Fval := normalizedUnitCellQuadratic U ν hν t Q
  obtain ⟨zx, hzx₁, hzx₂, hx⟩ := exists_cumulativeCellObservable_arrowBox
    D hfinite Ncut σ U θ Fval x
  obtain ⟨zy, hzy₁, hzy₂, hy⟩ := exists_cumulativeCellObservable_arrowBox
    D hfinite Ncut σ U θ Fval y
  let I : Finset (Axis × Lattice) := arrowObservationBox zx R
  let J : Finset (Axis × Lattice) := arrowObservationBox zy R
  let F : Environment → ℝ := normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x
  let H : Environment → ℝ := normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y
  have hFlocal : ∀ ω η : Environment,
      (∀ v ∈ I, arrow v.1 ω v.2 = arrow v.1 η v.2) → F ω = F η := by
    intro ω η hagree
    apply hx
    intro v hv₁ hv₂
    have hv : v + zx ∈ colorCube zx R := by
      apply mem_colorCube.mpr
      constructor
      · simpa [R] using hv₁
      · simpa [R] using hv₂
    have h0 := hagree (0, v + zx) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    have h1 := hagree (1, v + zx) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    exact ⟨h0, h1⟩
  have hGlocal : ∀ ω η : Environment,
      (∀ v ∈ J, arrow v.1 ω v.2 = arrow v.1 η v.2) → H ω = H η := by
    intro ω η hagree
    apply hy
    intro v hv₁ hv₂
    have hv : v + zy ∈ colorCube zy R := by
      apply mem_colorCube.mpr
      constructor
      · simpa [R] using hv₁
      · simpa [R] using hv₂
    have h0 := hagree (0, v + zy) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    have h1 := hagree (1, v + zy) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    exact ⟨h0, h1⟩
  have hJ : ∀ v ∈ J, v ∈ Set.univ \ arrowUnsupportedBy
      (outsideColorCube zx (T - 1)) := by
    exact wholeSupport_hsep_of_arrowBases_outsideColorCube hT
      (hout zx zy hzx₁ hzx₂ hzy₁ hzy₂)
  let He := exteriorArrowLocalObservable J
    (Set.univ \ arrowUnsupportedBy (outsideColorCube zx (T - 1))) hJ H
  have hHe : Measurable He := measurable_exteriorArrowLocalObservable J _ hJ H
  have hHdef : ∀ ω, H ω = He (fun v : ↥(Set.univ \
      arrowUnsupportedBy (outsideColorCube zx (T - 1))) =>
      arrow v.1.1 ω v.1.2) := by
    intro ω
    exact (exteriorArrowLocalObservable_eq_of_local J _ hJ H hGlocal ω).symm
  have hFq : MemLp F (ENNReal.ofReal q) D.π :=
    memLp_normalizedUnitCellObservable D hfinite Ncut σ U θ ν hν t Q x _
  have hHq : MemLp H (ENNReal.ofReal q) D.π :=
    memLp_normalizedUnitCellObservable D hfinite Ncut σ U θ ν hν t Q y _
  have hFmeas : Measurable F := measurable_normalizedCumulativeCellObservable
    D hfinite Ncut σ U θ ν hν t Q x
  let nc := nativeExteriorCouplingOfColoring D μ hμ
    (outsideColorCube zx (T - 1)) (fun _ => 1)
    (c zx).toUnitNativeColoringExteriorCoupling
  have hind : IndepFun (fun z : Environment × Environment => H z.1)
      (fun z => F z.2) (nc.law : Measure (Environment × Environment)) := by
    have hi := nc.independent.comp hHe hFmeas
    apply hi.congr
    · exact ae_of_all _ fun z => (hHdef z.1).symm
    · exact ae_of_all _ fun _ => rfl
  have hagree : ∀ z ∉ finiteArrowDisagreement I, F z.1 = F z.2 := by
    intro z hz
    apply hFlocal
    intro v hv
    by_contra hne
    apply hz
    change z ∈ ⋃ v ∈ I, arrowDisagreementAt v
    simp only [Set.mem_iUnion]
    exact ⟨v, ⟨hv, hne⟩⟩
  have hmass : (nc.law : Measure (Environment × Environment)).real
      (finiteArrowDisagreement I) ≤ C * (r₀ / t₀) ^ α := by
    calc
      _ ≤ ((c zx).law : Measure (ProperColoring × ProperColoring)).real
          (finiteColoringDisagreement (I.biUnion arrowColorSupport)) :=
        finiteArrowDisagreement_nativeColoring_le D μ hμ
          (outsideColorCube zx (T - 1)) (fun _ => 1)
          (c zx).toUnitNativeColoringExteriorCoupling I
      _ = ((c zx).law : Measure (ProperColoring × ProperColoring)).real
          (properInteriorDisagreement (I.biUnion arrowColorSupport)) := by
        rw [finiteColoringDisagreement_eq_properInteriorDisagreement]
      _ ≤ C * (r₀ / t₀) ^ α := (c zx).disagreement_le
  have hmain := abs_covariance_le_of_whole_failure_power F H
    (finiteArrowDisagreement I) (measurableSet_finiteArrowDisagreement I)
    nc.map_fst nc.map_snd hq hC hr hFq hHq hind hagree hmass
  change (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ
      (normalizedUnitCellQuadratic U ν hν t Q) x ω -
      ∫ η, cumulativeCellObservable D hfinite Ncut σ U θ
        (normalizedUnitCellQuadratic U ν hν t Q) x η ∂D.π) *
    (cumulativeCellObservable D hfinite Ncut σ U θ
      (normalizedUnitCellQuadratic U ν hν t Q) y ω -
      ∫ η, cumulativeCellObservable D hfinite Ncut σ U θ
        (normalizedUnitCellQuadratic U ν hν t Q) y η ∂D.π) ∂D.π) ≤ _
  rw [integral_cumulativeCellObservable_centered_mul D hfinite Ncut σ U θ
    (normalizedUnitCellQuadratic U ν hν t Q) x y _ _ rfl rfl]
  exact (le_abs_self _).trans hmain

end

end SquareIce.RaySpinka.WholeInteriorPower
