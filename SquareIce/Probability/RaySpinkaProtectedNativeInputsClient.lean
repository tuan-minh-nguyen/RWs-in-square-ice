import SquareIce.Probability.RaySpinkaProtectedNativeInputs

set_option warningAsError true

/-!
# Native protected-process construction clients

The clients here discharge exact domain adaptedness on the paired source
recursion and construct proper-colouring outputs on the genuine exact-zero
return geometry.  They do not define a surrogate two-attempt success event or
claim either history-conditioned probability input.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.NativeInputs
open SquareIce.RaySpinka.PairedAdaptiveRecursion
open SquareIce.RaySpinka.Cor43SourceGeometry
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.Cor43GenuineProbability
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.WholeRegionCovariance

noncomputable section

/-- Complete optional paired histories through stage `n`; failure remains
visible as `none` at every later coordinate rather than truncating the prefix. -/
noncomputable def pairedHistoryPrefix {Ω : Type*} {v : ℤ × ℤ}
    (start : Ω → OrderedCurrentPair v) (n : ℕ) (ω : Ω) :
    Fin (n + 1) → Option (OrderedCurrentPair v) :=
  fun j => pairedProtectedIterate start j.1 ω

/-- Restriction of an actual paired prefix to an earlier horizon. -/
noncomputable def pairedHistoryRestrict {v : ℤ × ℤ} {n m : ℕ} (hnm : n ≤ m)
    (x : Fin (m + 1) → Option (OrderedCurrentPair v)) :
    Fin (n + 1) → Option (OrderedCurrentPair v) :=
  fun j => x (Fin.castLE (Nat.succ_le_succ hnm) j)

/-- The genuine prefix-generated filtration of the paired stopped recursion.
Its ambient measurable space is `⊤`, exactly as for the existing finite
`explorationFiltration`; each stage sees only its finite optional trajectory. -/
noncomputable def pairedHistoryFiltration {Ω : Type*} {v : ℤ × ℤ}
    (start : Ω → OrderedCurrentPair v) : Filtration ℕ (⊤ : MeasurableSpace Ω) where
  seq n := MeasurableSpace.comap (pairedHistoryPrefix start n) ⊤
  mono' _ _ hnm := MeasurableSpace.comap_le_comap_of_eq_comp
    (pairedHistoryRestrict (v := v) hnm)
    (fun _s _hs => MeasurableSpace.measurableSet_top)
    (funext fun _ω => rfl)
  le' _ := le_top

/-- Every coordinate of the actual stopped iterate is adapted to its own
prefix filtration. -/
theorem measurable_pairedProtectedIterate_prefix {Ω : Type*} {v : ℤ × ℤ}
    (start : Ω → OrderedCurrentPair v) {n j : ℕ} (hjn : j ≤ n) :
    @Measurable Ω (Option (OrderedCurrentPair v)) (pairedHistoryFiltration start n) ⊤
      (pairedProtectedIterate start j) := by
  intro u _hu
  let jn : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hjn⟩
  change MeasurableSet[MeasurableSpace.comap (pairedHistoryPrefix start n) ⊤]
    (pairedProtectedIterate start j ⁻¹' u)
  exact ⟨(fun x : Fin (n + 1) → Option (OrderedCurrentPair v) => x jn) ⁻¹' u,
    MeasurableSpace.measurableSet_top, rfl⟩

/-- The actual paired stopped losses are strongly adapted once the paired
stopped iterate is adapted to its discrete finite-history filtration. -/
theorem stronglyAdapted_pairedProtectedLoss
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    (start : Ω → OrderedCurrentPair v)
    (hiter : ∀ i, @Measurable Ω (Option (OrderedCurrentPair v)) (ℱ i) ⊤
      (pairedProtectedIterate start i)) :
    ∀ i, StronglyMeasurable[ℱ (i + 1)] (fun ω =>
      (Equation47M5.stoppedDyadicLoss (v := v) (pairedProtectedPrime start i ω)
        (pairedProtectedPrime start (i + 1) ω) : ℝ)) := by
  apply stronglyAdapted_stoppedDyadicLoss_of_discrete
  intro i
  exact measurable_pairedProtectedPrime_of_discrete start i (hiter i)

/-- Every dyadic gate of the genuine paired stopped domain is a prefix event. -/
theorem measurableSet_pairedProtectedDyadicScaleGate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    (start : Ω → OrderedCurrentPair v) {C₀ r : ℕ} {n j : ℕ} (hjn : j ≤ n)
    (hiter : @Measurable Ω (Option (OrderedCurrentPair v)) (ℱ j) ⊤
      (pairedProtectedIterate start j)) :
    MeasurableSet[ℱ n] {ω | DyadicScaleGate v C₀ r (pairedProtectedPrime start j ω)} := by
  exact measurableSet_dyadicScaleGate_of_discrete hjn
    (measurable_pairedProtectedPrime_of_discrete start j hiter)

/-- The exact real stopped loss is adapted to the actual paired-history
filtration, with no free adaptedness premise. -/
theorem stronglyAdapted_pairedProtectedLoss_on_prefix
    {Ω : Type*} {v : ℤ × ℤ} (start : Ω → OrderedCurrentPair v) :
    ∀ i, StronglyMeasurable[pairedHistoryFiltration start (i + 1)] (fun ω =>
      (Equation47M5.stoppedDyadicLoss (v := v) (pairedProtectedPrime start i ω)
        (pairedProtectedPrime start (i + 1) ω) : ℝ)) := by
  apply stronglyAdapted_pairedProtectedLoss start
  intro i
  exact measurable_pairedProtectedIterate_prefix start (le_refl i)

/-- Every actual paired-domain scale gate is prefix measurable on the genuine
history filtration. -/
theorem measurableSet_pairedProtectedDyadicScaleGate_on_prefix
    {Ω : Type*} {v : ℤ × ℤ} (start : Ω → OrderedCurrentPair v)
    {C₀ r n j : ℕ} (hjn : j ≤ n) :
    MeasurableSet[pairedHistoryFiltration start n]
      {ω | DyadicScaleGate v C₀ r (pairedProtectedPrime start j ω)} := by
  exact measurableSet_pairedProtectedDyadicScaleGate start hjn
    (measurable_pairedProtectedIterate_prefix start (le_refl j))

/-- Reinstall a genuine global source height on an essential loop whose
ambient zero-padded version is known.  Only values on the certified circuit
are changed in the level proof; every geometric field and the enclosed domain
are retained literally. -/
noncomputable def recertifyEssentialLoopOfEqOnCircuit
    {v : ℤ × ℤ} {h H : ℤ × ℤ → ℤ} (δ : EssentialLoopDatum h v)
    (hsource : ∀ z ∈ δ.certificate.circuit, H z = h z) :
    EssentialLoopDatum H v where
  certificate :=
    { circuit := δ.certificate.circuit
      enclosed := δ.certificate.enclosed
      exterior := δ.certificate.exterior
      target_mem := δ.certificate.target_mem
      circuit_subset := δ.certificate.circuit_subset
      exterior_not_mem := δ.certificate.exterior_not_mem
      exterior_not_circuit := δ.certificate.exterior_not_circuit
      separates := δ.certificate.separates
      level := by
        intro z hz
        rw [hsource z hz]
        exact δ.certificate.level z hz
      circuit_ne := δ.certificate.circuit_ne }
  height := δ.height
  exact_level := by
    intro z hz
    exact (hsource z hz).trans (δ.exact_level z hz)

@[simp] theorem recertifyEssentialLoopOfEqOnCircuit_enclosed
    {v : ℤ × ℤ} {h H : ℤ × ℤ → ℤ} (δ : EssentialLoopDatum h v)
    (hsource : ∀ z ∈ δ.certificate.circuit, H z = h z) :
    (recertifyEssentialLoopOfEqOnCircuit δ hsource).certificate.enclosed =
      δ.certificate.enclosed := rfl

/-- Proper-colouring outputs on the genuine exact-zero return loop.  The two
input fields are actual global unit-step heights.  The first agrees with the
finite-domain interior extension, and the second has the manuscript's exact
absolute domination on the complete current root domain. -/
theorem exists_commonZeroProperColoring_output_of_exactZeroFirstInsideEnclosing
    {v : ℤ × ℤ} (Q B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (n : ℕ)
    (h : SurvivingExtension γ a 0 h0 n)
    (hs : HasExactZeroFirstInsideEnclosing Q B γ a h0 n h)
    (H H' : ℤ × ℤ → ℤ) (hH : IsHeight H) (hH' : IsHeight H')
    (hsource : ∀ z ∈ γ.enclosed, H z = extendedHeight γ h.1 z)
    (hdom : ∀ z ∈ γ.enclosed, |H' z| ≤ |H z|) :
    ∃ (new : AdaptiveLoopState v) (colors : M7.ProperColoring × M7.ProperColoring),
      Q ⊆ new.unprimed ∧ CommonZeroHeightLoop new H H' ∧
      (∀ z, colors.1.1 z = ((commonZeroHeightPair new H H').1 z : ZMod 3) ∧
        colors.2.1 z = ((commonZeroHeightPair new H H').2 z : ZMod 3)) ∧
      ∀ z ∈ Q, colors.1.1 z = colors.2.1 z := by
  obtain ⟨i, δ, _hindex, hget, hδ, hQδ⟩ := hs
  have hδmem : δ ∈ genuineEssentialTrace n (interiorRoot γ a 0 h0 h.1) := by
    obtain ⟨hi, hδeq⟩ := List.getElem?_eq_some_iff.mp hget
    exact List.mem_iff_getElem.mpr ⟨i, hi, hδeq⟩
  have hsub : δ.certificate.enclosed ⊆ γ.enclosed :=
    (genuineEssentialTrace_spec n (interiorRoot γ a 0 h0 h.1)).2.1 δ hδmem
  have hsourceCircuit : ∀ z ∈ δ.certificate.circuit, H z = extendedHeight γ h.1 z := by
    intro z hz
    exact hsource z (hsub (δ.certificate.circuit_subset z hz))
  let δH : EssentialLoopDatum H v := recertifyEssentialLoopOfEqOnCircuit δ hsourceCircuit
  have hδH : δH.height = 0 := hδ
  have hdomCircuit : ∀ z ∈ δH.certificate.circuit, |H' z| ≤ |H z| := by
    intro z hz
    exact hdom z (hsub (δ.certificate.circuit_subset z hz))
  have hcommon : CommonZeroHeightLoop (essentialZeroAdaptiveState δH) H H' :=
    commonZeroHeightLoop_essentialZero_of_abs_le δH hδH hdomCircuit
  let colors : M7.ProperColoring × M7.ProperColoring :=
    commonZeroProperColoringPair hcommon hH hH'
  refine ⟨essentialZeroAdaptiveState δH, colors, hQδ, hcommon,
    commonZeroProperColoringPair_spec hcommon hH hH', ?_⟩
  intro z hz
  exact commonZeroProperColoringPair_agree hcommon hH hH'
    (show z ∈ (essentialZeroAdaptiveState δH).unprimed from hQδ hz)


/-- The exact arrow-support non-disagreement consumer on a genuine return
history whose selected circuit encloses the enlarged observation cube. -/
theorem exists_nativeReturn_properColors_arrowSupportAgreement
    {v : ℤ × ℤ} (r : ℕ) (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (n : ℕ)
    (h : SurvivingExtension γ a 0 h0 n)
    (hs : HasExactZeroFirstInsideEnclosing (colorCube v (r + 1)) B γ a h0 n h)
    (H H' : ℤ × ℤ → ℤ) (hH : IsHeight H) (hH' : IsHeight H')
    (hsource : ∀ z ∈ γ.enclosed, H z = extendedHeight γ h.1 z)
    (hdom : ∀ z ∈ γ.enclosed, |H' z| ≤ |H z|) :
    ∃ (new : AdaptiveLoopState v) (colors : M7.ProperColoring × M7.ProperColoring),
      colorCube v (r + 1) ⊆ new.unprimed ∧ CommonZeroHeightLoop new H H' ∧
      (∀ z, colors.1.1 z = ((commonZeroHeightPair new H H').1 z : ZMod 3) ∧
        colors.2.1 z = ((commonZeroHeightPair new H H').2 z : ZMod 3)) ∧
      colors ∉ finiteColoringDisagreement
        ((arrowObservationBox v r).biUnion arrowColorSupport) := by
  obtain ⟨new, colors, hQ, hcommon, hspec, heq⟩ :=
    exists_commonZeroProperColoring_output_of_exactZeroFirstInsideEnclosing
      (colorCube v (r + 1)) B γ a h0 n h hs H H' hH hH' hsource hdom
  refine ⟨new, colors, hQ, hcommon, hspec, ?_⟩
  apply not_finiteColoringDisagreement_biUnion_of_eq_on_colorCube_succ
    (c := colors.1) (c' := colors.2) (z := v) (R := r)
  intro z hz
  exact heq z hz

end

end SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client
