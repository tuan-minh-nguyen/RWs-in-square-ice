/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.PhaseZeroScalarCoefficientBridge
import SquareIce.InfiniteVolume.NativeUnphasedPromotionObstruction

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- Extend values prescribed at the origin and one odd anchor to an
environment-dependent face function by even translations.  No odd covariance
is built into this definition. -/
noncomputable def evenAnchorExtension (a : Lattice) (v₀ vₐ : Environment → ℝ)
    (ω : Environment) (x : Lattice) : ℝ := by
  classical
  exact if EvenFace x then v₀ (translate x ω) else vₐ (translate (x - a) ω)

@[simp] theorem evenAnchorExtension_zero (a : Lattice) (v₀ vₐ : Environment → ℝ)
    (ω : Environment) : evenAnchorExtension a v₀ vₐ ω 0 = v₀ ω := by
  classical
  have h0 : EvenFace (0 : Lattice) := by simp [EvenFace]
  simp [evenAnchorExtension, h0]

@[simp] theorem evenAnchorExtension_self {a : Lattice} (ha : OddFace a)
    (v₀ vₐ : Environment → ℝ) (ω : Environment) :
    evenAnchorExtension a v₀ vₐ ω a = vₐ ω := by
  classical
  simp [evenAnchorExtension, not_evenFace_of_oddFace ha]

/-- Even covariance is automatic for the two-anchor extension. -/
theorem evenAnchorExtension_translate_even (a : Lattice) (v₀ vₐ : Environment → ℝ)
    {z : Lattice} (hz : EvenFace z) (x : Lattice) (ω : Environment) :
    evenAnchorExtension a v₀ vₐ (translate z ω) x =
      evenAnchorExtension a v₀ vₐ ω (x + z) := by
  classical
  by_cases hx : EvenFace x
  · have hxz : EvenFace (x + z) := (ComponentTranslation.evenFace_add_iff hz).2 hx
    simp only [evenAnchorExtension, hx, hxz, if_pos, translate_translate]
  · have hox : OddFace x := (evenFace_or_oddFace x).resolve_left hx
    have hoxz : OddFace (x + z) := (ComponentTranslation.oddFace_add_iff hz).2 hox
    have hxz : ¬ EvenFace (x + z) := not_evenFace_of_oddFace hoxz
    simp [evenAnchorExtension, hx, hxz, translate_translate]
    rw [show x - a + z = x + z - a by abel]

/-- Package a bounded measurable two-anchor extension.  Its bound and
measurability hypotheses are only those of the two prescribed face values. -/
noncomputable def evenAnchorExtensionField {a : Lattice} (_ha : OddFace a)
    (v₀ vₐ : Environment → ℝ) {C : ℝ}
    (h₀ : Measurable v₀) (hₐ : Measurable vₐ)
    (hb₀ : ∀ ω, ‖v₀ ω‖ ≤ C) (hbₐ : ∀ ω, ‖vₐ ω‖ ≤ C) :
    BoundedEvenCovariantFaceField where
  toFun := evenAnchorExtension a v₀ vₐ
  measurable_toFun x := by
    classical
    by_cases hx : EvenFace x
    · simp only [evenAnchorExtension, hx, if_pos]
      exact h₀.comp (measurable_translate x)
    · simp [evenAnchorExtension, hx]
      exact hₐ.comp (measurable_translate (x - a))
  bound := C
  norm_le ω x := by
    classical
    by_cases hx : EvenFace x
    · simpa only [evenAnchorExtension, hx, if_pos] using hb₀ (translate x ω)
    · simpa [evenAnchorExtension, hx] using hbₐ (translate (x - a) ω)
  covariant z hz ω x := evenAnchorExtension_translate_even a v₀ vₐ hz x ω

@[simp] theorem evenAnchorExtensionField_zero {a : Lattice} (ha : OddFace a)
    (v₀ vₐ : Environment → ℝ) {C : ℝ}
    (h₀ : Measurable v₀) (hₐ : Measurable vₐ)
    (hb₀ : ∀ ω, ‖v₀ ω‖ ≤ C) (hbₐ : ∀ ω, ‖vₐ ω‖ ≤ C) (ω : Environment) :
    (evenAnchorExtensionField ha v₀ vₐ h₀ hₐ hb₀ hbₐ).toFun ω 0 = v₀ ω :=
  evenAnchorExtension_zero a v₀ vₐ ω

@[simp] theorem evenAnchorExtensionField_self {a : Lattice} (ha : OddFace a)
    (v₀ vₐ : Environment → ℝ) {C : ℝ}
    (h₀ : Measurable v₀) (hₐ : Measurable vₐ)
    (hb₀ : ∀ ω, ‖v₀ ω‖ ≤ C) (hbₐ : ∀ ω, ‖vₐ ω‖ ≤ C) (ω : Environment) :
    (evenAnchorExtensionField ha v₀ vₐ h₀ hₐ hb₀ hbₐ).toFun ω a = vₐ ω :=
  evenAnchorExtension_self ha v₀ vₐ ω

/-- The canonical two-phase field associated with an even-covariant scalar
field.  Phase `σ` is evaluated after translating by `phaseAnchor σ`. -/
noncomputable def phaseFieldOfEven (H : BoundedEvenCovariantFaceField) :
    BoundedCovariantPhaseFaceField where
  toFun σ ω x := H.toFun (translate (phaseAnchor σ) ω) (x - phaseAnchor σ)
  measurable_toFun σ x :=
    (H.measurable_toFun (x - phaseAnchor σ)).comp
      (measurable_translate (phaseAnchor σ))
  bound := H.bound
  norm_le σ ω x := H.norm_le _ _
  covariant σ z ω x := by
    have ha : OddFace phaseOneAnchor := oddFace_phaseOneAnchor
    rcases evenFace_or_oddFace z with hz | hz
    · rw [phaseIncrement_eq_zero_of_even hz, add_zero]
      rcases phase_anchor_eq_zero_or_one σ with rfl | rfl
      · simpa only [phaseAnchor_zero, translate_zero, sub_zero] using
          H.covariant z hz ω x
      · change H.toFun (translate phaseOneAnchor (translate z ω))
          (x - phaseOneAnchor) =
          H.toFun (translate phaseOneAnchor ω) (x + z - phaseOneAnchor)
        rw [show translate phaseOneAnchor (translate z ω) =
          translate z (translate phaseOneAnchor ω) by
            rw [translate_translate, translate_translate, add_comm]]
        rw [H.covariant z hz]
        rw [show x - phaseOneAnchor + z = x + z - phaseOneAnchor by abel]
    · rw [phaseIncrement_eq_one_of_odd hz]
      rcases phase_anchor_eq_zero_or_one σ with rfl | rfl
      · simp only [show (0 : Phase) + 1 = 1 by decide,
          phaseAnchor_zero, phaseAnchor_one, translate_zero, sub_zero]
        change H.toFun (translate phaseOneAnchor (translate z ω))
          (x - phaseOneAnchor) = H.toFun ω (x + z)
        have hw : EvenFace (phaseOneAnchor + z) :=
          ComponentTranslation.evenFace_add_of_odd_of_odd ha hz
        rw [translate_translate]
        calc
          H.toFun (translate (phaseOneAnchor + z) ω) (x - phaseOneAnchor) =
              H.toFun ω ((x - phaseOneAnchor) + (phaseOneAnchor + z)) :=
            H.covariant _ hw _ _
          _ = H.toFun ω (x + z) := by rw [show
            (x - phaseOneAnchor) + (phaseOneAnchor + z) = x + z by abel]
      · simp only [show (1 : Phase) + 1 = 0 by decide,
          phaseAnchor_zero, phaseAnchor_one, translate_zero, sub_zero]
        change H.toFun (translate z ω) x =
          H.toFun (translate phaseOneAnchor ω) (x + z - phaseOneAnchor)
        have hw : EvenFace (z - phaseOneAnchor) := evenFace_sub_of_oddFace hz ha
        have hcomm : translate z ω = translate (z - phaseOneAnchor)
            (translate phaseOneAnchor ω) := by
          rw [translate_translate, sub_add_cancel]
        rw [hcomm, H.covariant (z - phaseOneAnchor) hw]
        rw [show x + (z - phaseOneAnchor) = x + z - phaseOneAnchor by abel]

/-- Phase zero of a covariant phase field is even covariant. -/
noncomputable def phaseZeroEvenField (F : BoundedCovariantPhaseFaceField) :
    BoundedEvenCovariantFaceField where
  toFun := F.toFun 0
  measurable_toFun := F.measurable_toFun 0
  bound := F.bound
  norm_le := F.norm_le 0
  covariant z hz ω x := by
    have h := F.covariant 0 z ω x
    rw [phaseIncrement_eq_zero_of_even hz, add_zero] at h
    exact h

/-- A finite-range scalar field is in particular bounded and covariant.  A
uniform bound at the origin transports to every face by covariance. -/
noncomputable def scalarBoundedCovariantField
    (G : FiniteRangeFaceField) : BoundedCovariantFaceField := by
  let C := Classical.choose (G.data.bound_comp (fun H : Lattice → ℝ => H 0))
  have hC : ∀ a, ‖G.data.toFun a 0‖ ≤ C :=
    Classical.choose_spec (G.data.bound_comp (fun H : Lattice → ℝ => H 0))
  exact
    { toFun := G.data.toFun
      measurable_toFun x := (measurable_pi_apply x).comp G.data.measurable_toFun
      bound := C
      norm_le ω x := by
        have h := hC (translate x ω)
        rw [G.covariant x ω 0, zero_add] at h
        exact h
      covariant := G.covariant }

/-- The origin and negative-`x` agreements in the current interface already
force the scalar promoter to agree with phase zero at every face. -/
theorem ae_scalar_eq_phaseZero_of_faceAgreement (D : StationaryModel)
    (G : FiniteRangeFaceField) (F : BoundedCovariantPhaseFaceField)
    (A : PhaseZeroScalarFaceAgreement D G F) (x : Lattice) :
    ∀ᵐ ω ∂D.π, G.data.toFun ω x = F.toFun 0 ω x := by
  apply ae_eq_of_covariant_zero_and_odd D (phaseZeroEvenField F)
    (scalarBoundedCovariantField G) (a := -step 0)
    (by norm_num [OddFace, Int.odd_iff, step])
  · filter_upwards [A.origin] with ω hω
    exact hω.symm
  · filter_upwards [A.negX] with ω hω
    exact hω.symm

/-- **Phase-blindness obstruction.**  A scalar promoter for the four omitted
faces forces the two phase representatives to coincide almost everywhere at
every face.  Thus it cannot retain the odd-translation information of a
genuinely two-phase field. -/
theorem ae_phaseOne_eq_phaseZero_of_faceAgreement (D : StationaryModel)
    (G : FiniteRangeFaceField) (F : BoundedCovariantPhaseFaceField)
    (A : PhaseZeroScalarFaceAgreement D G F) (x : Lattice) :
    ∀ᵐ ω ∂D.π, F.toFun 1 ω x = F.toFun 0 ω x := by
  let a := phaseOneAnchor
  have ha : OddFace a := oddFace_phaseOneAnchor
  have heq := ae_scalar_eq_phaseZero_of_faceAgreement D G F A
  have htrans : ∀ᵐ ω ∂D.π,
      F.toFun 1 (translate a ω) x = F.toFun 0 (translate a ω) x := by
    filter_upwards [D.ae_translate a (heq x), heq (x + a)] with ω h₀ h₁
    calc
      F.toFun 1 (translate a ω) x = F.toFun 0 ω (x + a) := by
        have h := F.covariant 0 a ω x
        rw [phaseIncrement_eq_one_of_odd ha, zero_add] at h
        exact h
      _ = G.data.toFun ω (x + a) := h₁.symm
      _ = G.data.toFun (translate a ω) x := (G.covariant a ω x).symm
      _ = F.toFun 0 (translate a ω) x := h₀
  filter_upwards [D.ae_translate (-a) htrans] with ω hω
  simpa only [translate_translate, add_neg_cancel, translate_zero] using hω

/-- Conversely, phase-blindness is sufficient for almost-everywhere full
covariance of phase zero.  It does not supply an exact covariant finite-range
function representative; that separate assertion remains in the promoter. -/
theorem ae_phaseZero_covariant_of_phaseOne_eq_zero (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField)
    (h : ∀ x : Lattice, ∀ᵐ ω ∂D.π, F.toFun 1 ω x = F.toFun 0 ω x)
    (z x : Lattice) :
    ∀ᵐ ω ∂D.π, F.toFun 0 (translate z ω) x = F.toFun 0 ω (x + z) := by
  rcases evenFace_or_oddFace z with hz | hz
  · exact ae_of_all _ (fun ω => (phaseZeroEvenField F).covariant z hz ω x)
  · filter_upwards [D.ae_translate z (h x)] with ω hω
    calc
      F.toFun 0 (translate z ω) x = F.toFun 1 (translate z ω) x := hω.symm
      _ = F.toFun 0 ω (x + z) := by
        have hc := F.covariant 0 z ω x
        rw [phaseIncrement_eq_one_of_odd hz, zero_add] at hc
        exact hc

/-- On the intended native cumulative field, a promoter forces the literal
phase-one anchored representative to equal the original unphased cumulative
field at every face.  This is the exact additional anchor-independence
condition left by the scalar bridge. -/
theorem ae_nativePhaseOne_eq_unphased_of_faceAgreement (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (G : FiniteRangeFaceField)
    (A : PhaseZeroScalarFaceAgreement D G
      (cumulativeNormalizedPhaseField D hfinite N)) (x : Lattice) :
    ∀ᵐ ω ∂D.π,
      (cumulativeNormalizedPhaseField D hfinite N).toFun 1 ω x =
        (cumulativeUnphasedFaceField D hfinite N).toFun ω x := by
  filter_upwards [ae_phaseOne_eq_phaseZero_of_faceAgreement D G _ A x] with ω hω
  rw [hω, cumulativeNormalizedPhaseField_zero_eq_unphased]

@[simp] theorem phaseFieldOfEven_zero_apply (H : BoundedEvenCovariantFaceField)
    (ω : Environment) (x : Lattice) :
    (phaseFieldOfEven H).toFun 0 ω x = H.toFun ω x := by
  simp [phaseFieldOfEven]

theorem phaseFieldOfEven_one_apply (H : BoundedEvenCovariantFaceField)
    (ω : Environment) (x : Lattice) :
    (phaseFieldOfEven H).toFun 1 ω x =
      H.toFun (translate phaseOneAnchor ω) (x - phaseOneAnchor) := by
  simp [phaseFieldOfEven]

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
