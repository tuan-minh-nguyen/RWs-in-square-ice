import SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
import SquareIce.Components.EnclosingCircuitProbability

set_option warningAsError true

/-! Unelaborated O1 development candidate. The DKKLM unpinned
source need not be a deterministic representative on the arrow space.
Transport the exact two-circuit event from its original probability space. -/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory Set Classical
namespace SquareIce.Analysis.O2NativeCelwideFixedRatioProbability

open SquareIce Components InfiniteVolume TorusLimit
open SquareIce.RaySpinka.PlanarDuality SquareIce.PartialCircuitBlocking
open ComponentBandBridge ComponentBandBridge.ComponentNormalized
open ComponentBandBridge.O1O3ProtectiveBatch

noncomputable section

/-- Exterior selected spins, with the radius convention of the existing
square-annulus specialization. -/
def outsideSelectedSpin (seed : Lattice) (B : ℕ) (σ : Lattice → ℤ) :
    Lattice → ℤ :=
  fun z => if EvenFace z ∧ B < latticeRadius seed z then σ z else 0

/-- An annular signed circuit is measurable in the exterior selected
spins on every space carrying that spin field. -/
theorem spinAnnularCircuitEvent_mask_iff {σ : Lattice → ℤ}
    {seed : Lattice} {B r R : ℕ} (hBr : B < r) (sign : ℤ) :
    outsideSelectedSpin seed B σ ∈ spinAnnularCircuitEvent seed r R sign ↔
      σ ∈ spinAnnularCircuitEvent seed r R sign := by
  constructor
  · rintro ⟨γ, hγ, hann, hc, hi⟩
    have hm (z : Lattice) (hz : z ∈ γ) :
        outsideSelectedSpin seed B σ z = σ z := by
      have he := (List.forall_iff_forall_mem.mp hc.1.1 z hz).1
      have hr := (List.forall_iff_forall_mem.mp hann z hz).2
      simp [outsideSelectedSpin, he, hBr.trans_le hr]
    exact ⟨γ, hγ, hann, (signedAgreementCircuitSpin_congr_of_forall_mem hm).mp hc, hi⟩
  · rintro ⟨γ, hγ, hann, hc, hi⟩
    have hm (z : Lattice) (hz : z ∈ γ) :
        outsideSelectedSpin seed B σ z = σ z := by
      have he := (List.forall_iff_forall_mem.mp hc.1.1 z hz).1
      have hr := (List.forall_iff_forall_mem.mp hann z hz).2
      simp [outsideSelectedSpin, he, hBr.trans_le hr]
    exact ⟨γ, hγ, hann, (signedAgreementCircuitSpin_congr_of_forall_mem hm).mpr hc, hi⟩

theorem measurableSet_spinAnnularCircuitEvent_sourceExterior
    {Ω : Type*} (height : Ω → Lattice → ℤ)
    {seed : Lattice} {B r R : ℕ} (hBr : B < r) (sign : ℤ) :
    MeasurableSet[MeasurableSpace.comap
      (fun s => outsideSelectedSpin seed B (evenSpin (height s))) inferInstance]
      {s | evenSpin (height s) ∈ spinAnnularCircuitEvent seed r R sign} := by
  refine ⟨spinAnnularCircuitEvent seed r R sign,
    measurableSet_spinAnnularCircuitEvent seed r R sign, ?_⟩
  ext s
  exact spinAnnularCircuitEvent_mask_iff hBr sign

theorem mem_spinAnnularCircuitEvent_evenSpin_iff
    {h : Lattice → ℤ} {seed : Lattice} {r R : ℕ} {sign : ℤ} :
    evenSpin h ∈ spinAnnularCircuitEvent seed r R sign ↔
      Nonempty (JordanSignedCircuit h seed r R sign) := by
  constructor
  · rintro ⟨γ, hγ, hann, hc, hi⟩
    let C : SignedAgreementCircuit h sign γ :=
      (signedAgreementCircuitSpin_evenSpin h sign γ).mp hc
    exact ⟨{ circuit := γ, ann := hann, signed := C, seed_inside := hi }⟩
  · rintro ⟨C⟩
    exact ⟨C.circuit, C.signed.2.2.2, C.ann,
      (signedAgreementCircuitSpin_evenSpin h sign C.circuit).mpr C.signed,
      C.seed_inside⟩

/-- The two literal ratio-two source applications take place on the
unpinned ensemble, before reanchoring. The conditional source input is
the intersection-mass form already used in the represented-law client. -/
theorem mass_sq_le_unpinned_sourcePair
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (height : Ω → Lattice → ℤ) (p : ℝ≥0∞)
    (hsource : ∀ (seed : Lattice) (r : ℕ), 4 ≤ r →
      ∀ sign : ℤ, sign = 1 ∨ sign = -1 →
      ∀ E : Set Ω, MeasurableSet[MeasurableSpace.comap
        (fun s => outsideSelectedSpin seed (2*r) (evenSpin (height s))) inferInstance] E →
        p * μ E ≤ μ (E ∩ {s | evenSpin (height s) ∈ spinAnnularCircuitEvent seed r (2*r) sign}))
    (seed : Lattice) (A : ℕ) (hA : 4 ≤ 2*A) :
    p*p ≤ μ ({s | evenSpin (height s) ∈ spinAnnularCircuitEvent seed (2*A) (4*A) 1} ∩
      {s | evenSpin (height s) ∈ spinAnnularCircuitEvent seed (16*A) (32*A) (-1)}) := by
  let O : Set Ω := {s | evenSpin (height s) ∈ spinAnnularCircuitEvent seed (16*A) (32*A) (-1)}
  have ho0 := hsource seed (16*A) (by omega) (-1) (Or.inr rfl) Set.univ MeasurableSet.univ
  have ho : p ≤ μ O := by
    simpa only [O, measure_univ, mul_one, Set.univ_inter,
      show 2*(16*A) = 32*A by omega] using ho0
  have hm : MeasurableSet[MeasurableSpace.comap
      (fun s => outsideSelectedSpin seed (2*(2*A)) (evenSpin (height s))) inferInstance] O :=
    measurableSet_spinAnnularCircuitEvent_sourceExterior height (by omega) (-1)
  have hi := hsource seed (2*A) hA 1 (Or.inl rfl) O hm
  exact (mul_le_mul_of_nonneg_left ho (by positivity)).trans
    (by simpa only [O, Set.inter_comm, show 2*(2*A) = 4*A by omega] using hi)

/-- Keep the narrowed annuli in the normalized pair. Both orientations
are necessary since the unpinned origin spin need not be fixed. -/
theorem normalized_narrowedPair_of_unpinned {ω : Environment} {h : Lattice → ℤ}
    (hh : HeightRep ω h) (he : Even (h 0)) {seed : Lattice} {A : ℕ}
    (I : JordanSignedCircuit h seed (2*A) (4*A) 1)
    (O : JordanSignedCircuit h seed (16*A) (32*A) (-1)) :
    (Nonempty (JordanSignedCircuit (normalizedHeight ω) seed (2*A) (4*A) 1) ∧
      Nonempty (JordanSignedCircuit (normalizedHeight ω) seed (16*A) (32*A) (-1))) ∨
    (Nonempty (JordanSignedCircuit (normalizedHeight ω) seed (2*A) (4*A) (-1)) ∧
      Nonempty (JordanSignedCircuit (normalizedHeight ω) seed (16*A) (32*A) 1)) := by
  rw [normalizedHeight_eq_sub_origin hh]
  rcases signPow_eq_or (h 0 / 2) with hs | hs
  · left
    exact ⟨⟨by simpa [hs] using I.reanchor he⟩, ⟨by simpa [hs] using O.reanchor he⟩⟩
  · right
    exact ⟨⟨by simpa [hs] using I.reanchor he⟩, ⟨by simpa [hs] using O.reanchor he⟩⟩

/-- One application to the actual arrow marginal simultaneously supplies
the two-circuit event of celwide and the nested event of local protection.
No pinned positive-sign probability is inferred. -/
theorem mass_sq_le_actual_events_of_unpinned_source
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : Measure Environment} {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (p : ℝ≥0∞) (hsource : ∀ (seed : Lattice) (r : ℕ), 4 ≤ r →
      ∀ sign : ℤ, sign = 1 ∨ sign = -1 →
      ∀ E : Set Ω, MeasurableSet[MeasurableSpace.comap
        (fun s => outsideSelectedSpin seed (2*r) (evenSpin (height s))) inferInstance] E →
        p * μ E ≤ μ (E ∩ {s | evenSpin (height s) ∈ spinAnnularCircuitEvent seed r (2*r) sign}))
    (seed : Lattice) (A : ℕ) (hA : 4 ≤ 2*A) :
    p*p ≤ π (actualFixedRatioTwoOrientationCircuitEvent seed A) ∧
    p*p ≤ π (actualTwoOrientationNestedCircuitEvent seed (2*A) (32*A)) := by
  let E : Set Ω := {s | evenSpin (height s) ∈ spinAnnularCircuitEvent seed (2*A) (4*A) 1} ∩
      {s | evenSpin (height s) ∈ spinAnnularCircuitEvent seed (16*A) (32*A) (-1)}
  have hm : p*p ≤ μ E := mass_sq_le_unpinned_sourcePair height p hsource seed A hA
  have hp : ∀ᵐ s ∂μ, s ∈ E →
      arrows s ∈ actualFixedRatioTwoOrientationCircuitEvent seed A ∧
      arrows s ∈ actualTwoOrientationNestedCircuitEvent seed (2*A) (32*A) := by
    filter_upwards [hheight] with s hs hsE
    obtain ⟨I⟩ := mem_spinAnnularCircuitEvent_evenSpin_iff.mp hsE.1
    obtain ⟨O⟩ := mem_spinAnnularCircuitEvent_evenSpin_iff.mp hsE.2
    rcases normalized_narrowedPair_of_unpinned hs.1 hs.2 I O with ⟨⟨I'⟩, ⟨O'⟩⟩ | ⟨⟨I'⟩, ⟨O'⟩⟩
    · exact ⟨Or.inl ⟨⟨{ I' with ann := circuitInAnnulus_mono' (by omega) le_rfl I'.ann }⟩,
        ⟨{ O' with ann := circuitInAnnulus_mono' (by omega) le_rfl O'.ann }⟩⟩,
        Or.inr ⟨I'.nestedOfSeparated O' le_rfl (by omega) (by omega) (by omega)⟩⟩
    · exact ⟨Or.inr ⟨⟨{ I' with ann := circuitInAnnulus_mono' (by omega) le_rfl I'.ann }⟩,
        ⟨{ O' with ann := circuitInAnnulus_mono' (by omega) le_rfl O'.ann }⟩⟩,
        Or.inl ⟨I'.nestedOfSeparatedNegPos O' le_rfl (by omega) (by omega) (by omega)⟩⟩
  constructor
  · rw [← hπ, Measure.map_apply_of_aemeasurable harrows
      (measurableSet_actualFixedRatioTwoOrientationCircuitEvent (by omega : 0 < A))]
    apply hm.trans
    apply measure_mono_ae
    filter_upwards [hp] with s hs hsE
    exact (hs hsE).1
  · rw [← hπ, Measure.map_apply_of_aemeasurable harrows
      (measurableSet_actualTwoOrientationNestedCircuitEvent seed (2*A) (32*A))]
    apply hm.trans
    apply measure_mono_ae
    filter_upwards [hp] with s hs hsE
    exact (hs hsE).2

/-- The fixed inner radius four and outer radius 64 fit every L >= 512.
Widen only the outer annulus. -/
theorem mass_le_actualTwoOrientation_of_mass_at_64
    (D : StationaryModel) (seed : Lattice) {p : ℝ≥0∞}
    (h : p ≤ D.π (actualTwoOrientationNestedCircuitEvent seed 4 64))
    {L : ℝ} (hL : 512 ≤ L) :
    p ≤ D.π (actualTwoOrientationNestedCircuitEvent seed 4 ⌊L/8⌋₊) := by
  apply h.trans
  apply measure_mono
  have hR : 64 ≤ ⌊L/8⌋₊ := by
    apply (Nat.le_floor_iff (by linarith : 0 ≤ L/8)).mpr
    norm_num <;> linarith
  intro ω hω
  rcases hω with ⟨C⟩ | ⟨C⟩
  · exact Or.inl ⟨{ C with outer_ann := circuitInAnnulus_mono' le_rfl hR C.outer_ann,
      inner_ann := circuitInAnnulus_mono' le_rfl hR C.inner_ann }⟩
  · exact Or.inr ⟨{ C with outer_ann := circuitInAnnulus_mono' le_rfl hR C.outer_ann,
      inner_ann := circuitInAnnulus_mono' le_rfl hR C.inner_ann }⟩

/-- Use the actual two-orientation event for adjacent-face protection. -/
theorem mass_sq_le_adjacent_protective_of_unpinned_source
    {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = D.π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (p : ℝ≥0∞)
    (hsource : ∀ (seed : Lattice) (r : ℕ), 4 ≤ r →
      ∀ sign : ℤ, sign = 1 ∨ sign = -1 →
      ∀ E : Set Ω, MeasurableSet[MeasurableSpace.comap
        (fun s => outsideSelectedSpin seed (2*r) (evenSpin (height s))) inferInstance] E →
        p * μ E ≤ μ (E ∩ {s | evenSpin (height s) ∈ spinAnnularCircuitEvent seed r (2*r) sign}))
    {a x : Lattice} {q : ℕ} (L : ℝ) (hL : 512 ≤ L)
    (hax : Adjacent a x) (hxq : x ∈ centeredFaceBox a q) (hq : q < 4)
    (haR : a ∈ centeredFaceBox a ⌊L/8⌋₊)
    (hxR : x ∈ centeredFaceBox a ⌊L/8⌋₊)
    (hscale : 1+4*(⌊L/8⌋₊ : ℝ) ≤ B.scale) :
    p*p ≤ D.π {ω | ShellConstantBetween B a x ω} := by
  have hm := (mass_sq_le_actual_events_of_unpinned_source
    harrows hπ height hheight p hsource a 2 (by norm_num)).2
  have hm64 : p*p ≤ D.π (actualTwoOrientationNestedCircuitEvent a 4 64) := by
    simpa only [show 2*2 = (4 : ℕ) by norm_num,
      show 32*2 = (64 : ℕ) by norm_num] using hm
  apply (mass_le_actualTwoOrientation_of_mass_at_64 D a hm64 hL).trans
  let S : Set Lattice := {a, x}
  have haS : a ∈ S := by simp [S]
  have hxS : x ∈ S := by simp [S]
  have hstep : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a x :=
    Relation.ReflTransGen.tail Relation.ReflTransGen.refl ⟨hax, haS, hxS⟩
  have hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w := by
    intro w hw
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact hstep
  apply measure_twoOrientationNestedCircuit_le_measure_protective B S
    (fun w hw => ?_) hq (fun w hw => ?_) hroot hstep hscale
  · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · rw [mem_centeredFaceBox]
      simp
    · exact hxq
  · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact haR
    · exact hxR

end
end SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
