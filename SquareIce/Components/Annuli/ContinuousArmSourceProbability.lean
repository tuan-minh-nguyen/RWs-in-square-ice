import SquareIce.Components.Annuli.ContinuousArmSignTransfer
import SquareIce.DKKLM.Crossings.CrossingArmInput
import SquareIce.TorusLimit.FilledPlanarRegion
import SquareIce.InfiniteVolume.PhaseConditioning

set_option warningAsError true
open scoped ENNReal
open MeasureTheory Set Classical
namespace SquareIce
open Components InfiniteVolume ComponentBandBridge
noncomputable section

theorem measure_actualContinuousK_le_source_union
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {π : Measure Environment} {arrows : Ω → Environment}
    (harrows : AEMeasurable arrows μ) (hπ : Measure.map arrows μ = π)
    (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1) (m : ℕ) :
    π {ω | m ≤ actualContinuousK ω x r R hshift} ≤
      μ {s | m ≤ continuousSignedK (height s) x r R hshift 1 (-1)} +
      μ {s | m ≤ continuousSignedK (height s) x r R hshift (-1) 1} := by
  have hm : MeasurableSet {ω : Environment | m ≤ actualContinuousK ω x r R hshift} :=
    measurableSet_le measurable_const (measurable_actualContinuousK x hshift)
  rw [← hπ, Measure.map_apply_of_aemeasurable harrows hm]
  calc
    μ (arrows ⁻¹' {ω | m ≤ actualContinuousK ω x r R hshift}) ≤
        μ ({s | m ≤ continuousSignedK (height s) x r R hshift 1 (-1)} ∪
          {s | m ≤ continuousSignedK (height s) x r R hshift (-1) 1}) := by
      apply measure_mono_ae
      filter_upwards [hheight] with s hs hbad
      exact actualContinuousK_threshold_source_union (arrows s) (height s)
        (continuousArm_globalSign_of_heightRep hs.1 hs.2) x hshift hbad
    _ ≤ _ := measure_union_le _ _

theorem measure_actualContinuousK_quadratic_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {π : Measure Environment} {arrows : Ω → Environment}
    (harrows : AEMeasurable arrows μ) (hπ : Measure.map arrows μ = π)
    (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1) (m : ℕ) (β : ℝ)
    (hp : μ {s | m ≤ continuousSignedK (height s) x r R hshift 1 (-1)} ≤
      ENNReal.ofReal ((r / R) ^ (β * (m : ℝ)^2)))
    (hn : μ {s | m ≤ continuousSignedK (height s) x r R hshift (-1) 1} ≤
      ENNReal.ofReal ((r / R) ^ (β * (m : ℝ)^2))) :
    π {ω | m ≤ actualContinuousK ω x r R hshift} ≤
      2 * ENNReal.ofReal ((r / R) ^ (β * (m : ℝ)^2)) := by
  calc
    _ ≤ _ + _ := measure_actualContinuousK_le_source_union
      harrows hπ height hheight x hshift m
    _ ≤ _ + _ := add_le_add hp hn
    _ = _ := (two_mul _).symm

end
end SquareIce

namespace SquareIce.TorusLimit

open Components InfiniteVolume Metric

/-- A protective circuit bounds every filled planar component meeting the
closed inner box by the same outer box. -/
theorem filledPlanarComponent_subset_closedBall_of_protectiveEvent
    {ω : Environment} {a v : Lattice} {r R : ℝ} (hG : ω ∈ protectiveEvent a r R)
    (hr : 0 ≤ r) (hv : Pick.toReal v ∈ closedBall (Pick.toReal a) r) :
    filledPlanarRegion (connectedComponentIn
      (embeddedAgreementEdges (normalizedHeight ω))ᶜ (Pick.toReal v)) ⊆
        closedBall (Pick.toReal a) R := by
  obtain ⟨_, _, C, hann, hin⟩ := exists_innerAgreementCircuit_of_protectiveEvent hG
  exact filledPlanarComponent_subset_closedBall_of_annulus C hann hin hr hv

/-- The enclosing circuit bounds the planar radius throughout the inner box. -/
theorem not_planarComponentRadiusGt_of_mem_protectiveEvent
    {ω : Environment} {a v : Lattice} {r R L : ℝ} (hG : ω ∈ protectiveEvent a r R)
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hv : Pick.toReal v ∈ closedBall (Pick.toReal a) r)
    (hL : 1 + 2 * R ≤ L) :
    ¬ PlanarComponentRadiusGt (normalizedHeight ω) v L := by
  have hfill := filledPlanarComponent_subset_closedBall_of_protectiveEvent hG hr hv
  have hbounded := isBounded_closedBall.subset ((subset_filledPlanarRegion _).trans hfill)
  have hdiam := diam_le_of_subset_closedBall hR hfill
  exact fun h => h.elim (fun h => h hbounded) (fun h => by linarith)

/-- An increment masked by membership in a planar-radius interval above
the outer diameter bound vanishes throughout the smaller lattice box. -/
theorem eq_of_mem_protectiveEvent_of_masked_increment
    {ω : Environment} {a x : Lattice} {q : ℕ} {R L L' : ℝ}
    (hG : ω ∈ protectiveEvent a (q : ℝ) R) (hR : 0 ≤ R)
    (hL : 1 + 2 * R ≤ L) (hx : x ∈ centeredFaceBox a q)
    (u : Lattice → ℝ)
    (hu : ∀ {v w : Lattice}, Adjacent v w → EvenFace v →
      u w - u v =
        if 1 + diam (filledPlanarRegion (connectedComponentIn
          (embeddedAgreementEdges (normalizedHeight ω))ᶜ (Pick.toReal w))) ∈ Ioc L L' then
          ((normalizedHeight ω w - normalizedHeight ω v : ℤ) : ℝ)
        else 0) :
    u x = u a := by
  have hstep {v w : Lattice} (hvw : Adjacent v w) (hv : EvenFace v)
      (hw : w ∈ centeredFaceBox a q) : u w = u v := by
    have hbound := not_planarComponentRadiusGt_of_mem_protectiveEvent hG
      (Nat.cast_nonneg _) hR (toReal_mem_closedBall_of_mem_centeredFaceBox hw) hL
    apply sub_eq_zero.mp
    rw [hu hvw hv, if_neg]
    exact fun h => hbound (Or.inr h.1)
  induction reflTransGen_adjacent_mem_centeredFaceBox a q hx with
  | refl => rfl
  | @tail v w _ hE ih =>
    obtain ⟨hvw, hv, hw⟩ := hE
    rcases evenFace_or_oddFace v with he | ho
    · exact (hstep hvw he hw).trans (ih hv)
    · have he := evenFace_of_odd_adjacent (adjacent_symm hvw) ho
      exact (hstep (adjacent_symm hvw) he hv).symm.trans (ih hv)

end SquareIce.TorusLimit

namespace SquareIce.UnpinnedDKKLM

open Components InfiniteVolume TorusLimit Metric

variable {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
variable {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}

private theorem measure_firstDefect_le_of_source
    (S : SourceInput D μ arrows height) (a : Lattice) {r R : ℝ}
    (hr : 4 ≤ r) (hrR : r ≤ R / 2) (hshift : r + 1 ≤ R - 1) :
    D.π {ω | 1 ≤ actualContinuousK ω (Pick.toReal a) r R hshift} ≤
      ENNReal.ofReal (2 * (r / R) ^ S.beta) := by
  calc
    _ ≤ 2 * ENNReal.ofReal (Real.rpow (r / R) (S.beta * ((1 : ℕ) : ℝ) ^ 2)) :=
      measure_actualContinuousK_quadratic_tail
        S.arrows_aemeasurable S.map_arrows height S.heightRep_even
        (Pick.toReal a) hshift 1 S.beta
        (S.arm_plus (Pick.toReal a) R r 1 hr hrR hshift)
        (S.arm_minus (Pick.toReal a) R r 1 hr hrR hshift)
    _ = _ := by norm_num

end SquareIce.UnpinnedDKKLM

namespace SquareIce.TorusLimit

open InfiniteVolume Metric UnpinnedDKKLM

/-- The continuous first-defect bound controls failure of the real-annulus
protective event. -/
theorem measure_protectiveEvent_compl_le_of_source
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S : SourceInput D μ arrows height) (a : Lattice) {r R : ℝ}
    (hr : 4 ≤ r) (hrR : r ≤ R / 2) :
    D.π (protectiveEvent a r R)ᶜ ≤ ENNReal.ofReal (2 * (r / R) ^ S.beta) := by
  have hshift : r + 1 ≤ R - 1 := by linarith
  apply (measure_mono ?_).trans (measure_firstDefect_le_of_source S a hr hrR hshift)
  intro ω hω
  change 1 ≤ actualContinuousK ω (Pick.toReal a) r R hshift
  by_contra! hn
  have hzero : actualContinuousK ω (Pick.toReal a) r R hshift = 0 := by omega
  exact hω (Or.inl ((actualContinuousK_eq_zero_iff ω (Pick.toReal a) hshift).mp hzero).1)

end SquareIce.TorusLimit

namespace SquareIce.UnpinnedDKKLM

open Components InfiniteVolume TorusLimit Metric

/-- The planar-radius event in Lemma 3.5 is contained in the first-defect
event for the real annulus with radii 4 and L / 8. -/
theorem planarComponentRadiusGt_subset_firstDefect (seed : Lattice)
    {L : ℝ} (hL : 64 ≤ L) (hshift : (4 : ℝ) + 1 ≤ L / 8 - 1) :
    {ω : Environment | PlanarComponentRadiusGt (normalizedHeight ω) seed L} ⊆
      {ω : Environment | 1 ≤ actualContinuousK ω (Pick.toReal seed) 4 (L / 8) hshift} := by
  intro ω hbad
  change 1 ≤ actualContinuousK ω (Pick.toReal seed) 4 (L / 8) hshift
  by_contra! hn
  have hzero : actualContinuousK ω (Pick.toReal seed) 4 (L / 8) hshift = 0 := by omega
  have hG : ω ∈ protectiveEvent seed 4 (L / 8) :=
    Or.inl ((actualContinuousK_eq_zero_iff ω (Pick.toReal seed) hshift).mp hzero).1
  exact not_planarComponentRadiusGt_of_mem_protectiveEvent hG
    (by norm_num) (by linarith) (mem_closedBall_self (by norm_num)) (by linarith) hbad

/-- The planar-radius bound with the exponent of the continuous source. -/
theorem measure_planarComponentRadiusGt_le_of_source
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S : SourceInput D μ arrows height) (seed : Lattice) {L : ℝ} (hL : 64 ≤ L) :
    D.π {ω | PlanarComponentRadiusGt (normalizedHeight ω) seed L} ≤
      ENNReal.ofReal (2 * (32 / L) ^ S.beta) := by
  have hshift : (4 : ℝ) + 1 ≤ L / 8 - 1 := by linarith
  calc
    _ ≤ D.π {ω | 1 ≤ actualContinuousK ω (Pick.toReal seed) 4 (L / 8) hshift} :=
      measure_mono (planarComponentRadiusGt_subset_firstDefect seed hL hshift)
    _ ≤ ENNReal.ofReal (2 * (4 / (L / 8)) ^ S.beta) :=
      measure_firstDefect_le_of_source S seed (by norm_num) (by linarith) hshift
    _ = _ := by rw [div_div_eq_mul_div]; norm_num

open scoped Topology in
open Filter in
/-- At a fixed face the planar component is almost surely bounded under the
continuous circuit estimate. -/
theorem ae_isBounded_planarComponent_of_source
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S : SourceInput D μ arrows height) (seed : Lattice) :
    ∀ᵐ ω ∂D.π, Bornology.IsBounded
      (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
        (Pick.toReal seed)) := by
  let c := 2 * (32 : ℝ) ^ S.beta
  have hreal : Tendsto (fun L : ℝ => c * L ^ (-S.beta)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop S.beta_pos).const_mul c
  have hlim : Tendsto (fun L : ℝ => ENNReal.ofReal (c * L ^ (-S.beta)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hreal
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (64 : ℝ)] with L hL
  have hsubset : {ω | ¬ Bornology.IsBounded
      (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
        (Pick.toReal seed))} ⊆ {ω | PlanarComponentRadiusGt (normalizedHeight ω) seed L} :=
    fun _ h => Or.inl h
  calc
    _ ≤ ENNReal.ofReal (2 * (32 / L) ^ S.beta) :=
      (measure_mono hsubset).trans (measure_planarComponentRadiusGt_le_of_source S seed hL)
    _ = _ := by
      rw [Real.div_rpow (by norm_num) (by linarith : 0 ≤ L),
        Real.rpow_neg (by linarith : 0 ≤ L), div_eq_mul_inv, ← mul_assoc]

end SquareIce.UnpinnedDKKLM

namespace SquareIce.TorusLimit

open InfiniteVolume PhaseAugmented ComponentBandBridge UnpinnedDKKLM

/-- The protective event on the fair-phase augmentation, in the same
translated frame as the phase-dependent component field. -/
def phaseProtectiveEvent (a : Lattice) (r R : ℝ) : Set PhaseAugmented.Ω :=
  {x | translate (phaseAnchor x.2) x.1 ∈ protectiveEvent (a - phaseAnchor x.2) r R}

theorem measurableSet_phaseProtectiveEvent (a : Lattice) (r R : ℝ) :
    MeasurableSet (phaseProtectiveEvent a r R) := by
  have h : phaseProtectiveEvent a r R =
      ⋃ σ : Phase, (translate (phaseAnchor σ) ⁻¹' protectiveEvent
        (a - phaseAnchor σ) r R) ×ˢ {σ} := by
    ext x
    simp [phaseProtectiveEvent]
  rw [h]
  exact MeasurableSet.iUnion (fun σ =>
    ((measurableSet_protectiveEvent _ _ _).preimage (measurable_translate _)).prod
      (MeasurableSet.singleton σ))

/-- At either value of the checkerboard phase, the exact probability of the
failure is bounded by the power law with the manuscript's factor of two. -/
theorem measure_phaseConditional_protectiveEvent_compl_le_of_source
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : SourceInput D μ arrows height) (σ : Phase) (a : Lattice) {r R : ℝ}
    (hr : 4 ≤ r) (hrR : r ≤ R / 2) :
    let A := phaseProtectiveEvent a r R
    (law D) (Aᶜ ∩ (Set.univ ×ˢ {σ})) / (law D) (Set.univ ×ˢ {σ}) ≤
      ENNReal.ofReal (2 * (r / R) ^ S.beta) := by
  dsimp only
  apply measure_prod_phase_compl_div_le_of_fiber D _ (measurableSet_phaseProtectiveEvent _ _ _)
  change D.π (translate (phaseAnchor σ) ⁻¹' (protectiveEvent (a - phaseAnchor σ) r R)ᶜ) ≤ _
  rw [(D.stationary (phaseAnchor σ)).measure_preimage
    (measurableSet_protectiveEvent _ _ _).compl.nullMeasurableSet]
  exact measure_protectiveEvent_compl_le_of_source S (a - phaseAnchor σ) hr hrR

/-- The first-defect probability bound on the augmented stationary law. -/
theorem measure_phaseProtectiveEvent_compl_le_of_source
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : SourceInput D μ arrows height) (a : Lattice) {r R : ℝ}
    (hr : 4 ≤ r) (hrR : r ≤ R / 2) :
    (law D) (phaseProtectiveEvent a r R)ᶜ ≤ ENNReal.ofReal (2 * (r / R) ^ S.beta) := by
  change D.π.prod phaseLaw (phaseProtectiveEvent a r R)ᶜ ≤ _
  rw [Measure.prod_apply_symm (measurableSet_phaseProtectiveEvent a r R).compl]
  calc
    _ ≤ ∫⁻ _ : Phase, ENNReal.ofReal (2 * (r / R) ^ S.beta) ∂phaseLaw := by
      apply lintegral_mono
      intro σ
      let z := phaseAnchor σ
      change D.π (translate z ⁻¹' (protectiveEvent (a - z) r R)ᶜ) ≤ _
      rw [(D.stationary z).measure_preimage
        (measurableSet_protectiveEvent (a - z) r R).compl.nullMeasurableSet]
      exact measure_protectiveEvent_compl_le_of_source S (a - z) hr hrR
    _ = _ := by simp

/-- The same planar-radius bound in the translated frame of the phase field. -/
theorem not_planarComponentRadiusGt_of_mem_phaseProtectiveEvent
    {b : PhaseAugmented.Ω} {a v : Lattice} {r R L : ℝ}
    (hG : b ∈ phaseProtectiveEvent a r R) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hv : Pick.toReal v ∈ Metric.closedBall (Pick.toReal a) r) (hL : 1 + 2 * R ≤ L) :
    ¬ PlanarComponentRadiusGt (normalizedHeight (translate (phaseAnchor b.2) b.1))
      (v - phaseAnchor b.2) L := by
  apply not_planarComponentRadiusGt_of_mem_protectiveEvent hG hr hR _ hL
  simpa only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Pick.toReal, Prod.fst_sub,
    Prod.snd_sub, Int.cast_sub, sub_sub_sub_cancel_right] using hv

end SquareIce.TorusLimit
