import SquareIce.Components.ActualLocalReconstruction
import SquareIce.Components.O1ExactCrossingSourceTransfer
import SquareIce.Components.PhaseSwitchedActualBand
import SquareIce.InfiniteVolume.PhaseConditioning
import SquareIce.TorusLimit.ActualComponentPotentialValues

/-!
# Local reconstruction with a checkerboard phase

We keep the whole polygon in the real annulus of Proposition 3.11.
The deterministic reconstruction uses the arrows in the larger box.
The conditional probability bound uses the continuous counter in the
cited Duminil-Copin–Kozlowski–Krachun–Lamers–Manolescu estimate.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Metric MeasureTheory
open scoped ENNReal

namespace SquareIce.TorusLimit

open InfiniteVolume PhaseAugmented ComponentBandBridge UnpinnedDKKLM

noncomputable section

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

/-- The checkerboard phase and the actual arrows based in the centred box.
A Boolean records whether the arrow is positive. -/
def phaseArrowRecord (a : Lattice) (n : ℕ) (x : PhaseAugmented.Ω) :
    Phase × (Axis → ↥(centeredFaceBox a n) → Bool) :=
  (x.2, fun i z => decide (arrow i x.1 z = 1))

theorem measurable_phaseArrowRecord (a : Lattice) (n : ℕ) :
    Measurable (phaseArrowRecord a n) := by
  refine measurable_snd.prodMk (measurable_pi_lambda _ (fun i => measurable_pi_lambda _ ?_))
  intro z
  exact (measurable_of_countable (fun j : ℤ => decide (j = 1))).comp
    ((measurable_arrow _ z).comp measurable_fst)

private theorem arrow_eq_of_phaseArrowRecord_eq
    {x y : PhaseAugmented.Ω} {a z : Lattice} {n : ℕ}
    (h : phaseArrowRecord a n x = phaseArrowRecord a n y)
    (hz : z ∈ centeredFaceBox a n) (i : Axis) : arrow i x.1 z = arrow i y.1 z := by
  have hb := congrArg (fun record => record.2 i ⟨z, hz⟩) h
  change decide (arrow i x.1 z = 1) = decide (arrow i y.1 z = 1) at hb
  rcases arrow_pm i x.1 z with hx | hx <;> rcases arrow_pm i y.1 z with hy | hy <;>
    simp_all

private theorem arrow_eq_translate_of_phaseArrowRecord_eq
    {x y : PhaseAugmented.Ω} {a b z : Lattice} {m n : ℕ}
    (hmn : m ≤ n) (h : phaseArrowRecord a n x = phaseArrowRecord a n y)
    (hz : z ∈ centeredFaceBox (a - b) m) (i : Axis) :
    arrow i (translate b x.1) z = arrow i (translate b y.1) z := by
  rw [arrow_translate, arrow_translate]
  apply arrow_eq_of_phaseArrowRecord_eq h
  rw [mem_centeredFaceBox] at hz ⊢
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hz ⊢
  omega

/-- The phase and arrows in the observation box determine the protective
event of Proposition 3.11. -/
theorem phaseProtectiveEvent_factorsThrough (a : Lattice) {r R : ℝ} (hR : 0 ≤ R) :
    (fun x : PhaseAugmented.Ω => x ∈ phaseProtectiveEvent a r R).FactorsThrough
      (phaseArrowRecord a ⌊2 * R⌋₊) := by
  intro x y h
  have hphase : x.2 = y.2 := congrArg Prod.fst h
  change (translate (phaseAnchor x.2) x.1 ∈ protectiveEvent (a - phaseAnchor x.2) r R) =
    (translate (phaseAnchor y.2) y.1 ∈ protectiveEvent (a - phaseAnchor y.2) r R)
  rw [← hphase]
  exact propext (mem_protectiveEvent_iff_of_arrow_agreement hR
    (fun z hz i => arrow_eq_translate_of_phaseArrowRecord_eq
      (Nat.floor_mono (by linarith)) h hz i))

/-- The external boundary sign equals the value of the raw potential on
the component. Multiplication by this sign gives the absolute potential. -/
theorem abs_componentPotential_eq_seed_mul (h : Lattice → ℤ) {u : Lattice}
    (hu : OddFace u) (hf : (complementComponent h u).Finite) (z : Lattice) :
    |componentPotential h u hf z| = componentPotential h u hf u * componentPotential h u hf z := by
  rcases componentPotential_values_up_to_sign h hu hf z with hz | hz | hz
  · simp [hz]
  · rcases componentPotential_seed_eq_one_or_neg_one h hu hf with hs | hs <;> simp [hz, hs]
  · rcases componentPotential_seed_eq_one_or_neg_one h hu hf with hs | hs <;> norm_num [hz, hs]

/-- In the frame for the common phase, the observation box determines the
actual planar component at every selected face in the central quarter-box
and its exterior-sign-normalized potential. The fill and its diameter
follow by applying the respective functions to the component equality. -/
theorem component_eq_of_phaseArrowRecord_eq
    {x y : PhaseAugmented.Ω} {a v : Lattice} {r R : ℝ}
    (hr : 16 ≤ r) (hrR : 2 * r ≤ R)
    (hv : OddFace (v - phaseAnchor x.2))
    (hvs : Pick.toReal v ∈ closedBall (Pick.toReal a) (r / 4))
    (hp : x ∈ phaseProtectiveEvent a r R)
    (h : phaseArrowRecord a ⌊2 * R⌋₊ x = phaseArrowRecord a ⌊2 * R⌋₊ y) :
    let b := phaseAnchor x.2
    let u := v - b
    let h₁ := normalizedHeight (translate b x.1)
    let h₂ := normalizedHeight (translate b y.1)
    ∃ (hf : (complementComponent h₁ u).Finite) (hg : (complementComponent h₂ u).Finite),
      connectedComponentIn (embeddedAgreementEdges h₁)ᶜ (Pick.toReal u) =
        connectedComponentIn (embeddedAgreementEdges h₂)ᶜ (Pick.toReal u) ∧
      ∀ z, componentPotential h₁ u hf u * componentPotential h₁ u hf z =
        componentPotential h₂ u hg u * componentPotential h₂ u hg z := by
  let b := phaseAnchor x.2
  have hR : 0 ≤ R := by linarith
  have hfloor : ⌊R⌋₊ + 1 ≤ ⌊2 * R⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    linarith [Nat.floor_le hR]
  have hvt : Pick.toReal (v - b) ∈ closedBall (Pick.toReal (a - b)) (r / 4) := by
    simpa only [mem_closedBall, Prod.dist_eq, Real.dist_eq, Pick.toReal, Prod.fst_sub,
      Prod.snd_sub, Int.cast_sub, sub_sub_sub_cancel_right] using hvs
  obtain ⟨hf, hg, heq, hpot⟩ := planarComponent_and_absPotential_eq_of_protective_arrow_agreement
    hv hvt (by linarith) (by linarith) hR hp
    (fun z hz i => arrow_eq_translate_of_phaseArrowRecord_eq hfloor h hz i)
  refine ⟨hf, hg, heq, fun z => ?_⟩
  rw [← abs_componentPotential_eq_seed_mul _ hv hf, ← abs_componentPotential_eq_seed_mul _ hv hg]
  exact hpot z

/-- The continuous first-defect bound of Proposition 3.4 controls failure
of the real-annulus protective event. -/
theorem measure_protectiveEvent_compl_le_of_source
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : SourceInput D μ arrows height) (a : Lattice) {r R : ℝ}
    (hr : 4 ≤ r) (hrR : r ≤ R / 2) :
    D.π (protectiveEvent a r R)ᶜ ≤ ENNReal.ofReal (2 * (r / R) ^ S.beta) := by
  have hshift : r + 1 ≤ R - 1 := by linarith
  have htail := (toCrossingArmTails S).quadratic_arm_tail a R r 1 hr hrR
  simp only [toCrossingArmTails_K_valid S _ a hshift, Nat.cast_one, one_pow, mul_one] at htail
  refine (measure_mono ?_).trans htail
  intro ω hω
  change 1 ≤ actualContinuousK ω (Pick.toReal a) r R hshift
  by_contra! hn
  have hzero : actualContinuousK ω (Pick.toReal a) r R hshift = 0 := by omega
  exact hω (Or.inl ((actualContinuousK_eq_zero_iff ω (Pick.toReal a) hshift).mp hzero).1)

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

end
end SquareIce.TorusLimit
