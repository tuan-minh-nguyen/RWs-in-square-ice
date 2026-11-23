import SquareIce.Components.MarkedActualBand

/-!
# Genuine checkerboard-phase component bands and marked translation

The selected checkerboard class in `ActualBandData` is phase zero.  For an odd
translation `z`, re-anchoring exchanges the two classes.  We prove the two
resulting spin formulas, including the minus sign in the phase-one opposite
spin `-evenSpin`.  A common gauge remains, and cancels in the signed component
summand.

With the fixed odd anchor `e = (1,0)`, phase one is therefore the literal
phase-zero component construction on the `e`-translated environment.  Its seed
in the original environment has even parity.  Translation of marked data is
allowed to shift the seeds and to use different representatives on the two
phase sectors.  No fixed-family invariance is asserted.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce

open InfiniteVolume
open ComponentTranslation

namespace ComponentTranslation

lemma oddFace_add_of_even_of_odd {x z : Lattice} (hx : EvenFace x)
    (hz : OddFace z) : OddFace (x + z) := by
  rcases hx with ⟨a, ha⟩
  rcases hz with ⟨b, hb⟩
  exact ⟨a + b, by simp only [Prod.fst_add, Prod.snd_add]; omega⟩

lemma evenFace_add_of_odd_of_odd {x z : Lattice} (hx : OddFace x)
    (hz : OddFace z) : EvenFace (x + z) := by
  rcases hx with ⟨a, ha⟩
  rcases hz with ⟨b, hb⟩
  exact ⟨a + b + 1, by simp only [Prod.fst_add, Prod.snd_add]; omega⟩

lemma evenFace_sub_of_odd_of_odd {x z : Lattice} (hx : EvenFace x)
    (hz : OddFace z) : OddFace (x - z) := by
  have hz' : OddFace (-z) := by
    rcases hz with ⟨a, ha⟩
    exact ⟨-a - 1, by simp; omega⟩
  exact oddFace_add_of_even_of_odd hx hz'

lemma oddFace_sub_of_odd_of_even {x z : Lattice} (hx : OddFace x)
    (hz : OddFace z) : EvenFace (x - z) := by
  have hz' : OddFace (-z) := by
    rcases hz with ⟨a, ha⟩
    exact ⟨-a - 1, by simp; omega⟩
  exact evenFace_add_of_odd_of_odd hx hz'

/-- After an odd translation, the phase-zero selected spin is the phase-one
selected spin, up to the common gauge `oddSpin h z`. -/
lemma evenSpin_translatedHeight_of_odd {h : Lattice → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : Lattice} (hz : OddFace z)
    {u : Lattice} (hu : EvenFace u) :
    evenSpin (translatedHeight h z) u =
      oddSpin h z * oddSpin h (u + z) := by
  have hze : Odd (h z) := odd_height h0 hh hz
  have hue : Odd (h (u + z)) :=
    odd_height h0 hh (oddFace_add_of_even_of_odd hu hz)
  have hq : translatedHeight h z u / 2 =
      (h (u + z) - 1) / 2 - (h z - 1) / 2 := by
    obtain ⟨a, ha⟩ := hze
    obtain ⟨b, hb⟩ := hue
    simp only [translatedHeight]
    omega
  rw [evenSpin, hq, signPow_sub, oddSpin, oddSpin]
  ring

/-- The phase-zero opposite spin after an odd translation is the phase-one
opposite spin `-evenSpin`, up to the same common gauge. -/
lemma oddSpin_translatedHeight_of_odd {h : Lattice → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z : Lattice} (hz : OddFace z)
    {v : Lattice} (hv : OddFace v) :
    oddSpin (translatedHeight h z) v =
      oddSpin h z * (-evenSpin h (v + z)) := by
  have hze : Odd (h z) := odd_height h0 hh hz
  have hve : Even (h (v + z)) :=
    even_height h0 hh (evenFace_add_of_odd_of_odd hv hz)
  have hq : (translatedHeight h z v - 1) / 2 =
      (h (v + z) / 2 - (h z - 1) / 2) - 1 := by
    obtain ⟨a, ha⟩ := hze
    obtain ⟨b, hb⟩ := hve
    simp only [translatedHeight]
    omega
  rw [oddSpin, hq, signPow_pred, oddSpin, evenSpin, signPow_sub]
  ring

/-- Environment-level selected-spin formula at an odd translation. -/
lemma evenSpin_normalizedHeight_translate_of_odd (ω : Environment)
    {z : Lattice} (hz : OddFace z) {u : Lattice} (hu : EvenFace u) :
    evenSpin (normalizedHeight (translate z ω)) u =
      oddSpin (normalizedHeight ω) z * oddSpin (normalizedHeight ω) (u + z) := by
  rw [normalizedHeight_translate]
  exact evenSpin_translatedHeight_of_odd (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hz hu

/-- Environment-level phase-one opposite-spin formula: the minus sign is
literal, and the common gauge is the selected spin at the odd new origin. -/
lemma oddSpin_normalizedHeight_translate_of_odd (ω : Environment)
    {z : Lattice} (hz : OddFace z) {v : Lattice} (hv : OddFace v) :
    oddSpin (normalizedHeight (translate z ω)) v =
      oddSpin (normalizedHeight ω) z * (-evenSpin (normalizedHeight ω) (v + z)) := by
  rw [normalizedHeight_translate]
  exact oddSpin_translatedHeight_of_odd (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hz hv

end ComponentTranslation

namespace ComponentBandBridge

open Components InfiniteVolume ComponentTranslation
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryModel

noncomputable section

/-- The fixed odd anchor used to switch checkerboard classes. -/
def phaseOneAnchor : Lattice := (1, 0)

lemma oddFace_phaseOneAnchor : OddFace phaseOneAnchor := by
  norm_num [phaseOneAnchor, OddFace, Int.odd_iff]

/-- Phase zero is evaluated in place; phase one is evaluated after the fixed
odd translation. -/
def phaseAnchor (σ : Phase) : Lattice := if σ = 0 then 0 else phaseOneAnchor

@[simp] lemma phaseAnchor_zero : phaseAnchor 0 = 0 := by simp [phaseAnchor]
@[simp] lemma phaseAnchor_one : phaseAnchor 1 = phaseOneAnchor := by
  simp [phaseAnchor]

lemma phase_anchor_eq_zero_or_one (σ : Phase) : σ = 0 ∨ σ = 1 := by
  fin_cases σ
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma phaseIncrement_eq_one_of_odd {z : Lattice} (hz : OddFace z) :
    phaseIncrement z = 1 := by
  unfold phaseIncrement
  rw [← Int.cast_add]
  exact hz.intCast_zmod_two

lemma oddFace_phaseAnchor_of_eq_one {σ : Phase} (hσ : σ = 1) :
    OddFace (phaseAnchor σ) := by
  subst σ
  exact oddFace_phaseOneAnchor

/-- The component fiber in the original height, indexed by its original even
seed.  This is the literal translate of the phase-zero complement component;
it is not a new proxy component relation. -/
def oddTranslatedFiber (h : Lattice → ℤ) (z seed : Lattice) : Set Lattice :=
  (fun w => w + z) '' complementComponent (translatedHeight h z) (seed - z)

lemma mem_oddTranslatedFiber {h : Lattice → ℤ} {z seed x : Lattice} :
    x ∈ oddTranslatedFiber h z seed ↔
      x - z ∈ complementComponent (translatedHeight h z) (seed - z) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [add_sub_cancel_right] using hy
  · intro hx
    exact ⟨x - z, hx, by abel⟩

lemma finite_oddTranslatedFiber {h : Lattice → ℤ} {z seed : Lattice}
    (hC : (complementComponent (translatedHeight h z) (seed - z)).Finite) :
    (oddTranslatedFiber h z seed).Finite := by
  exact hC.image (fun w => w + z)

/-- The potential transported back to the original even-seed fiber.  The gauge
factor is required by re-anchoring; it cancels against the opposite spin. -/
noncomputable def oddTranslatedPotential (h : Lattice → ℤ) (z seed : Lattice)
    (hC : (complementComponent (translatedHeight h z) (seed - z)).Finite)
    (x : Lattice) : ℤ :=
  oddSpin h z * componentPotential (translatedHeight h z) (seed - z) hC (x - z)

namespace ActualBandData

variable {ι : Type*} (B : ActualBandData ι)

/-- The even seed represented by `B.seed i` after switching to phase one. -/
def phaseOneSeed (i : ι) : Lattice := B.seed i + phaseOneAnchor

lemma evenFace_phaseOneSeed (i : ι) : EvenFace (B.phaseOneSeed i) :=
  evenFace_add_of_odd_of_odd (B.oddSeed i) oddFace_phaseOneAnchor

lemma phaseOneSeed_injective : Function.Injective B.phaseOneSeed := by
  intro i j hij
  apply B.seed_injective
  exact add_right_cancel hij

lemma phaseOneSeed_sub_anchor (i : ι) :
    B.phaseOneSeed i - phaseOneAnchor = B.seed i := by
  simp [phaseOneSeed]

/-- At phase one the active geometry is literally at the even original seed,
and membership is the phase-zero component membership at `x-e`. -/
lemma mem_phaseOneFiber (h : Lattice → ℤ) (i : ι) (x : Lattice) :
    x ∈ oddTranslatedFiber h phaseOneAnchor (B.phaseOneSeed i) ↔
      x - phaseOneAnchor ∈
        complementComponent (translatedHeight h phaseOneAnchor) (B.seed i) := by
  rw [mem_oddTranslatedFiber, B.phaseOneSeed_sub_anchor]

/-- Finiteness proof for the phase-zero representative of the original even
seed, kept explicit for dependent potential terms. -/
lemma phaseOneFiniteComponent (ω : Environment) (i : ι) :
    (complementComponent (translatedHeight (normalizedHeight ω) phaseOneAnchor)
      (B.phaseOneSeed i - phaseOneAnchor)).Finite := by
  rw [B.phaseOneSeed_sub_anchor]
  have hfin := B.finiteComponent (translate phaseOneAnchor ω) i
  rw [normalizedHeight_translate] at hfin
  exact hfin

/-- The original all-environment component-finiteness hypothesis supplies the
phase-one translated fibers as well; no additional finiteness field occurs. -/
lemma finite_phaseOneFiber (ω : Environment) (i : ι) :
    (oddTranslatedFiber (normalizedHeight ω) phaseOneAnchor
      (B.phaseOneSeed i)).Finite := by
  apply finite_oddTranslatedFiber
  rw [B.phaseOneSeed_sub_anchor]
  have hfin := B.finiteComponent (translate phaseOneAnchor ω) i
  rw [normalizedHeight_translate] at hfin
  exact hfin

/-- The genuine two-phase value attached to one phase-zero representative.
At phase one, `B.seed i` is the odd seed in the translated height and
`B.phaseOneSeed i` is its even seed in the original height. -/
noncomputable def phaseValue (σ : Phase) (x : Lattice) (ω : Environment) : ℝ :=
  B.value (x - phaseAnchor σ) (translate (phaseAnchor σ) ω)

@[simp] lemma phaseValue_zero (x : Lattice) (ω : Environment) :
    B.phaseValue 0 x ω = B.value x ω := by simp [phaseValue]

lemma phaseValue_one (x : Lattice) (ω : Environment) :
    B.phaseValue 1 x ω =
      B.value (x - phaseOneAnchor) (translate phaseOneAnchor ω) := by
  simp [phaseValue]

/-- Expanded phase-one sum.  In particular no independent signs, fixed-family
covariance, or replacement height are introduced. -/
lemma phaseValue_one_eq_sum (x : Lattice) (ω : Environment) :
    B.phaseValue 1 x ω = ∑ i ∈
      B.components (x - phaseOneAnchor) (translate phaseOneAnchor ω),
      (oddSpin (normalizedHeight (translate phaseOneAnchor ω)) (B.seed i) : ℝ) *
        (componentPotential (normalizedHeight (translate phaseOneAnchor ω))
          (B.seed i) (B.finiteComponent (translate phaseOneAnchor ω) i)
          (x - phaseOneAnchor) : ℝ) := by
  rw [phaseValue_one, B.value_eq_sum]

/-- Gauge cancellation identifies the phase-one opposite sign `-evenSpin` times
its transported potential with the phase-zero signed summand after an odd
translation. -/
lemma phaseOne_signedSummand_of_odd {h : Lattice → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z seed : Lattice} (hz : OddFace z)
    (hseed : OddFace seed)
    (hC : (complementComponent (translatedHeight h z) seed).Finite)
    (x : Lattice) :
    (-evenSpin h (seed + z) : ℝ) *
        ((oddSpin h z * componentPotential (translatedHeight h z) seed hC x : ℤ) : ℝ) =
      (oddSpin (translatedHeight h z) seed : ℝ) *
        (componentPotential (translatedHeight h z) seed hC x : ℝ) := by
  rw [oddSpin_translatedHeight_of_odd h0 hh hz hseed]
  have hg : (oddSpin h z : ℝ) * (oddSpin h z : ℝ) = 1 := by
    exact_mod_cast signPow_sq ((h z - 1) / 2)
  push_cast
  nlinarith

/-- Signed phase-one summand written wholly at the original even seed and
original evaluation point. -/
lemma phaseOne_signedSummand_original {h : Lattice → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {z seed : Lattice} (hz : OddFace z)
    (hseed : EvenFace seed)
    (hC : (complementComponent (translatedHeight h z) (seed - z)).Finite)
    (x : Lattice) :
    (-evenSpin h seed : ℝ) * (oddTranslatedPotential h z seed hC x : ℝ) =
      (oddSpin (translatedHeight h z) (seed - z) : ℝ) *
        (componentPotential (translatedHeight h z) (seed - z) hC (x - z) : ℝ) := by
  have hq : OddFace (seed - z) := evenFace_sub_of_odd_of_odd hseed hz
  have hs := phaseOne_signedSummand_of_odd h0 hh hz hq hC (x - z)
  simpa only [sub_add_cancel, oddTranslatedPotential] using hs

/-- The same band sum, written wholly in the original environment.  Every seed
is even, the opposite spin is literally `-evenSpin`, and the potential is the
transported potential on the corresponding original fiber. -/
lemma phaseValue_one_eq_original_sum (x : Lattice) (ω : Environment) :
    B.phaseValue 1 x ω = ∑ i ∈
      B.components (x - phaseOneAnchor) (translate phaseOneAnchor ω),
      (-evenSpin (normalizedHeight ω) (B.phaseOneSeed i) : ℝ) *
        (oddTranslatedPotential (normalizedHeight ω) phaseOneAnchor
          (B.phaseOneSeed i) (B.phaseOneFiniteComponent ω i) x : ℝ) := by
  rw [B.phaseValue_one_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  symm
  have hs := phaseOne_signedSummand_original (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) oddFace_phaseOneAnchor
    (B.evenFace_phaseOneSeed i) (B.phaseOneFiniteComponent ω i) x
  simpa only [B.phaseOneSeed_sub_anchor,
    normalizedHeight_translate_as_translatedHeight] using hs

/-- The displacement of the phase-zero representative needed for translation
from phase `σ` by `z`.  The target anchor is `phaseAnchor (σ + increment z)`. -/
def phaseDisplacement (σ : Phase) (z : Lattice) : Lattice :=
  phaseAnchor (σ + phaseIncrement z) + z - phaseAnchor σ

/-- This representative displacement is always even, including exactly the
odd translations which switch the checkerboard class. -/
lemma evenFace_phaseDisplacement (σ : Phase) (z : Lattice) :
    EvenFace (phaseDisplacement σ z) := by
  rcases Int.even_or_odd (z.1 + z.2) with hz | hz
  · have hz' : EvenFace z := hz
    have hi := phaseIncrement_eq_zero_of_even hz'
    rcases phase_anchor_eq_zero_or_one σ with rfl | rfl
    · simpa [phaseDisplacement, hi] using hz'
    · unfold phaseDisplacement
      rw [hi]
      simp only [add_zero, phaseAnchor_one]
      convert hz' using 1 <;> abel
  · have hz' : OddFace z := hz
    have hi := phaseIncrement_eq_one_of_odd hz'
    rcases phase_anchor_eq_zero_or_one σ with rfl | rfl
    · have he := oddFace_phaseOneAnchor
      have hsum : EvenFace (phaseOneAnchor + z) :=
        evenFace_add_of_odd_of_odd he hz'
      simpa [phaseDisplacement, hi] using hsum
    · have he := oddFace_phaseOneAnchor
      have hsub : EvenFace (z - phaseOneAnchor) :=
        oddFace_sub_of_odd_of_even hz' he
      have hone : (1 : Phase) + 1 = 0 := by decide
      simpa [phaseDisplacement, hi, hone, sub_eq_add_neg, add_comm, add_left_comm,
        add_assoc] using hsub

/-- The marked representative carried from phase `σ` by a translation `z`.
It changes for the two sectors; this is the necessary labelled-family action. -/
noncomputable def phaseTranslatedData (σ : Phase) (z : Lattice) : ActualBandData ι :=
  B.shiftedSeeds (phaseDisplacement σ z) (evenFace_phaseDisplacement σ z)

@[simp] lemma phaseTranslatedData_scale (σ : Phase) (z : Lattice) :
    (B.phaseTranslatedData σ z).scale = B.scale := rfl

/-- **Pointwise phase-switched covariance.**  The left family is the explicitly
seed-shifted representative on the source phase; the right is the original
marked band.  The formula covers odd `z`, hence is not the earlier even-only
shifted-seed theorem. -/
theorem phaseValue_phaseTranslatedData_translate (σ : Phase) (z x : Lattice)
    (ω : Environment) :
    (B.phaseTranslatedData σ z).phaseValue (σ + phaseIncrement z) x
        (translate z ω) = B.phaseValue σ (x + z) ω := by
  let a := phaseAnchor σ
  let b := phaseAnchor (σ + phaseIncrement z)
  let d := phaseDisplacement σ z
  have hd : EvenFace d := evenFace_phaseDisplacement σ z
  have henv : translate b (translate z ω) = translate d (translate a ω) := by
    rw [translate_translate, translate_translate]
    congr 1
    dsimp [d, b, a, phaseDisplacement]
    abel
  change (B.phaseTranslatedData σ z).value (x - b) (translate b (translate z ω)) =
    B.value ((x + z) - a) (translate a ω)
  rw [henv]
  change (B.shiftedSeeds d hd).value (x - b) (translate d (translate a ω)) = _
  rw [B.value_shiftedSeeds_translate d hd]
  apply congrArg (fun y : Lattice => B.value y (translate a ω))
  dsimp [d, b, a, phaseDisplacement]
  abel


/-- Evaluation is measurable on each literal phase sector. -/
lemma measurable_phaseValue (σ : Phase) (x : Lattice) :
    Measurable (fun ω => B.phaseValue σ x ω) := by
  exact (B.measurable_value _).comp (measurable_translate _)

lemma norm_phaseValue_le (σ : Phase) (x : Lattice) (ω : Environment) :
    ‖B.phaseValue σ x ω‖ ≤ B.sameScaleValueBound := by
  exact B.norm_value_le_sameScaleValueBound _ _

/-- The observable restricted to its genuine input phase sector.  Restriction
is needed for labelled data because the translated representative depends on
that input phase. -/
def sectorValue (σ : Phase) (x : Lattice) : Ω → ℝ := fun a =>
  if a.2 = σ then B.phaseValue σ x a.1 else 0

lemma measurable_sectorValue (σ : Phase) (x : Lattice) :
    Measurable (B.sectorValue σ x) := by
  exact Measurable.ite (measurable_snd (measurableSet_singleton σ))
    ((B.measurable_phaseValue σ x).comp measurable_fst) measurable_const

lemma norm_sectorValue_le (σ : Phase) (x : Lattice) (a : Ω) :
    ‖B.sectorValue σ x a‖ ≤ B.sameScaleValueBound := by
  by_cases h : a.2 = σ
  · simp only [sectorValue, if_pos h]
    exact B.norm_phaseValue_le σ x a.1
  · simp only [sectorValue, if_neg h, norm_zero]
    exact B.sameScaleValueBound_nonneg

/-- Pointwise covariance of the phase-sector observable under the actual
augmented translation. -/
theorem sectorValue_phaseTranslatedData_augTranslate (σ : Phase) (z x : Lattice)
    (a : Ω) :
    (B.phaseTranslatedData σ z).sectorValue (σ + phaseIncrement z) x
        (augTranslate z a) = B.sectorValue σ (x + z) a := by
  rcases a with ⟨ω, τ⟩
  by_cases hτ : τ = σ
  · subst τ
    have hleft : phaseIncrement z + σ = σ + phaseIncrement z := add_comm _ _
    simp only [sectorValue, augTranslate, hleft, if_true]
    simpa only [add_comm] using
      B.phaseValue_phaseTranslatedData_translate σ z x ω
  · have hleft : phaseIncrement z + τ ≠ σ + phaseIncrement z := by
      intro heq
      apply hτ
      apply add_left_cancel (a := phaseIncrement z)
      simpa only [add_comm] using heq
    simp only [sectorValue, augTranslate, hτ, hleft, if_false]

/-- The exact bounded `Lp` representative on one phase sector. -/
noncomputable def sectorBandLp (D : StationaryModel) (σ : Phase) (x : Lattice)
    (p : ℝ≥0∞) : Lp ℂ p (law D) := by
  have hm : Measurable (fun a : Ω => (B.sectorValue σ x a : ℂ)) :=
    Complex.measurable_ofReal.comp (B.measurable_sectorValue σ x)
  exact (MemLp.of_bound hm.aestronglyMeasurable B.sameScaleValueBound
    (ae_of_all _ (fun a => by
      simpa only [Complex.norm_real] using B.norm_sectorValue_le σ x a))).toLp _

lemma coeFn_sectorBandLp (D : StationaryModel) (σ : Phase) (x : Lattice)
    (p : ℝ≥0∞) :
    B.sectorBandLp D σ x p =ᵐ[law D] fun a => (B.sectorValue σ x a : ℂ) := by
  unfold sectorBandLp
  exact MemLp.coeFn_toLp _

/-- **Sector `Lp` covariance, including odd translations.** -/
theorem translateLp_sectorBandLp (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (σ : Phase) (z : Lattice) (x : Lattice) :
    PhaseAugmented.translateLp D p z
        ((B.phaseTranslatedData σ z).sectorBandLp D (σ + phaseIncrement z) x p) =
      B.sectorBandLp D σ (x + z) p := by
  apply Lp.ext
  filter_upwards [PhaseAugmented.coeFn_translateLp D p z
      ((B.phaseTranslatedData σ z).sectorBandLp D (σ + phaseIncrement z) x p),
    B.coeFn_sectorBandLp D σ (x + z) p,
    PhaseAugmented.ae_comp (PhaseAugmented.measurePreserving_augTranslate D z)
      ((B.phaseTranslatedData σ z).coeFn_sectorBandLp D
        (σ + phaseIncrement z) x p)] with a htrans hright hleft
  rw [htrans, hleft, hright]
  exact congrArg (fun r : ℝ => (r : ℂ))
    (B.sectorValue_phaseTranslatedData_augTranslate σ z x a)

/-- Both translated phase representatives, as an actual `Lp` observable on the
whole augmented space. -/
noncomputable def translatedPhaseBandLp (D : StationaryModel) (z x : Lattice)
    (p : ℝ≥0∞) : Lp ℂ p (law D) :=
  (B.phaseTranslatedData 0 z).sectorBandLp D (phaseIncrement z) x p +
    (B.phaseTranslatedData 1 z).sectorBandLp D (1 + phaseIncrement z) x p

/-- The two-phase marked observable, not the old phase-zero lift. -/
noncomputable def markedPhaseBandLp (D : StationaryModel) (x : Lattice)
    (p : ℝ≥0∞) : Lp ℂ p (law D) :=
  B.sectorBandLp D 0 x p + B.sectorBandLp D 1 x p

/-- **Full augmented-`Lp` covariance of the marked two-phase band.**
The source is the explicit pair of translated seed representatives, and the
target is the original pair.  No fixed `B` invariance is used. -/
theorem translateLp_translatedPhaseBandLp (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (z x : Lattice) :
    PhaseAugmented.translateLp D p z (B.translatedPhaseBandLp D z x p) =
      B.markedPhaseBandLp D (x + z) p := by
  unfold translatedPhaseBandLp markedPhaseBandLp
  rw [map_add]
  have h0 := B.translateLp_sectorBandLp D p 0 z x
  simp only [zero_add] at h0
  rw [h0, B.translateLp_sectorBandLp D p 1 z x]

/-- The original two-phase `Lp` vector evaluates to the literal component
band with the phase supplied by the augmented environment. -/
lemma coeFn_markedPhaseBandLp (D : StationaryModel) (x : Lattice) (p : ℝ≥0∞) :
    B.markedPhaseBandLp D x p =ᵐ[law D]
      fun a => (B.phaseValue a.2 x a.1 : ℂ) := by
  unfold markedPhaseBandLp
  filter_upwards [Lp.coeFn_add (B.sectorBandLp D 0 x p) (B.sectorBandLp D 1 x p),
    B.coeFn_sectorBandLp D 0 x p, B.coeFn_sectorBandLp D 1 x p]
    with a hadd hzero hone
  rw [hadd]
  simp only [Pi.add_apply, hzero, hone]
  rcases a with ⟨ω, σ⟩
  rcases phase_anchor_eq_zero_or_one σ with rfl | rfl <;>
    simp [sectorValue]

/-- The translated vector is likewise the literal pair of phase-dependent
seed-shifted component values. -/
lemma coeFn_translatedPhaseBandLp (D : StationaryModel) (z x : Lattice)
    (p : ℝ≥0∞) :
    B.translatedPhaseBandLp D z x p =ᵐ[law D]
      fun a => ((B.phaseTranslatedData (a.2 + phaseIncrement z) z).phaseValue
        a.2 x a.1 : ℂ) := by
  unfold translatedPhaseBandLp
  filter_upwards [Lp.coeFn_add
      ((B.phaseTranslatedData 0 z).sectorBandLp D (phaseIncrement z) x p)
      ((B.phaseTranslatedData 1 z).sectorBandLp D (1 + phaseIncrement z) x p),
    (B.phaseTranslatedData 0 z).coeFn_sectorBandLp D (phaseIncrement z) x p,
    (B.phaseTranslatedData 1 z).coeFn_sectorBandLp D (1 + phaseIncrement z) x p]
    with a hadd hzero hone
  rw [hadd]
  simp only [Pi.add_apply, hzero, hone]
  rcases a with ⟨ω, σ⟩
  have htwo : (1 : Phase) + 1 = 0 := by decide
  rcases phase_anchor_eq_zero_or_one (phaseIncrement z) with hi | hi <;>
    rcases phase_anchor_eq_zero_or_one σ with rfl | rfl <;>
    simp [sectorValue, hi, htwo]

/-- Norm invariance follows from the genuine precomposition isometry. -/
theorem norm_translatedPhaseBandLp (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (z x : Lattice) :
    ‖B.translatedPhaseBandLp D z x p‖ = ‖B.markedPhaseBandLp D (x + z) p‖ := by
  have h := congrArg norm (B.translateLp_translatedPhaseBandLp D p z x)
  simpa only [PhaseAugmented.norm_translateLp] using h

end ActualBandData

end
end ComponentBandBridge
end SquareIce
