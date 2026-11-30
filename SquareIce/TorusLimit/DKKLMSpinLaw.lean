import SquareIce.TorusLimit.DKKLMSpinProjection

/-!
# The E8 density on the finite spin sample space

A spin field satisfies the E8 condition when it has an integer height
lift with all closed gains in `8ℤ`. The proof below recovers the genuine
torus arrows from such a lift. It identifies the entire support carrier
before imposing the two auxiliary-edge restrictions.
-/

open scoped ENNReal NNReal
open SquareIce.Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

/-- The height-lift formulation of the E8 condition on the spin fields.
Values at zero are represented by zero and two. The difference between
any two lifts of the same face is a height gain along a closed torus walk. -/
def IsE8SpinField (L : ℕ) (σ : Vertex L → Bool) : Prop :=
  ∃ h : Lattice → ℤ, OneLipschitz h ∧ (h 0 = 0 ∨ h 0 = 2) ∧
    (∀ x y, vertexMod L x = vertexMod L y → (8 : ℤ) ∣ h y - h x) ∧
    ∀ x, (if σ (vertexMod L x) then (1 : ℤ) else -1) = faceSpin h x

private lemma exists_periodicLift_eq_of_eight_dvd {L : ℕ} [NeZero L]
    (h : Lattice → ℤ) (hh : OneLipschitz h)
    (he : ∀ x y, vertexMod L x = vertexMod L y → (8 : ℤ) ∣ h y - h x) :
    ∃ ω : IceEnvironment L, periodicLift ω = arrowOfHeight h hh := by
  let Ω := arrowOfHeight h hh
  have hstable (i : Axis) {x y : Lattice} (hxy : vertexMod L x = vertexMod L y) :
      arrow i Ω x = arrow i Ω y := by
    have hmain := he x y hxy
    have hoff (v : Lattice) : (8 : ℤ) ∣ h (y - v) - h (x - v) := by
      apply he
      rw [vertexMod_sub, vertexMod_sub, hxy]
    have hdiv : (8 : ℤ) ∣ arrow i Ω y - arrow i Ω x := by
      fin_cases i
      · change (8 : ℤ) ∣ (h y - h (y - (0, 1))) - (h x - h (x - (0, 1)))
        rw [show (h y - h (y - (0, 1))) - (h x - h (x - (0, 1))) =
          (h y - h x) - (h (y - (0, 1)) - h (x - (0, 1))) by ring]
        exact dvd_sub hmain (hoff (0, 1))
      · change (8 : ℤ) ∣ (h (y - (1, 0)) - h y) - (h (x - (1, 0)) - h x)
        rw [show (h (y - (1, 0)) - h y) - (h (x - (1, 0)) - h x) =
          (h (y - (1, 0)) - h (x - (1, 0))) - (h y - h x) by ring]
        exact dvd_sub (hoff (1, 0)) hmain
    obtain ⟨k, hk⟩ := hdiv
    have hx := arrow_pm i Ω x
    have hy := arrow_pm i Ω y
    omega
  let cfg : Configuration L := ⟨fun v i => arrowOfInteger (arrow i Ω (vertexRep L v))⟩
  have hc (v : Vertex L) (i : Axis) :
      arrowIntValue (cfg.arrow v i) = arrow i Ω (vertexRep L v) :=
    arrowIntValue_arrowOfInteger (arrow_pm i Ω (vertexRep L v))
  have hice : IceConfiguration cfg := by
    intro v
    have hp (i : Axis) : arrow i Ω (vertexRep L (v - step L i)) =
        arrow i Ω (vertexRep L v - InfiniteVolume.step i) := by
      apply hstable i
      rw [vertexMod_vertexRep, vertexMod_sub, vertexMod_vertexRep, vertexMod_step]
    simp only [IceAt, Fin.sum_univ_two, ← coe_arrowIntValue, hc, hp]
    have hi := Ω.ice (vertexRep L v)
    exact_mod_cast hi
  refine ⟨⟨cfg, hice⟩, ?_⟩
  apply Environment.ext <;> funext x
  · change arrowIntValue (cfg.arrow (vertexMod L x) 0) = arrow 0 Ω x
    rw [hc]
    exact hstable 0 (vertexMod_vertexRep _ _)
  · change arrowIntValue (cfg.arrow (vertexMod L x) 1) = arrow 1 Ω x
    rw [hc]
    exact hstable 1 (vertexMod_vertexRep _ _)

/-- Recover the torus arrows and gauge from a lift with unit steps,
origin value zero or two, and every period gain in `8ℤ`. -/
theorem exists_gaugeHeight_eq_of_e8_lift {L : ℕ} [NeZero L]
    (h : Lattice → ℤ) (hh : OneLipschitz h) (h0 : h 0 = 0 ∨ h 0 = 2)
    (he : ∀ x y, vertexMod L x = vertexMod L y → (8 : ℤ) ∣ h y - h x) :
    ∃ a : E8Environment L × Bool, gaugeHeight a = h := by
  obtain ⟨ω, hω⟩ := exists_periodicLift_eq_of_eight_dvd h hh he
  have hnorm : normalizedHeight (periodicLift ω) = fun z => h z - h 0 := by
    symm
    apply normalizedHeight_unique (by simp)
    intro x
    rw [hω]
    simpa only [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] using arrowOfHeight_rep h hh x
  have h8 : HasEightPeriodGains L (normalizedHeight (periodicLift ω)) := by
    apply (hasEightPeriodGains_iff_same_residue ω).mpr
    intro x y hxy
    simpa only [hnorm, sub_sub_sub_cancel_right] using he x y hxy
  let g := decide (h 0 = 2)
  have hg : twoGaugeOffset g = h 0 := by rcases h0 with h0 | h0 <;> simp [g, twoGaugeOffset, h0]
  refine ⟨(⟨ω, h8⟩, g), ?_⟩
  funext x
  change normalizedHeight (periodicLift ω) x + twoGaugeOffset g = h x
  rw [hnorm, hg, sub_add_cancel]

/-- Every spin field with the source E8 height lift is represented by
the arrows and gauge used in this construction. -/
theorem isE8SpinField_iff_exists_torusSpin {L : ℕ} [NeZero L] (hL : Even L)
    (σ : Vertex L → Bool) : IsE8SpinField L σ ↔ ∃ a : E8Environment L × Bool, torusSpin a = σ := by
  constructor
  · rintro ⟨h, hh, h0, he, hspin⟩
    obtain ⟨a, ha⟩ := exists_gaugeHeight_eq_of_e8_lift h hh h0 he
    refine ⟨a, ?_⟩
    funext v
    have hread := hspin (vertexRep L v)
    rw [vertexMod_vertexRep, ← ha, ← torusSpin_vertexMod hL, vertexMod_vertexRep] at hread
    cases hσ : σ v <;> cases hs : torusSpin a v <;> simp_all
  · rintro ⟨a, rfl⟩
    refine ⟨gaugeHeight a, ?_, ?_, ?_, torusSpin_vertexMod hL a⟩
    · intro x y hxy
      simpa only [gaugeHeight, add_sub_add_right_eq_sub] using
        normalizedHeight_oneLipschitz (periodicLift a.1.1) x y hxy
    · cases hg : a.2 <;> simp [gaugeHeight, hg]
    · intro x y hxy
      simpa only [gaugeHeight, add_sub_add_right_eq_sub] using
        (hasEightPeriodGains_iff_same_residue a.1.1).mp a.1.2 x y hxy

/-- The even agreement edges directly on the spin sample space. -/
noncomputable def spinEvenAgreements {L : ℕ} [NeZero L] (σ : Vertex L → Bool) : Finset (Vertex L) :=
  Finset.univ.filter (fun x => σ (vertexMod L (evenDiagonal (vertexRep L x)).1) =
    σ (vertexMod L (evenDiagonal (vertexRep L x)).2))

/-- The odd agreements indexed by the same squares as their even duals. -/
noncomputable def spinOddAgreements {L : ℕ} [NeZero L] (σ : Vertex L → Bool) : Finset (Vertex L) :=
  Finset.univ.filter (fun x => σ (vertexMod L (oddDiagonal (vertexRep L x)).1) =
    σ (vertexMod L (oddDiagonal (vertexRep L x)).2))

/-- The numerator of (313)--(315) on the spin sample space. -/
noncomputable def spinStateWeight {L : ℕ} [NeZero L] (c : ℝ≥0) (s : SpinState L) : ℝ≥0 := by
  classical
  let A := spinEvenAgreements s.1
  let D := spinOddAgreements s.1
  exact if IsE8SpinField L s.1 ∧ Admissible A D s.2 then
    c ^ A.card * c⁻¹ ^ s.2.card * (1 - c⁻¹) ^ (A \ s.2).card else 0

/-- The normalized law on the two spin fields and the auxiliary edges
has the literal E8 support and the normalized density of (313)--(315). -/
theorem spinPMF_apply_eq_weight (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (s : SpinState L) :
    spinPMF L c hc s = (spinStateWeight c s : ℝ≥0∞) / (normalizer L c : ℝ≥0∞) := by
  classical
  rcases s with ⟨σ, B⟩
  by_cases hE : IsE8SpinField L σ
  · obtain ⟨a, rfl⟩ := (isE8SpinField_iff_exists_torusSpin hL σ).mp hE
    have he : spinEvenAgreements (torusSpin a) = evenAgreements a.1.1 := by
      ext x
      simpa only [spinEvenAgreements, Finset.mem_filter, Finset.mem_univ, true_and] using
        (mem_evenAgreements_iff_torusSpin hL a x).symm
    have ho : spinOddAgreements (torusSpin a) = oddAgreements a.1.1 := by
      ext x
      simpa only [spinOddAgreements, Finset.mem_filter, Finset.mem_univ, true_and] using
        (mem_oddAgreements_iff_torusSpin hL a x).symm
    change spinPMF L c hc (toSpinState (a, B)) = _
    rw [spinPMF_apply_toSpinState L hL, spinStateWeight]
    simp only [hE, true_and, he, ho, stateWeight, auxiliaryWeight_eq_source c hc]
  · simp only [spinStateWeight, hE, false_and, if_false, ENNReal.coe_zero, ENNReal.zero_div]
    rw [spinPMF, PMF.map_apply]
    have hne (a : State L) : (σ, B) ≠ toSpinState a := by
      intro ha
      exact hE ((isE8SpinField_iff_exists_torusSpin hL σ).mpr
        ⟨a.1, (congrArg Prod.fst ha).symm⟩)
    simp only [if_neg (hne _), tsum_zero]

end SquareIce.TorusLimit.DKKLMAuxiliary
