import SquareIce.Components.ZeroWindingFibreFiniteEnergy

set_option autoImplicit false
set_option warningAsError true

/-!
# The probability-normalized frozen-fibre defect

On a complete complementary-even-spin fibre with an off-orbit retained event,
`legalFlip` is an explicit involution between the legal minus and legal plus
parts. Its conditional atom masses agree. Consequently the frozen-minus
conditional mass is the exact deficit of the plus mass below one half, after
accounting for frozen-plus configurations. No comparison between the frozen
classes is assumed.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment
open SquareIce.Environment.Torus SquareIce.InfiniteVolume
open scoped BigOperators ENNReal Classical

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect

open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy

noncomputable section

/-- The literal legal-centre insertion is an involution between the legal
minus and legal plus portions of one retained remote fibre. -/
noncomputable def remoteLegalSignEquiv {n : ℕ} [NeZero n] {z : Lattice}
    {C : Finset (TorusHeight n)} {h : TorusHeight n}
    (hC : OffOrbitEvent z C) :
    {g : TorusHeight n // g ∈ remoteLegalMinus z C h} ≃
      {g : TorusHeight n // g ∈ remoteLegalPlus z C h} where
  toFun g := ⟨legalFlip g.1 z,
    legalFlip_mem_remoteLegalPlus_of_remoteLegalMinus
      (offOrbitEvent_legalFlip_invariant hC) g.2⟩
  invFun g := ⟨legalFlip g.1 z,
    legalFlip_mem_remoteLegalMinus_of_remoteLegalPlus
      (offOrbitEvent_legalFlip_invariant hC) g.2⟩
  left_inv g := by
    apply Subtype.ext
    exact legalFlip_legalFlip g.1 (mem_remoteLegalMinus.mp g.2).2.1
  right_inv g := by
    apply Subtype.ext
    exact legalFlip_legalFlip g.1 (mem_remoteLegalPlus.mp g.2).2.1

/-- The underlying map of `remoteLegalSignEquiv` is exactly `legalFlip`. -/
@[simp] lemma remoteLegalSignEquiv_apply {n : ℕ} [NeZero n] {z : Lattice}
    {C : Finset (TorusHeight n)} {h : TorusHeight n}
    (hC : OffOrbitEvent z C)
    (g : {g : TorusHeight n // g ∈ remoteLegalMinus z C h}) :
    ((remoteLegalSignEquiv hC g : {g : TorusHeight n //
      g ∈ remoteLegalPlus z C h}) : TorusHeight n) = legalFlip g.1 z := rfl

/-- Legal-sign pairing preserves each atom of the literal uniform conditional
law on the complete remote fibre. -/
theorem remoteEvenSpinConditionalLaw_remoteLegalSignEquiv {n : ℕ} [NeZero n]
    {z : Lattice} {C : Finset (TorusHeight n)} {h : TorusHeight n}
    (hC : OffOrbitEvent z C)
    (g : {g : TorusHeight n // g ∈ remoteLegalMinus z C h}) :
    remoteEvenSpinConditionalLaw z C h (remoteLegalSignEquiv hC g).1 =
      remoteEvenSpinConditionalLaw z C h g.1 := by
  have hg : g.1 ∈ remoteFibre z C h := (mem_remoteLegalMinus.mp g.2).1
  have hflip : legalFlip g.1 z ∈ remoteFibre z C h :=
    legalFlip_mem_remoteFibre (offOrbitEvent_legalFlip_invariant hC) hg
      (mem_remoteLegalMinus.mp g.2).2.1
  change remoteEvenSpinConditionalLaw z C h (legalFlip g.1 z) =
    remoteEvenSpinConditionalLaw z C h g.1
  rw [remoteEvenSpinConditionalLaw_apply_of_mem hflip,
    remoteEvenSpinConditionalLaw_apply_of_mem hg]

/-- Legal-plus mass under the same conditional fibre law used by
`remotePlusProbability`. -/
def remoteLegalPlusProbability {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : ℝ :=
  ∑ g ∈ remoteLegalPlus z C h, (remoteEvenSpinConditionalLaw z C h g).toReal

/-- Legal-minus mass under the same conditional fibre law used by
`remotePlusProbability`. -/
def remoteLegalMinusProbability {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : ℝ :=
  ∑ g ∈ remoteLegalMinus z C h, (remoteEvenSpinConditionalLaw z C h g).toReal

/-- The legal-sign equivalence is probability preserving in the strong summed
sense, not only configuration by configuration. -/
theorem remoteLegalMinusProbability_eq_remoteLegalPlusProbability {n : ℕ} [NeZero n]
    {z : Lattice} {C : Finset (TorusHeight n)}
    (hC : OffOrbitEvent z C) (h : TorusHeight n) :
    remoteLegalMinusProbability z C h = remoteLegalPlusProbability z C h := by
  classical
  unfold remoteLegalMinusProbability remoteLegalPlusProbability
  apply Finset.sum_bij (fun g _ => legalFlip g z)
  · intro g hg
    exact legalFlip_mem_remoteLegalPlus_of_remoteLegalMinus
      (offOrbitEvent_legalFlip_invariant hC) hg
  · intro b hb c hc heq
    have hfb := (mem_remoteLegalMinus.mp hb).2.1
    have hfc := (mem_remoteLegalMinus.mp hc).2.1
    calc
      b = legalFlip (legalFlip b z) z := (legalFlip_legalFlip b hfb).symm
      _ = legalFlip (legalFlip c z) z := by rw [heq]
      _ = c := legalFlip_legalFlip c hfc
  · intro b hb
    refine ⟨legalFlip b z,
      legalFlip_mem_remoteLegalMinus_of_remoteLegalPlus
        (offOrbitEvent_legalFlip_invariant hC) hb, ?_⟩
    exact legalFlip_legalFlip b (mem_remoteLegalPlus.mp hb).2.1
  · intro g hg
    have h := remoteEvenSpinConditionalLaw_remoteLegalSignEquiv hC ⟨g, hg⟩
    simpa only [remoteLegalSignEquiv_apply] using
      congrArg ENNReal.toReal h.symm

/-- Frozen-plus mass under the same conditional fibre law used by
`remotePlusProbability`. -/
def remoteFrozenPlusProbability {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : ℝ :=
  ∑ g ∈ remoteFrozenPlus z C h, (remoteEvenSpinConditionalLaw z C h g).toReal

/-- Frozen-minus mass under the same conditional fibre law used by
`remotePlusProbability`. -/
def remoteFrozenMinusProbability {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : ℝ :=
  ∑ g ∈ remoteFrozenMinus z C h, (remoteEvenSpinConditionalLaw z C h g).toReal

/-- On one remote fibre, plus mass divides exactly into legal-plus and
frozen-plus mass. -/
theorem remotePlusProbability_eq_legalPlus_add_frozenPlus {n : ℕ} [NeZero n]
    (z : Lattice) (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    remotePlusProbability z C h =
      remoteLegalPlusProbability z C h + remoteFrozenPlusProbability z C h := by
  classical
  unfold remotePlusProbability remoteLegalPlusProbability remoteFrozenPlusProbability
  have hleft : (remotePlus z C h).filter (fun g => LegalCenter n g z) =
      remoteLegalPlus z C h := by
    ext g
    simp [remotePlus, remoteLegalPlus, remoteLegal, and_assoc, and_left_comm]
    tauto
  have hright : (remotePlus z C h).filter (fun g => ¬ LegalCenter n g z) =
      remoteFrozenPlus z C h := by
    ext g
    simp [remotePlus, remoteFrozenPlus, remoteFrozen, and_assoc, and_left_comm]
    tauto
  have hsum := Finset.sum_filter_add_sum_filter_not (remotePlus z C h)
    (fun g => LegalCenter n g z)
    (fun g => (remoteEvenSpinConditionalLaw z C h g).toReal)
  rw [hleft, hright] at hsum
  exact hsum.symm

/-- The total remote-fibre mass partitions into the legal and frozen signed
classes. All four sums use the same normalized conditional atoms. -/
theorem remoteTotalProbability_eq_legalFrozen_signed_sum {n : ℕ} [NeZero n]
    (z : Lattice) (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    remoteTotalProbability z C h =
      remoteLegalPlusProbability z C h + remoteLegalMinusProbability z C h +
        remoteFrozenPlusProbability z C h + remoteFrozenMinusProbability z C h := by
  classical
  unfold remoteTotalProbability remoteLegalPlusProbability remoteLegalMinusProbability
    remoteFrozenPlusProbability remoteFrozenMinusProbability
  have hspin (t : Finset (TorusHeight n)) :
      (∑ g ∈ t.filter (fun g => evenSpin g.1.1 z = 1),
        (remoteEvenSpinConditionalLaw z C h g).toReal) +
      (∑ g ∈ t.filter (fun g => evenSpin g.1.1 z = -1),
        (remoteEvenSpinConditionalLaw z C h g).toReal) =
      ∑ g ∈ t, (remoteEvenSpinConditionalLaw z C h g).toReal := by
    have hsum := Finset.sum_filter_add_sum_filter_not t
      (fun g : TorusHeight n => evenSpin g.1.1 z = 1)
      (fun g => (remoteEvenSpinConditionalLaw z C h g).toReal)
    have hnot : t.filter (fun g : TorusHeight n => ¬ evenSpin g.1.1 z = 1) =
        t.filter (fun g : TorusHeight n => evenSpin g.1.1 z = -1) := by
      ext g
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hg, hn⟩
        refine ⟨hg, ?_⟩
        rcases evenSpin_eq_or g.1.1 z with hp | hm
        · exact (hn hp).elim
        · exact hm
      · rintro ⟨hg, hm⟩
        refine ⟨hg, ?_⟩
        rw [hm]
        norm_num
    rwa [hnot] at hsum
  have hlegalSpin := hspin (remoteLegal z C h)
  have hfrozenSpin := hspin (remoteFrozen z C h)
  have hsplit := Finset.sum_filter_add_sum_filter_not (remoteFibre z C h)
    (fun g => LegalCenter n g z)
    (fun g => (remoteEvenSpinConditionalLaw z C h g).toReal)
  change (∑ g ∈ remoteLegal z C h, (remoteEvenSpinConditionalLaw z C h g).toReal) +
      (∑ g ∈ remoteFrozen z C h, (remoteEvenSpinConditionalLaw z C h g).toReal) =
      ∑ g ∈ remoteFibre z C h, (remoteEvenSpinConditionalLaw z C h g).toReal at hsplit
  rw [← hlegalSpin, ← hfrozenSpin] at hsplit
  simpa only [remoteLegalPlus, remoteLegalMinus, remoteFrozenPlus,
    remoteFrozenMinus, add_assoc] using hsplit.symm

/-- The frozen-plus conditional mass is its literal cardinality ratio. -/
theorem remoteFrozenPlusProbability_eq_div {n : ℕ} [NeZero n]
    (z : Lattice) (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    remoteFrozenPlusProbability z C h =
      (remoteFrozenPlus z C h).card / (remoteFibre z C h).card := by
  classical
  unfold remoteFrozenPlusProbability
  calc
    (∑ g ∈ remoteFrozenPlus z C h, (remoteEvenSpinConditionalLaw z C h g).toReal) =
        ∑ _g ∈ remoteFrozenPlus z C h, ((remoteFibre z C h).card : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [remoteEvenSpinConditionalLaw_apply_of_mem
        (mem_remoteFrozenPlus.mp hg).1]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    _ = (remoteFrozenPlus z C h).card * ((remoteFibre z C h).card : ℝ)⁻¹ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = (remoteFrozenPlus z C h).card / (remoteFibre z C h).card := by
      rw [div_eq_mul_inv]

/-- The frozen-minus conditional mass is its literal cardinality ratio. -/
theorem remoteFrozenMinusProbability_eq_div {n : ℕ} [NeZero n]
    (z : Lattice) (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    remoteFrozenMinusProbability z C h =
      (remoteFrozenMinus z C h).card / (remoteFibre z C h).card := by
  classical
  unfold remoteFrozenMinusProbability
  calc
    (∑ g ∈ remoteFrozenMinus z C h, (remoteEvenSpinConditionalLaw z C h g).toReal) =
        ∑ _g ∈ remoteFrozenMinus z C h, ((remoteFibre z C h).card : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [remoteEvenSpinConditionalLaw_apply_of_mem
        (mem_remoteFrozenMinus.mp hg).1]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    _ = (remoteFrozenMinus z C h).card * ((remoteFibre z C h).card : ℝ)⁻¹ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = (remoteFrozenMinus z C h).card / (remoteFibre z C h).card := by
      rw [div_eq_mul_inv]

/-- **Normalized frozen-fibre conservation law.** Twice the plus mass plus
the frozen-minus mass equals the total fibre mass plus the frozen-plus mass.
The only premise is invariance of the retained event under an off-orbit
insertion; there is no frozen-class comparison hypothesis. -/
theorem two_mul_remotePlusProbability_add_remoteFrozenMinusProbability {n : ℕ}
    [NeZero n] {z : Lattice} {C : Finset (TorusHeight n)}
    (hC : OffOrbitEvent z C) (h : TorusHeight n) :
    2 * remotePlusProbability z C h + remoteFrozenMinusProbability z C h =
      remoteTotalProbability z C h + remoteFrozenPlusProbability z C h := by
  rw [remotePlusProbability_eq_legalPlus_add_frozenPlus,
    remoteTotalProbability_eq_legalFrozen_signed_sum]
  have hpair := remoteLegalMinusProbability_eq_remoteLegalPlusProbability hC h
  linarith

/-- With the total conditional mass displayed as one, the frozen-minus mass
is the exact normalized defect relative to the legal sign pairing. -/
theorem two_mul_remotePlusProbability_add_remoteFrozenMinusProbability_eq
    {n : ℕ} [NeZero n] {z : Lattice} {C : Finset (TorusHeight n)}
    (hC : OffOrbitEvent z C) (h : TorusHeight n) :
    2 * remotePlusProbability z C h + remoteFrozenMinusProbability z C h =
      1 + remoteFrozenPlusProbability z C h := by
  rw [two_mul_remotePlusProbability_add_remoteFrozenMinusProbability hC h,
    remoteTotalProbability_eq_one]

/-- If a retained fibre has no frozen-plus completion, frozen-minus mass is
exactly its plus-probability blocker. In particular, an upper bound on the
frozen-minus mass strictly below one yields a uniform positive lower bound on
plus mass, without any `hfrozen` comparison. -/
theorem remotePlusProbability_eq_one_sub_remoteFrozenMinusProbability_div_two
    {n : ℕ} [NeZero n] {z : Lattice} {C : Finset (TorusHeight n)}
    (hC : OffOrbitEvent z C) {h : TorusHeight n}
    (hplus : remoteFrozenPlus z C h = ∅) :
    remotePlusProbability z C h =
      (1 - remoteFrozenMinusProbability z C h) / 2 := by
  have hzero : remoteFrozenPlusProbability z C h = 0 := by
    rw [remoteFrozenPlusProbability_eq_div, hplus]
    simp
  have hdefect := two_mul_remotePlusProbability_add_remoteFrozenMinusProbability_eq
    hC h
  rw [hzero, add_zero] at hdefect
  linarith

/-- A fibre-wise frozen-minus mass bound gives a corresponding plus lower
bound on every retained fibre with no frozen-plus completion. -/
theorem one_sub_div_two_le_remotePlusProbability_of_remoteFrozenMinusProbability_le
    {n : ℕ} [NeZero n] {z : Lattice} {C : Finset (TorusHeight n)}
    (hC : OffOrbitEvent z C) {h : TorusHeight n}
    (hplus : remoteFrozenPlus z C h = ∅) {r : ℝ}
    (hr : remoteFrozenMinusProbability z C h ≤ r) :
    (1 - r) / 2 ≤ remotePlusProbability z C h := by
  rw [remotePlusProbability_eq_one_sub_remoteFrozenMinusProbability_div_two hC hplus]
  linarith

/-- If the frozen-minus blocker does not exhaust a fibre without frozen-plus,
then its plus event has strictly positive conditional mass. -/
theorem remotePlusProbability_pos_of_remoteFrozenMinusProbability_lt_one
    {n : ℕ} [NeZero n] {z : Lattice} {C : Finset (TorusHeight n)}
    (hC : OffOrbitEvent z C) {h : TorusHeight n}
    (hplus : remoteFrozenPlus z C h = ∅)
    (hminus : remoteFrozenMinusProbability z C h < 1) :
    0 < remotePlusProbability z C h := by
  rw [remotePlusProbability_eq_one_sub_remoteFrozenMinusProbability_div_two hC hplus]
  linarith

end

end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect
