import SquareIce.Components.Residuals.FrozenResidual
import SquareIce.TorusLimit.ZeroWindingFiniteDLR

/-!
# Conditional finite energy on complete even-spin fibres

The existing orbit insertion pairs the legal part of a selected *plus*
cylinder. This module strengthens that combinatorial statement in another
direction: the relation fibre fixes every even spin away from the selected
orbit, with arbitrary signs, and also conditions on an explicitly retained
finite remote event. No frozen configuration is discarded from the final
residual identity.

The probability is a finite sum of real atom masses of the existing uniform
relation-fibre kernel. The principal estimate isolates exactly the remaining
input: a volume-uniform comparison of frozen minus and frozen plus
completions. No such comparison, no FKG theorem for spins, and no full
small-width decrement is asserted here.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment
open SquareIce.Environment.Torus SquareIce.InfiniteVolume
open scoped BigOperators ENNReal

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy

noncomputable section

/-- The revealed datum for Lemma 19.1: every even spin outside the selected
orbit, together with membership in a retained finite remote event. -/
def RemoteEvenSpinRelation {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h g : TorusHeight n) : Prop :=
  (∀ w, EvenFace w → vertexMod n w ≠ vertexMod n z →
      evenSpin h.1.1 w = evenSpin g.1.1 w) ∧
    (h ∈ C ↔ g ∈ C)

lemma remoteEvenSpinRelation_refl {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    RemoteEvenSpinRelation z C h h :=
  ⟨fun _ _ _ => rfl, Iff.rfl⟩

lemma remoteEvenSpinRelation_symm {n : ℕ} [NeZero n] {z : Lattice}
    {C : Finset (TorusHeight n)} {h g : TorusHeight n}
    (hr : RemoteEvenSpinRelation z C h g) :
    RemoteEvenSpinRelation z C g h :=
  ⟨fun w hw hz => (hr.1 w hw hz).symm, hr.2.symm⟩

lemma remoteEvenSpinRelation_trans {n : ℕ} [NeZero n] {z : Lattice}
    {C : Finset (TorusHeight n)} {h g k : TorusHeight n}
    (hhg : RemoteEvenSpinRelation z C h g)
    (hgk : RemoteEvenSpinRelation z C g k) :
    RemoteEvenSpinRelation z C h k :=
  ⟨fun w hw hz => (hhg.1 w hw hz).trans (hgk.1 w hw hz), hhg.2.trans hgk.2⟩

/-- The actual finite carrier fixed by the complementary even-spin data and
remote event at `h`. -/
def remoteFibre {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : Finset (TorusHeight n) := by
  classical
  exact Finset.univ.filter (fun g => RemoteEvenSpinRelation z C h g)

@[simp] lemma mem_remoteFibre {n : ℕ} [NeZero n] {z : Lattice}
    {C : Finset (TorusHeight n)} {h g : TorusHeight n} :
    g ∈ remoteFibre z C h ↔ RemoteEvenSpinRelation z C h g := by
  classical
  simp [remoteFibre]

def remotePlus {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : Finset (TorusHeight n) := by
  classical
  exact (remoteFibre z C h).filter (fun g => evenSpin g.1.1 z = 1)

def remoteMinus {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : Finset (TorusHeight n) := by
  classical
  exact (remoteFibre z C h).filter (fun g => evenSpin g.1.1 z = -1)

def remoteLegal {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : Finset (TorusHeight n) := by
  classical
  exact (remoteFibre z C h).filter (fun g => LegalCenter n g z)

def remoteFrozen {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : Finset (TorusHeight n) := by
  classical
  exact (remoteFibre z C h).filter (fun g => ¬ LegalCenter n g z)

def remoteLegalPlus {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : Finset (TorusHeight n) := by
  classical
  exact (remoteLegal z C h).filter (fun g => evenSpin g.1.1 z = 1)

def remoteLegalMinus {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : Finset (TorusHeight n) := by
  classical
  exact (remoteLegal z C h).filter (fun g => evenSpin g.1.1 z = -1)

def remoteFrozenPlus {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : Finset (TorusHeight n) := by
  classical
  exact (remoteFrozen z C h).filter (fun g => evenSpin g.1.1 z = 1)

def remoteFrozenMinus {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : Finset (TorusHeight n) := by
  classical
  exact (remoteFrozen z C h).filter (fun g => evenSpin g.1.1 z = -1)

@[simp] lemma mem_remoteLegalPlus {n : ℕ} [NeZero n] {z : Lattice}
    {C : Finset (TorusHeight n)} {h g : TorusHeight n} :
    g ∈ remoteLegalPlus z C h ↔
      g ∈ remoteFibre z C h ∧ LegalCenter n g z ∧ evenSpin g.1.1 z = 1 := by
  classical
  simp [remoteLegalPlus, remoteLegal, and_assoc]

@[simp] lemma mem_remoteLegalMinus {n : ℕ} [NeZero n] {z : Lattice}
    {C : Finset (TorusHeight n)} {h g : TorusHeight n} :
    g ∈ remoteLegalMinus z C h ↔
      g ∈ remoteFibre z C h ∧ LegalCenter n g z ∧ evenSpin g.1.1 z = -1 := by
  classical
  simp [remoteLegalMinus, remoteLegal, and_assoc]

@[simp] lemma mem_remoteFrozenPlus {n : ℕ} [NeZero n] {z : Lattice}
    {C : Finset (TorusHeight n)} {h g : TorusHeight n} :
    g ∈ remoteFrozenPlus z C h ↔
      g ∈ remoteFibre z C h ∧ ¬ LegalCenter n g z ∧ evenSpin g.1.1 z = 1 := by
  classical
  simp [remoteFrozenPlus, remoteFrozen, and_assoc]

@[simp] lemma mem_remoteFrozenMinus {n : ℕ} [NeZero n] {z : Lattice}
    {C : Finset (TorusHeight n)} {h g : TorusHeight n} :
    g ∈ remoteFrozenMinus z C h ↔
      g ∈ remoteFibre z C h ∧ ¬ LegalCenter n g z ∧ evenSpin g.1.1 z = -1 := by
  classical
  simp [remoteFrozenMinus, remoteFrozen, and_assoc]

/-- `legalFlip` preserves every complementary even spin and every remote
event satisfying the explicit local invariance condition. -/
lemma legalFlip_mem_remoteFibre {n : ℕ} [NeZero n] {z : Lattice}
    {C : Finset (TorusHeight n)} {h g : TorusHeight n}
    (hC : ∀ k : TorusHeight n, legalFlip k z ∈ C ↔ k ∈ C)
    (hg : g ∈ remoteFibre z C h) (hf : LegalCenter n g z) :
    legalFlip g z ∈ remoteFibre z C h := by
  have hr := mem_remoteFibre.mp hg
  apply mem_remoteFibre.mpr
  refine ⟨?_, hr.2.trans (hC g).symm⟩
  intro w hw hz
  have hs : evenSpin (legalFlip g z).1.1 w = evenSpin g.1.1 w :=
    evenSpin_orbitFlip_of_not_mem g hf hz
  exact (hr.1 w hw hz).trans hs.symm

lemma legalFlip_mem_remoteLegalPlus_of_remoteLegalMinus {n : ℕ} [NeZero n]
    {z : Lattice} {C : Finset (TorusHeight n)} {h g : TorusHeight n}
    (hC : ∀ k : TorusHeight n, legalFlip k z ∈ C ↔ k ∈ C)
    (hg : g ∈ remoteLegalMinus z C h) :
    legalFlip g z ∈ remoteLegalPlus z C h := by
  have hm := mem_remoteLegalMinus.mp hg
  have hf := hm.2.1
  apply mem_remoteLegalPlus.mpr
  refine ⟨legalFlip_mem_remoteFibre hC hm.1 hf, legalCenter_legalFlip g hf, ?_⟩
  rw [evenSpin_legalFlip g hf, hm.2.2]
  norm_num

lemma legalFlip_mem_remoteLegalMinus_of_remoteLegalPlus {n : ℕ} [NeZero n]
    {z : Lattice} {C : Finset (TorusHeight n)} {h g : TorusHeight n}
    (hC : ∀ k : TorusHeight n, legalFlip k z ∈ C ↔ k ∈ C)
    (hg : g ∈ remoteLegalPlus z C h) :
    legalFlip g z ∈ remoteLegalMinus z C h := by
  have hm := mem_remoteLegalPlus.mp hg
  have hf := hm.2.1
  apply mem_remoteLegalMinus.mpr
  refine ⟨legalFlip_mem_remoteFibre hC hm.1 hf, legalCenter_legalFlip g hf, ?_⟩
  rw [evenSpin_legalFlip g hf, hm.2.2]

/-- Exact sign pairing on the legal portion of a complete complementary-spin
fibre, with no orbit-separation cylinder hypothesis. -/
theorem card_remoteLegalMinus_eq_remoteLegalPlus {n : ℕ} [NeZero n]
    {z : Lattice} {C : Finset (TorusHeight n)} {h : TorusHeight n}
    (hC : ∀ k : TorusHeight n, legalFlip k z ∈ C ↔ k ∈ C) :
    (remoteLegalMinus z C h).card = (remoteLegalPlus z C h).card := by
  classical
  apply Finset.card_bij (fun g _hg => legalFlip g z)
  · intro g hg
    exact legalFlip_mem_remoteLegalPlus_of_remoteLegalMinus hC hg
  · intro b hb c hc heq
    have hfb := (mem_remoteLegalMinus.mp hb).2.1
    have hfc := (mem_remoteLegalMinus.mp hc).2.1
    calc
      b = legalFlip (legalFlip b z) z := (legalFlip_legalFlip b hfb).symm
      _ = legalFlip (legalFlip c z) z := by rw [heq]
      _ = c := legalFlip_legalFlip c hfc
  · intro b hb
    refine ⟨legalFlip b z, legalFlip_mem_remoteLegalMinus_of_remoteLegalPlus hC hb, ?_⟩
    have hfb := (mem_remoteLegalPlus.mp hb).2.1
    exact legalFlip_legalFlip b hfb

lemma card_remoteLegalPlus_add_remoteLegalMinus {n : ℕ} [NeZero n]
    (z : Lattice) (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    (remoteLegalPlus z C h).card + (remoteLegalMinus z C h).card =
      (remoteLegal z C h).card :=
  card_spin_split (remoteLegal z C h) z

lemma card_remoteFrozenPlus_add_remoteFrozenMinus {n : ℕ} [NeZero n]
    (z : Lattice) (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    (remoteFrozenPlus z C h).card + (remoteFrozenMinus z C h).card =
      (remoteFrozen z C h).card :=
  card_spin_split (remoteFrozen z C h) z

lemma card_remotePlus_add_remoteMinus {n : ℕ} [NeZero n]
    (z : Lattice) (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    (remotePlus z C h).card + (remoteMinus z C h).card =
      (remoteFibre z C h).card :=
  card_spin_split (remoteFibre z C h) z

lemma card_remoteLegal_add_remoteFrozen {n : ℕ} [NeZero n]
    (z : Lattice) (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    (remoteLegal z C h).card + (remoteFrozen z C h).card =
      (remoteFibre z C h).card := by
  classical
  exact Finset.card_filter_add_card_filter_not _

lemma card_remoteLegalPlus_add_remoteFrozenPlus {n : ℕ} [NeZero n]
    (z : Lattice) (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    (remoteLegalPlus z C h).card + (remoteFrozenPlus z C h).card =
      (remotePlus z C h).card := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not
    (s := remotePlus z C h) (fun g : TorusHeight n => LegalCenter n g z)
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
  rw [hleft, hright] at hsum
  exact hsum

/-- The exact residual identity after conditioning on all other even spins
and the retained remote event. -/
theorem card_remoteFibre_add_remoteFrozenPlus {n : ℕ} [NeZero n]
    {z : Lattice} {C : Finset (TorusHeight n)} {h : TorusHeight n}
    (hC : ∀ k : TorusHeight n, legalFlip k z ∈ C ↔ k ∈ C) :
    (remoteFibre z C h).card + (remoteFrozenPlus z C h).card =
      2 * (remotePlus z C h).card + (remoteFrozenMinus z C h).card := by
  have hpair := card_remoteLegalMinus_eq_remoteLegalPlus (z := z) (C := C) (h := h) hC
  have hlegal := card_remoteLegalPlus_add_remoteLegalMinus z C h
  have hfrozen := card_remoteFrozenPlus_add_remoteFrozenMinus z C h
  have hparts := card_remoteLegal_add_remoteFrozen z C h
  have hsigns := card_remotePlus_add_remoteMinus z C h
  have hplus := card_remoteLegalPlus_add_remoteFrozenPlus z C h
  omega

/-- A frozen comparison of strength `q` gives the volume-independent plus
counting bound `1/(q+1)` on every such fibre. -/
theorem card_remoteFibre_le_mul_remotePlus {n : ℕ} [NeZero n]
    {q : ℕ} (hq : 1 ≤ q) {z : Lattice} {C : Finset (TorusHeight n)} {h : TorusHeight n}
    (hC : ∀ k : TorusHeight n, legalFlip k z ∈ C ↔ k ∈ C)
    (hfrozen : (remoteFrozenMinus z C h).card ≤ q * (remoteFrozenPlus z C h).card) :
    (remoteFibre z C h).card ≤ (q + 1) * (remotePlus z C h).card := by
  have hid := card_remoteFibre_add_remoteFrozenPlus (z := z) (C := C) (h := h) hC
  have hsub : (remoteFrozenPlus z C h).card ≤ (remotePlus z C h).card := by
    rw [← card_remoteLegalPlus_add_remoteFrozenPlus z C h]
    omega
  have hmul : (q - 1) * (remoteFrozenPlus z C h).card ≤
      (q - 1) * (remotePlus z C h).card := Nat.mul_le_mul_left (q - 1) hsub
  have hfp : q * (remoteFrozenPlus z C h).card =
      (q - 1) * (remoteFrozenPlus z C h).card + (remoteFrozenPlus z C h).card := by
    calc
      q * (remoteFrozenPlus z C h).card =
          (q - 1 + 1) * (remoteFrozenPlus z C h).card := by rw [Nat.sub_add_cancel hq]
      _ = (q - 1) * (remoteFrozenPlus z C h).card +
          (remoteFrozenPlus z C h).card := by rw [Nat.add_mul, Nat.one_mul]
  have hp : (q + 1) * (remotePlus z C h).card =
      (q - 1) * (remotePlus z C h).card + 2 * (remotePlus z C h).card := by
    rw [show q + 1 = (q - 1) + 2 by omega, Nat.add_mul]
  omega

/-- An event which does not inspect the selected torus orbit.  This includes
ordinary distant events, without asserting any probabilistic independence. -/
def OffOrbitEvent {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) : Prop :=
  ∀ h g : TorusHeight n,
    (∀ w, vertexMod n w ≠ vertexMod n z → h.1.1 w = g.1.1 w) →
      (h ∈ C ↔ g ∈ C)

lemma offOrbitEvent_legalFlip_invariant {n : ℕ} [NeZero n] {z : Lattice}
    {C : Finset (TorusHeight n)} (hC : OffOrbitEvent z C)
    (h : TorusHeight n) : legalFlip h z ∈ C ↔ h ∈ C := by
  by_cases hf : LegalCenter n h z
  · apply hC
    intro w hw
    exact orbitFlip_apply_of_not_mem h hf hw
  · have hf' : ¬ OrbitFlippableAt n h z (centreAnchor h z) := hf
    have heq : legalFlip h z = h := by simp [legalFlip, orbitFlip, hf']
    rw [heq]

/-- The normalized conditional kernel on the actual complementary-spin and
remote relation fibre. -/
def remoteEvenSpinConditionalLaw {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : PMF (TorusHeight n) :=
  uniformRelationFiberLaw (RemoteEvenSpinRelation z C)
    (remoteEvenSpinRelation_refl z C) h

/-- The pushforward of the literal uniform zero-winding torus law through the
canonical equivalence with normalized periodic heights. -/
def actualTorusHeightLaw (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] : PMF (TorusHeight n) :=
  (PMF.uniformOfFintype (ZeroWindingEnvironment n)).map (zeroWindingHeightEquiv n)

noncomputable instance torusHeightNonemptyOfZeroWinding (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] : Nonempty (TorusHeight n) :=
  Nonempty.map zeroWindingHeight inferInstance

/-- The height pushforward is exactly the uniform law on the finite height
carrier; the normalization is inherited from the zero-winding environment. -/
theorem actualTorusHeightLaw_eq_uniform (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    actualTorusHeightLaw n = PMF.uniformOfFintype (TorusHeight n) := by
  classical
  apply PMF.ext
  intro h
  rw [actualTorusHeightLaw, PMF.map_apply]
  rw [tsum_eq_single ((zeroWindingHeightEquiv n).symm h)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr (zeroWindingHeightEquiv n)]
  · intro b hb
    have hne : h ≠ (zeroWindingHeightEquiv n) b := by
      intro heq
      apply hb
      apply (zeroWindingHeightEquiv n).injective
      exact heq.symm.trans ((zeroWindingHeightEquiv n).apply_symm_apply h).symm
    simp [hne]

/-- Simultaneous reveal-and-resample dynamics for all complementary-spin
remote fibres. -/
def remoteEvenSpinResamplingLaw {n : ℕ} [NeZero n] [Nonempty (TorusHeight n)]
    (z : Lattice) (C : Finset (TorusHeight n)) : PMF (TorusHeight n) :=
  uniformRelationResamplingLaw (RemoteEvenSpinRelation z C)
    (remoteEvenSpinRelation_refl z C)

/-- Resampling inside these conditional fibres preserves the actual uniform
zero-winding height law. -/
theorem remoteEvenSpinResamplingLaw_eq_actual (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (z : Lattice)
    (C : Finset (TorusHeight n)) :
    remoteEvenSpinResamplingLaw z C = actualTorusHeightLaw n := by
  have hr : remoteEvenSpinResamplingLaw z C = PMF.uniformOfFintype (TorusHeight n) := by
    exact uniformRelationResamplingLaw_eq_uniform (remoteEvenSpinRelation_refl z C)
      remoteEvenSpinRelation_symm remoteEvenSpinRelation_trans
  exact hr.trans (actualTorusHeightLaw_eq_uniform n).symm

lemma card_remoteEvenSpinRelationFiber {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    Fintype.card (RelationFiber (RemoteEvenSpinRelation z C) h) =
      (remoteFibre z C h).card := by
  classical
  simp [Fintype.card_subtype, remoteFibre]

lemma remoteEvenSpinConditionalLaw_apply_of_mem {n : ℕ} [NeZero n]
    {z : Lattice} {C : Finset (TorusHeight n)} {h g : TorusHeight n}
    (hg : g ∈ remoteFibre z C h) :
    remoteEvenSpinConditionalLaw z C h g = ((remoteFibre z C h).card : ℝ≥0∞)⁻¹ := by
  rw [remoteEvenSpinConditionalLaw,
    uniformRelationFiberLaw_apply_of_related (remoteEvenSpinRelation_refl z C)
      (mem_remoteFibre.mp hg), card_remoteEvenSpinRelationFiber]

/-- Real plus mass, written as the sum of the normalized conditional atom
masses.  This is a finite probability, not an unnormalized cardinality. -/
def remotePlusProbability {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : ℝ :=
  ∑ g ∈ remotePlus z C h, (remoteEvenSpinConditionalLaw z C h g).toReal

/-- Total mass computed in the same normalization as `remotePlusProbability`. -/
def remoteTotalProbability {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) : ℝ :=
  ∑ g ∈ remoteFibre z C h, (remoteEvenSpinConditionalLaw z C h g).toReal

lemma remoteFibre_nonempty {n : ℕ} [NeZero n] (z : Lattice)
    (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    (remoteFibre z C h).Nonempty :=
  ⟨h, mem_remoteFibre.mpr (remoteEvenSpinRelation_refl z C h)⟩

lemma mem_event_of_mem_remoteFibre {n : ℕ} [NeZero n] {z : Lattice}
    {C : Finset (TorusHeight n)} {h g : TorusHeight n}
    (hh : h ∈ C) (hg : g ∈ remoteFibre z C h) : g ∈ C :=
  (mem_remoteFibre.mp hg).2.mp hh

theorem remotePlusProbability_eq_div {n : ℕ} [NeZero n]
    (z : Lattice) (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    remotePlusProbability z C h =
      (remotePlus z C h).card / (remoteFibre z C h).card := by
  classical
  unfold remotePlusProbability
  calc
    (∑ g ∈ remotePlus z C h, (remoteEvenSpinConditionalLaw z C h g).toReal) =
        ∑ _g ∈ remotePlus z C h, ((remoteFibre z C h).card : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [remoteEvenSpinConditionalLaw_apply_of_mem (Finset.mem_filter.mp hg).1]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    _ = (remotePlus z C h).card * ((remoteFibre z C h).card : ℝ)⁻¹ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = (remotePlus z C h).card / (remoteFibre z C h).card := by
      rw [div_eq_mul_inv]

theorem remoteTotalProbability_eq_one {n : ℕ} [NeZero n]
    (z : Lattice) (C : Finset (TorusHeight n)) (h : TorusHeight n) :
    remoteTotalProbability z C h = 1 := by
  classical
  have hN : (remoteFibre z C h).card ≠ 0 :=
    (Finset.card_pos.mpr (remoteFibre_nonempty z C h)).ne'
  unfold remoteTotalProbability
  calc
    (∑ g ∈ remoteFibre z C h, (remoteEvenSpinConditionalLaw z C h g).toReal) =
        ∑ _g ∈ remoteFibre z C h, ((remoteFibre z C h).card : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [remoteEvenSpinConditionalLaw_apply_of_mem hg]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    _ = (remoteFibre z C h).card * ((remoteFibre z C h).card : ℝ)⁻¹ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by
      rw [mul_inv_cancel₀]
      exact_mod_cast hN

/-- The normalized small-width one-spin bound, conditional on all other even
spins and on an off-orbit event.  The only remaining estimate is the explicit
frozen-signed completion comparison; it is not hidden in the probability. -/
theorem inv_succ_le_remotePlusProbability {n : ℕ} [NeZero n]
    {q : ℕ} (hq : 1 ≤ q) {z : {w : Lattice // EvenFace w}}
    {C : Finset (TorusHeight n)} (hC : OffOrbitEvent z.1 C)
    {h : TorusHeight n} (hh : h ∈ C)
    (hfrozen : (remoteFrozenMinus z.1 C h).card ≤
      q * (remoteFrozenPlus z.1 C h).card) :
    (1 : ℝ) / (q + 1) ≤ remotePlusProbability z.1 C h := by
  have hconditioned : ∀ g ∈ remoteFibre z.1 C h, g ∈ C := by
    intro g hg
    exact mem_event_of_mem_remoteFibre hh hg
  have _hall_plus_mem := fun g (hg : g ∈ remotePlus z.1 C h) =>
    hconditioned g (Finset.mem_filter.mp hg).1
  rw [remotePlusProbability_eq_div]
  have hcard := card_remoteFibre_le_mul_remotePlus (q := q) (z := z.1) (C := C) (h := h)
    hq (offOrbitEvent_legalFlip_invariant hC) hfrozen
  have hN : 0 < (remoteFibre z.1 C h).card :=
    Finset.card_pos.mpr (remoteFibre_nonempty z.1 C h)
  have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hNpos : (0 : ℝ) < (remoteFibre z.1 C h).card := by exact_mod_cast hN
  apply (div_le_div_iff₀ hqpos hNpos).2
  calc
    (1 : ℝ) * (remoteFibre z.1 C h).card = (remoteFibre z.1 C h).card := one_mul _
    _ ≤ ((q + 1) * (remotePlus z.1 C h).card : ℕ) := by exact_mod_cast hcard
    _ = (remotePlus z.1 C h).card * ((q : ℝ) + 1) := by push_cast; ring

end
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
