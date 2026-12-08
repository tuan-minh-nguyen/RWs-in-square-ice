import SquareIce.Components.FourTorusFrozenCertificate
import SquareIce.Components.ZeroWindingFibreFiniteEnergy
import SquareIce.TorusLimit.NativeFourTorusFlatSectorFloor
import SquareIce.TorusLimit.FiniteDLRDoubleDefect

set_option warningAsError true

/-!
# An exact remote-fibre obstruction on the four-torus

The cylinder fixing all even spins away from `fourTarget` is an off-orbit
conditioning event and is a complete relation fibre at its defining height.
For the explicit negative remote-spin height this is a proper 40-element
event. Kernel-checked data enumeration gives eight plus configurations, no
frozen-plus configurations, and 24 frozen-minus configurations. Hence the
literal normalized plus mass is `1/5`; neither the period-two `1/2` estimate
nor a `q = 1` frozen comparison transfers to this fibre.

This is an exact finite-model obstruction to naive global-count transfer, not
a general-volume finite-energy theorem.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators ENNReal

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourRemoteFibre

open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

/-- The complete cylinder fixing every even spin off the selected orbit. -/
def offOrbitSpinCylinder {n : ℕ} [NeZero n] (z : Lattice)
    (h : TorusHeight n) : Finset (TorusHeight n) := by
  classical
  exact Finset.univ.filter (fun g => ∀ w, EvenFace w →
    vertexMod n w ≠ vertexMod n z →
      evenSpin g.1.1 w = evenSpin h.1.1 w)

@[simp] lemma mem_offOrbitSpinCylinder {n : ℕ} [NeZero n] {z : Lattice}
    {h g : TorusHeight n} :
    g ∈ offOrbitSpinCylinder z h ↔ ∀ w, EvenFace w →
      vertexMod n w ≠ vertexMod n z →
        evenSpin g.1.1 w = evenSpin h.1.1 w := by
  classical
  simp [offOrbitSpinCylinder]

lemma mem_offOrbitSpinCylinder_self {n : ℕ} [NeZero n] (z : Lattice)
    (h : TorusHeight n) : h ∈ offOrbitSpinCylinder z h := by
  simp

/-- This cylinder depends only on coordinates off the selected orbit. -/
theorem offOrbitEvent_offOrbitSpinCylinder {n : ℕ} [NeZero n] (z : Lattice)
    (h : TorusHeight n) : OffOrbitEvent z (offOrbitSpinCylinder z h) := by
  intro k g hkg
  simp only [mem_offOrbitSpinCylinder]
  constructor
  · intro hk w hw hz
    unfold evenSpin
    rw [← hkg w hz]
    exact hk w hw hz
  · intro hg w hw hz
    unfold evenSpin
    rw [hkg w hz]
    exact hg w hw hz

/-- Revelation of precisely the complementary even spins gives a complete
remote relation fibre, with no extra event-intersection gap. -/
theorem remoteFibre_offOrbitSpinCylinder {n : ℕ} [NeZero n] (z : Lattice)
    (h : TorusHeight n) :
    remoteFibre z (offOrbitSpinCylinder z h) h = offOrbitSpinCylinder z h := by
  ext g
  rw [mem_remoteFibre]
  constructor
  · intro hr
    apply mem_offOrbitSpinCylinder.mpr
    intro w hw hz
    exact (hr.1 w hw hz).symm
  · intro hg
    refine ⟨?_, ?_⟩
    · intro w hw hz
      exact (mem_offOrbitSpinCylinder.mp hg w hw hz).symm
    · exact ⟨fun _ => hg, fun _ => mem_offOrbitSpinCylinder_self z h⟩

lemma offOrbitSpinCylinder_nonempty {n : ℕ} [NeZero n] (z : Lattice)
    (h : TorusHeight n) : (offOrbitSpinCylinder z h).Nonempty :=
  ⟨h, mem_offOrbitSpinCylinder_self z h⟩

lemma offOrbitSpinCylinder_card_pos {n : ℕ} [NeZero n] (z : Lattice)
    (h : TorusHeight n) : 0 < (offOrbitSpinCylinder z h).card :=
  Finset.card_pos.mpr (offOrbitSpinCylinder_nonempty z h)

/-- A particularly simple point in the genuinely nonzero period-four frozen
residual: all odd representatives are `-1`, the origin and target are zero,
and every other even representative is `-2`. -/
def negativeRemoteData : FourData where
  o10 := -1
  o30 := -1
  o01 := -1
  o21 := -1
  o03 := -1
  o23 := -1
  o12 := -1
  o32 := -1
  e00 := 0
  e20 := 0
  e02 := -2
  e22 := -2
  e11 := -2
  e31 := -2
  e13 := -2
  e33 := -2

lemma negativeRemoteData_allCenters : AllCentersValid negativeRemoteData := by
  norm_num [AllCentersValid, centerValid, negativeRemoteData]

lemma negativeRemoteData_valid : Valid negativeRemoteData :=
  valid_of_allCenters _ negativeRemoteData_allCenters

def negativeRemoteHeight : TorusHeight 4 :=
  height negativeRemoteData negativeRemoteData_valid

@[simp] lemma dataOf_negativeRemoteHeight :
    dataOf negativeRemoteHeight = negativeRemoteData :=
  dataOf_height _ _

/-- The six signed fields which, together with the normalized origin, are the
complete off-target even-spin signature on the four-torus. -/
def NegativeRemoteData (d : FourData) : Prop :=
  signPow (d.e02 / 2) = -1 ∧ signPow (d.e22 / 2) = -1 ∧
    signPow (d.e11 / 2) = -1 ∧ signPow (d.e31 / 2) = -1 ∧
    signPow (d.e13 / 2) = -1 ∧ signPow (d.e33 / 2) = -1

instance negativeRemoteDataDecidable (d : FourData) :
    Decidable (NegativeRemoteData d) := by
  unfold NegativeRemoteData
  infer_instance

instance legalTargetDataRemoteDecidable (d : FourData) :
    Decidable (LegalTargetData d) := by
  unfold LegalTargetData
  infer_instance

lemma negativeRemoteData_signature : NegativeRemoteData negativeRemoteData := by
  decide +kernel

/-- The period-four analogue of the parity test used on the two-torus. -/
lemma odd_face_of_mod_ne {u : Lattice} {a b : ZMod 4}
    (_ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3)
    (_hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3)
    (hs : ¬ Even ((a.val : ℤ) + (b.val : ℤ)))
    (hu : vertexMod 4 u = (a, b)) : OddFace u := by
  apply (evenFace_or_oddFace u).resolve_left
  intro he
  exact hs ((TorusLimit.FiniteDoubleDefect.evenFace_iff_of_vertexMod_eq hu).mp he)

/-- Membership in the literal remote-spin cylinder is exactly the six-field
signature on data coordinates. -/
lemma mem_negativeRemoteCylinder_iff_dataOf (g : TorusHeight 4) :
    g ∈ offOrbitSpinCylinder fourTarget negativeRemoteHeight ↔
      NegativeRemoteData (dataOf g) := by
  rw [mem_offOrbitSpinCylinder]
  constructor
  · intro h
    refine ⟨h (0, 2) (by norm_num [EvenFace]) (by decide),
      h (2, 2) (by norm_num [EvenFace]) (by decide),
      h (1, 1) (by norm_num [EvenFace]) (by decide),
      h (3, 1) (by norm_num [EvenFace]) (by decide),
      h (1, 3) (by norm_num [EvenFace]) (by decide),
      h (3, 3) (by norm_num [EvenFace]) (by decide)⟩
  · rintro ⟨h02, h22, h11, h31, h13, h33⟩ w hw hne
    generalize hvm : vertexMod 4 w = v
    fin_cases v
    · have hgw : g.1.1 w = g.1.1 (0, 0) :=
        torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
      have hg0 : g.1.1 w = 0 := by
        rw [hgw]
        exact g.1.2.1
      have hnw : negativeRemoteHeight.1.1 w = negativeRemoteHeight.1.1 (0, 0) :=
        torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
      have hn0 : negativeRemoteHeight.1.1 w = 0 := by
        rw [hnw]
        exact negativeRemoteHeight.1.2.1
      rw [evenSpin, evenSpin, hg0, hn0]
    · exact (not_evenFace_of_oddFace (odd_face_of_mod_ne (a := (0 : ZMod 4))
        (b := 1) (by decide) (by decide) (by decide) hvm) hw).elim
    · have heqw : g.1.1 w = g.1.1 (0, 2) :=
        torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
      rw [evenSpin, heqw]
      have heqh : evenSpin negativeRemoteHeight.1.1 w = -1 := by
        unfold evenSpin
        have heqhval : negativeRemoteHeight.1.1 w =
            negativeRemoteHeight.1.1 ((0, 2)) :=
          torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
        rw [heqhval]
        decide +kernel
      rw [heqh]
      exact h02
    · exact (not_evenFace_of_oddFace (odd_face_of_mod_ne (a := (0 : ZMod 4))
        (b := 3) (by decide) (by decide) (by decide) hvm) hw).elim
    · exact (not_evenFace_of_oddFace (odd_face_of_mod_ne (a := (1 : ZMod 4))
        (b := 0) (by decide) (by decide) (by decide) hvm) hw).elim
    · have heqw : g.1.1 w = g.1.1 (1, 1) :=
        torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
      rw [evenSpin, heqw]
      have heqh : evenSpin negativeRemoteHeight.1.1 w = -1 := by
        unfold evenSpin
        have heqhval : negativeRemoteHeight.1.1 w =
            negativeRemoteHeight.1.1 ((1, 1)) :=
          torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
        rw [heqhval]
        decide +kernel
      rw [heqh]
      exact h11
    · exact (not_evenFace_of_oddFace (odd_face_of_mod_ne (a := (1 : ZMod 4))
        (b := 2) (by decide) (by decide) (by decide) hvm) hw).elim
    · have heqw : g.1.1 w = g.1.1 (1, 3) :=
        torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
      rw [evenSpin, heqw]
      have heqh : evenSpin negativeRemoteHeight.1.1 w = -1 := by
        unfold evenSpin
        have heqhval : negativeRemoteHeight.1.1 w =
            negativeRemoteHeight.1.1 ((1, 3)) :=
          torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
        rw [heqhval]
        decide +kernel
      rw [heqh]
      exact h13
    · exact (hne (hvm.trans (by decide))).elim
    · exact (not_evenFace_of_oddFace (odd_face_of_mod_ne (a := (2 : ZMod 4))
        (b := 1) (by decide) (by decide) (by decide) hvm) hw).elim
    · have heqw : g.1.1 w = g.1.1 (2, 2) :=
        torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
      rw [evenSpin, heqw]
      have heqh : evenSpin negativeRemoteHeight.1.1 w = -1 := by
        unfold evenSpin
        have heqhval : negativeRemoteHeight.1.1 w =
            negativeRemoteHeight.1.1 ((2, 2)) :=
          torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
        rw [heqhval]
        decide +kernel
      rw [heqh]
      exact h22
    · exact (not_evenFace_of_oddFace (odd_face_of_mod_ne (a := (2 : ZMod 4))
        (b := 3) (by decide) (by decide) (by decide) hvm) hw).elim
    · exact (not_evenFace_of_oddFace (odd_face_of_mod_ne (a := (3 : ZMod 4))
        (b := 0) (by decide) (by decide) (by decide) hvm) hw).elim
    · have heqw : g.1.1 w = g.1.1 (3, 1) :=
        torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
      rw [evenSpin, heqw]
      have heqh : evenSpin negativeRemoteHeight.1.1 w = -1 := by
        unfold evenSpin
        have heqhval : negativeRemoteHeight.1.1 w =
            negativeRemoteHeight.1.1 ((3, 1)) :=
          torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
        rw [heqhval]
        decide +kernel
      rw [heqh]
      exact h31
    · exact (not_evenFace_of_oddFace (odd_face_of_mod_ne (a := (3 : ZMod 4))
        (b := 2) (by decide) (by decide) (by decide) hvm) hw).elim
    · have heqw : g.1.1 w = g.1.1 (3, 3) :=
        torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
      rw [evenSpin, heqw]
      have heqh : evenSpin negativeRemoteHeight.1.1 w = -1 := by
        unfold evenSpin
        have heqhval : negativeRemoteHeight.1.1 w =
            negativeRemoteHeight.1.1 ((3, 3)) :=
          torusHeight_apply_of_vertexMod_eq 4 (hvm.trans (by decide))
        rw [heqhval]
        decide +kernel
      rw [heqh]
      exact h33

/-- The data list for any extra target condition within the selected remote
spin fibre. -/
def negativeRemoteClassDataList (P : FourData → Prop) [DecidablePred P] :
    List FourData :=
  prunedData.filter (fun d => decide (NegativeRemoteData d ∧ P d))

lemma mem_negativeRemoteClassDataList (P : FourData → Prop) [DecidablePred P]
    (d : FourData) :
    d ∈ (negativeRemoteClassDataList P).toFinset ↔
      d ∈ prunedData ∧ NegativeRemoteData d ∧ P d := by
  simp only [negativeRemoteClassDataList, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq]

/-- The exact finite enumerations used below, all literal sublists of the
complete period-four configuration list. -/
def negativeRemoteAllData : List FourData :=
  negativeRemoteClassDataList (fun _ => True)

def negativeRemotePlusData : List FourData :=
  negativeRemoteClassDataList PlusTargetData

def negativeRemoteLegalPlusData : List FourData :=
  negativeRemoteClassDataList (fun d => LegalTargetData d ∧ PlusTargetData d)

def negativeRemoteLegalMinusData : List FourData :=
  negativeRemoteClassDataList (fun d => LegalTargetData d ∧ MinusTargetData d)

def negativeRemoteFrozenPlusData : List FourData :=
  negativeRemoteClassDataList (fun d => ¬ LegalTargetData d ∧ PlusTargetData d)

def negativeRemoteFrozenMinusData : List FourData :=
  negativeRemoteClassDataList (fun d => ¬ LegalTargetData d ∧ MinusTargetData d)

/-- All numerical facts are checked from the actual pruned construction tree.
No external evaluator or numerical hypothesis is used. -/
lemma negativeRemoteData_certificate :
    negativeRemoteAllData.length = 40 ∧
      negativeRemotePlusData.length = 8 ∧
      negativeRemoteLegalPlusData.length = 8 ∧
      negativeRemoteLegalMinusData.length = 8 ∧
      negativeRemoteFrozenPlusData.length = 0 ∧
      negativeRemoteFrozenMinusData.length = 24 := by
  decide +kernel

end
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourRemoteFibre
