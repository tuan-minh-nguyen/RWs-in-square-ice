import SquareIce.Components.FrozenFibreProbabilityDefect
import SquareIce.Components.FrozenFourWitness

set_option autoImplicit false
set_option warningAsError true

/-!
# Exact neighbour pinning in a retained zero-winding remote fibre

`OffOrbitEvent` permits an event to pin the exact heights of neighbours of the
selected centre. If two such neighbours have different heights, the two unit
Lipschitz constraints force the height at the centre. Thus the whole retained
fibre is a singleton. On the existing four-periodic frozen-minus height this
gives, on every torus of period `4 * (m + 1)`, the exact signed partition

`legal+ = legal- = frozen+ = ∅`, `frozen- = {h}`.

The normalized frozen-minus mass is one and the normalized plus mass is zero.
Consequently the present unrestricted retained class admits no positive
volume-uniform conditional plus lower bound. A repaired class must at least
exclude neighbour pinning (for example by the buffer in DKKLM Lemma 19.1).
This is an exact obstruction, not a positive theorem for the repaired class.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment
open SquareIce.Environment.Torus SquareIce.InfiniteVolume
open scoped BigOperators ENNReal Classical

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect.NeighbourPinning

open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy

noncomputable section

/-- Two adjacent neighbours with different heights determine the middle value
of every other one-Lipschitz function agreeing at those neighbours. -/
lemma height_eq_middle_of_two_unequal_neighbours {f g : Lattice → ℤ}
    (hf : OneLipschitz f) (hg : OneLipschitz g) {z u w : Lattice}
    (hu : Adjacent z u) (hw : Adjacent z w)
    (hgu : g u = f u) (hgw : g w = f w) (hne : f u ≠ f w) :
    g z = f z := by
  have hfu := height_step_pm hf hu
  have hfw := height_step_pm hf hw
  have hgu' := height_step_pm hg hu
  have hgw' := height_step_pm hg hw
  rw [hgu] at hgu'
  rw [hgw] at hgw'
  rcases hfu with hfu | hfu <;>
    rcases hfw with hfw | hfw <;>
    rcases hgu' with hgu' | hgu' <;>
    rcases hgw' with hgw' | hgw' <;> omega

/-- A neighbour cannot belong to the same torus orbit as its centre. -/
lemma vertexMod_ne_of_adjacent {n : ℕ} (h : TorusHeight n) {z y : Lattice}
    (hzy : Adjacent z y) : vertexMod n y ≠ vertexMod n z := by
  intro hy
  exact adjacent_not_same_orbit h hzy rfl hy

/-- The exact-height cylinder fixing every plane point outside the selected
torus orbit. Unlike the complementary-spin cylinder, this also pins all odd
neighbour heights. -/
def exactOffOrbitHeightCylinder {n : ℕ} [NeZero n] (z : Lattice)
    (h : TorusHeight n) : Finset (TorusHeight n) := by
  classical
  exact Finset.univ.filter (fun g => ∀ w, vertexMod n w ≠ vertexMod n z →
    g.1.1 w = h.1.1 w)

@[simp] lemma mem_exactOffOrbitHeightCylinder {n : ℕ} [NeZero n]
    {z : Lattice} {h g : TorusHeight n} :
    g ∈ exactOffOrbitHeightCylinder z h ↔ ∀ w,
      vertexMod n w ≠ vertexMod n z → g.1.1 w = h.1.1 w := by
  classical
  simp [exactOffOrbitHeightCylinder]

lemma mem_exactOffOrbitHeightCylinder_self {n : ℕ} [NeZero n]
    (z : Lattice) (h : TorusHeight n) :
    h ∈ exactOffOrbitHeightCylinder z h := by
  simp

/-- Exact off-orbit height pinning is a genuine retained off-orbit event. -/
theorem offOrbitEvent_exactOffOrbitHeightCylinder {n : ℕ} [NeZero n]
    (z : Lattice) (h : TorusHeight n) :
    OffOrbitEvent z (exactOffOrbitHeightCylinder z h) := by
  intro k g hkg
  simp only [mem_exactOffOrbitHeightCylinder]
  constructor
  · intro hk w hw
    exact (hkg w hw).symm.trans (hk w hw)
  · intro hg w hw
    exact (hkg w hw).trans (hg w hw)

/-- Two unequal pinned neighbours make the complete remote relation fibre a
singleton. Periodicity transports the forced centre value to its whole orbit. -/
theorem remoteFibre_exactOffOrbitHeightCylinder_eq_singleton {n : ℕ} [NeZero n]
    {z u w : Lattice} {h : TorusHeight n}
    (hu : Adjacent z u) (hw : Adjacent z w) (hne : h.1.1 u ≠ h.1.1 w) :
    remoteFibre z (exactOffOrbitHeightCylinder z h) h = {h} := by
  classical
  ext g
  simp only [mem_remoteFibre, Finset.mem_singleton]
  constructor
  · intro hr
    have hgC : g ∈ exactOffOrbitHeightCylinder z h :=
      hr.2.mp (mem_exactOffOrbitHeightCylinder_self z h)
    have hgoff := mem_exactOffOrbitHeightCylinder.mp hgC
    have hz : g.1.1 z = h.1.1 z :=
      height_eq_middle_of_two_unequal_neighbours h.1.2.2 g.1.2.2 hu hw
        (hgoff u (vertexMod_ne_of_adjacent h hu))
        (hgoff w (vertexMod_ne_of_adjacent h hw)) hne
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases hx : vertexMod n x = vertexMod n z
    · calc
        g.1.1 x = g.1.1 z := torusHeight_apply_of_vertexMod_eq n hx
        _ = h.1.1 z := hz
        _ = h.1.1 x := (torusHeight_apply_of_vertexMod_eq n hx).symm
    · exact hgoff x hx
  · intro hgh
    subst g
    exact remoteEvenSpinRelation_refl z (exactOffOrbitHeightCylinder z h) h

/-- In a frozen-minus singleton fibre the remote plus event is empty. -/
theorem remotePlus_exactOffOrbitHeightCylinder_eq_empty {n : ℕ} [NeZero n]
    {z u w : Lattice} {h : TorusHeight n}
    (hu : Adjacent z u) (hw : Adjacent z w) (hne : h.1.1 u ≠ h.1.1 w)
    (hspin : evenSpin h.1.1 z = -1) :
    remotePlus z (exactOffOrbitHeightCylinder z h) h = ∅ := by
  classical
  have hfib := remoteFibre_exactOffOrbitHeightCylinder_eq_singleton hu hw hne
  ext g
  simp only [remotePlus, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨hg, hgs⟩
  rw [hfib] at hg
  have gh : g = h := Finset.mem_singleton.mp hg
  subst g
  rw [hspin] at hgs
  norm_num at hgs

/-- The exact four-class signed partition of a frozen-minus singleton fibre. -/
theorem remote_signedPartition_exactOffOrbitHeightCylinder {n : ℕ} [NeZero n]
    {z u w : Lattice} {h : TorusHeight n}
    (hu : Adjacent z u) (hw : Adjacent z w) (hne : h.1.1 u ≠ h.1.1 w)
    (hfrozen : ¬ LegalCenter n h z) (hspin : evenSpin h.1.1 z = -1) :
    remoteLegalPlus z (exactOffOrbitHeightCylinder z h) h = ∅ ∧
      remoteLegalMinus z (exactOffOrbitHeightCylinder z h) h = ∅ ∧
      remoteFrozenPlus z (exactOffOrbitHeightCylinder z h) h = ∅ ∧
      remoteFrozenMinus z (exactOffOrbitHeightCylinder z h) h = {h} := by
  classical
  have hfib := remoteFibre_exactOffOrbitHeightCylinder_eq_singleton hu hw hne
  have hlp : remoteLegalPlus z (exactOffOrbitHeightCylinder z h) h = ∅ := by
    ext g
    simp only [mem_remoteLegalPlus, Finset.notMem_empty, iff_false]
    rintro ⟨hg, hlegal, _⟩
    rw [hfib] at hg
    have gh : g = h := Finset.mem_singleton.mp hg
    subst g
    exact hfrozen hlegal
  have hlm : remoteLegalMinus z (exactOffOrbitHeightCylinder z h) h = ∅ := by
    ext g
    simp only [mem_remoteLegalMinus, Finset.notMem_empty, iff_false]
    rintro ⟨hg, hlegal, _⟩
    rw [hfib] at hg
    have gh : g = h := Finset.mem_singleton.mp hg
    subst g
    exact hfrozen hlegal
  have hfp : remoteFrozenPlus z (exactOffOrbitHeightCylinder z h) h = ∅ := by
    ext g
    simp only [mem_remoteFrozenPlus, Finset.notMem_empty, iff_false]
    rintro ⟨hg, _, hgs⟩
    rw [hfib] at hg
    have gh : g = h := Finset.mem_singleton.mp hg
    subst g
    rw [hspin] at hgs
    norm_num at hgs
  have hfm : remoteFrozenMinus z (exactOffOrbitHeightCylinder z h) h = {h} := by
    ext g
    simp only [mem_remoteFrozenMinus, Finset.mem_singleton]
    constructor
    · rintro ⟨hg, _, _⟩
      rw [hfib] at hg
      exact Finset.mem_singleton.mp hg
    · intro hgh
      subst g
      refine ⟨?_, hfrozen, hspin⟩
      rw [hfib]
      exact Finset.mem_singleton_self h
  exact ⟨hlp, hlm, hfp, hfm⟩

/-- The normalized frozen-minus mass of the singleton fibre is exactly one. -/
theorem remoteFrozenMinusProbability_exactOffOrbitHeightCylinder_eq_one
    {n : ℕ} [NeZero n] {z u w : Lattice} {h : TorusHeight n}
    (hu : Adjacent z u) (hw : Adjacent z w) (hne : h.1.1 u ≠ h.1.1 w)
    (hfrozen : ¬ LegalCenter n h z) (hspin : evenSpin h.1.1 z = -1) :
    remoteFrozenMinusProbability z (exactOffOrbitHeightCylinder z h) h = 1 := by
  classical
  have hfib := remoteFibre_exactOffOrbitHeightCylinder_eq_singleton hu hw hne
  have hc := remote_signedPartition_exactOffOrbitHeightCylinder hu hw hne hfrozen hspin
  rw [remoteFrozenMinusProbability_eq_div, hc.2.2.2, hfib]
  norm_num

/-- The normalized frozen-plus mass of the singleton fibre is exactly zero. -/
theorem remoteFrozenPlusProbability_exactOffOrbitHeightCylinder_eq_zero
    {n : ℕ} [NeZero n] {z u w : Lattice} {h : TorusHeight n}
    (hu : Adjacent z u) (hw : Adjacent z w) (hne : h.1.1 u ≠ h.1.1 w)
    (hfrozen : ¬ LegalCenter n h z) (hspin : evenSpin h.1.1 z = -1) :
    remoteFrozenPlusProbability z (exactOffOrbitHeightCylinder z h) h = 0 := by
  classical
  have hc := remote_signedPartition_exactOffOrbitHeightCylinder hu hw hne hfrozen hspin
  rw [remoteFrozenPlusProbability_eq_div, hc.2.2.1]
  norm_num

/-- The normalized remote plus mass of the singleton fibre is exactly zero. -/
theorem remotePlusProbability_exactOffOrbitHeightCylinder_eq_zero
    {n : ℕ} [NeZero n] {z u w : Lattice} {h : TorusHeight n}
    (hu : Adjacent z u) (hw : Adjacent z w) (hne : h.1.1 u ≠ h.1.1 w)
    (hspin : evenSpin h.1.1 z = -1) :
    remotePlusProbability z (exactOffOrbitHeightCylinder z h) h = 0 := by
  classical
  have hp := remotePlus_exactOffOrbitHeightCylinder_eq_empty hu hw hne hspin
  rw [remotePlusProbability_eq_div, hp]
  norm_num

/-- The selected face of the four-periodic frozen witness. -/
def pinnedFrozenTarget : Lattice := (2, 0)

/-- Exact off-orbit height pinning at the four-periodic frozen witness. -/
def pinnedFrozenCylinder (m : ℕ) : Finset (TorusHeight (4 * (m + 1))) := by
  let _ : NeZero (4 * (m + 1)) := ⟨by omega⟩
  exact exactOffOrbitHeightCylinder pinnedFrozenTarget (frozenFourHeightMultiple m)

@[simp] lemma mem_pinnedFrozenCylinder {m : ℕ} {g : TorusHeight (4 * (m + 1))} :
    g ∈ pinnedFrozenCylinder m ↔ ∀ w,
      vertexMod (4 * (m + 1)) w ≠ vertexMod (4 * (m + 1)) pinnedFrozenTarget →
        g.1.1 w = (frozenFourHeightMultiple m).1.1 w := by
  let _ : NeZero (4 * (m + 1)) := ⟨by omega⟩
  exact mem_exactOffOrbitHeightCylinder

lemma mem_pinnedFrozenCylinder_self (m : ℕ) :
    frozenFourHeightMultiple m ∈ pinnedFrozenCylinder m := by
  let _ : NeZero (4 * (m + 1)) := ⟨by omega⟩
  exact mem_exactOffOrbitHeightCylinder_self _ _

/-- The pinned right and upper neighbours of the frozen witness differ. -/
lemma frozenFourMultiple_pinned_neighbours_ne (m : ℕ) :
    (frozenFourHeightMultiple m).1.1 (pinnedFrozenTarget + (1, 0)) ≠
      (frozenFourHeightMultiple m).1.1 (pinnedFrozenTarget + (0, 1)) := by
  norm_num [pinnedFrozenTarget, frozenFourHeightMultiple_apply,
    frozenFourFunction, triangleFour, Int.add_emod, Int.emod_eq_of_lt]

/-- The retained event is off-orbit at every volume in the family. -/
theorem offOrbitEvent_pinnedFrozenCylinder (m : ℕ) :
    letI : NeZero (4 * (m + 1)) := ⟨by omega⟩
    OffOrbitEvent pinnedFrozenTarget (pinnedFrozenCylinder m) := by
  let _ : NeZero (4 * (m + 1)) := ⟨by omega⟩
  exact offOrbitEvent_exactOffOrbitHeightCylinder _ _

/-- Complete exhaustion of every retained fibre in the volume family. -/
theorem remoteFibre_pinnedFrozenCylinder (m : ℕ) :
    letI : NeZero (4 * (m + 1)) := ⟨by omega⟩
    remoteFibre pinnedFrozenTarget (pinnedFrozenCylinder m)
      (frozenFourHeightMultiple m) = {frozenFourHeightMultiple m} := by
  let _ : NeZero (4 * (m + 1)) := ⟨by omega⟩
  apply remoteFibre_exactOffOrbitHeightCylinder_eq_singleton
    (u := pinnedFrozenTarget + (1, 0)) (w := pinnedFrozenTarget + (0, 1))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact frozenFourMultiple_pinned_neighbours_ne m

/-- Any member of the exact-height conditioning cylinder is the frozen
reference height itself. The proof uses the explicitly referenced remote fibre
rather than inferring its height by unification. -/
theorem eq_frozenFourHeightMultiple_of_mem_pinnedFrozenCylinder
    {m : ℕ} {g : TorusHeight (4 * (m + 1))}
    (hg : g ∈ pinnedFrozenCylinder m) : g = frozenFourHeightMultiple m := by
  let _ : NeZero (4 * (m + 1)) := ⟨by omega⟩
  have hdr : g ∈ remoteFibre pinnedFrozenTarget (pinnedFrozenCylinder m)
      (frozenFourHeightMultiple m) := by
    apply mem_remoteFibre.mpr
    refine ⟨?_, ?_⟩
    · intro w hw hz
      have hgw := mem_pinnedFrozenCylinder.mp hg w hz
      unfold evenSpin
      rw [hgw]
    · exact ⟨fun _ => hg, fun _ => mem_pinnedFrozenCylinder_self m⟩
  rw [remoteFibre_pinnedFrozenCylinder m] at hdr
  exact Finset.mem_singleton.mp hdr

/-- The exact signed partition on every `4 * (m + 1)` torus. -/
theorem remote_signedPartition_pinnedFrozenCylinder (m : ℕ) :
    letI : NeZero (4 * (m + 1)) := ⟨by omega⟩
    remoteLegalPlus pinnedFrozenTarget (pinnedFrozenCylinder m)
        (frozenFourHeightMultiple m) = ∅ ∧
      remoteLegalMinus pinnedFrozenTarget (pinnedFrozenCylinder m)
        (frozenFourHeightMultiple m) = ∅ ∧
      remoteFrozenPlus pinnedFrozenTarget (pinnedFrozenCylinder m)
        (frozenFourHeightMultiple m) = ∅ ∧
      remoteFrozenMinus pinnedFrozenTarget (pinnedFrozenCylinder m)
        (frozenFourHeightMultiple m) = {frozenFourHeightMultiple m} := by
  let _ : NeZero (4 * (m + 1)) := ⟨by omega⟩
  apply remote_signedPartition_exactOffOrbitHeightCylinder
    (u := pinnedFrozenTarget + (1, 0)) (w := pinnedFrozenTarget + (0, 1))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact frozenFourMultiple_pinned_neighbours_ne m
  · exact frozenFourMultiple_not_legalCenter m
  · exact evenSpin_frozenFourMultiple m

/-- Frozen-minus conditional mass one at arbitrarily large volume. -/
theorem remoteFrozenMinusProbability_pinnedFrozenCylinder (m : ℕ) :
    letI : NeZero (4 * (m + 1)) := ⟨by omega⟩
    remoteFrozenMinusProbability pinnedFrozenTarget (pinnedFrozenCylinder m)
      (frozenFourHeightMultiple m) = 1 := by
  let _ : NeZero (4 * (m + 1)) := ⟨by omega⟩
  apply remoteFrozenMinusProbability_exactOffOrbitHeightCylinder_eq_one
    (u := pinnedFrozenTarget + (1, 0)) (w := pinnedFrozenTarget + (0, 1))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact frozenFourMultiple_pinned_neighbours_ne m
  · exact frozenFourMultiple_not_legalCenter m
  · exact evenSpin_frozenFourMultiple m

/-- Frozen-plus conditional mass zero at arbitrarily large volume. -/
theorem remoteFrozenPlusProbability_pinnedFrozenCylinder (m : ℕ) :
    letI : NeZero (4 * (m + 1)) := ⟨by omega⟩
    remoteFrozenPlusProbability pinnedFrozenTarget (pinnedFrozenCylinder m)
      (frozenFourHeightMultiple m) = 0 := by
  let _ : NeZero (4 * (m + 1)) := ⟨by omega⟩
  apply remoteFrozenPlusProbability_exactOffOrbitHeightCylinder_eq_zero
    (u := pinnedFrozenTarget + (1, 0)) (w := pinnedFrozenTarget + (0, 1))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact frozenFourMultiple_pinned_neighbours_ne m
  · exact frozenFourMultiple_not_legalCenter m
  · exact evenSpin_frozenFourMultiple m

/-- Remote plus conditional mass zero at arbitrarily large volume. -/
theorem remotePlusProbability_pinnedFrozenCylinder (m : ℕ) :
    letI : NeZero (4 * (m + 1)) := ⟨by omega⟩
    remotePlusProbability pinnedFrozenTarget (pinnedFrozenCylinder m)
      (frozenFourHeightMultiple m) = 0 := by
  let _ : NeZero (4 * (m + 1)) := ⟨by omega⟩
  apply remotePlusProbability_exactOffOrbitHeightCylinder_eq_zero
    (u := pinnedFrozenTarget + (1, 0)) (w := pinnedFrozenTarget + (0, 1))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact frozenFourMultiple_pinned_neighbours_ne m
  · exact evenSpin_frozenFourMultiple m

/-- No positive constant works uniformly on this unrestricted retained class. -/
theorem no_positive_uniform_plus_bound_on_pinnedFrozenCylinder :
    ¬ ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ,
      letI : NeZero (4 * (m + 1)) := ⟨by omega⟩
      η ≤ remotePlusProbability pinnedFrozenTarget (pinnedFrozenCylinder m)
        (frozenFourHeightMultiple m) := by
  rintro ⟨η, hη, hbound⟩
  have hb := hbound 0
  rw [remotePlusProbability_pinnedFrozenCylinder] at hb
  linarith

end

end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect.NeighbourPinning
