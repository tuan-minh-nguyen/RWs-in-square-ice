import SquareIce.TorusLimit.DKKLMSpinLaw
import SquareIce.TorusLimit.DKKLMModEightSigns

/-!
# Forward consequences of the modulo-eight sign fields

The fields are evaluated on the actual E8 gauge heights.  The main local
results concern the complementary even and odd diagonals of a unit square.
No statement in this file conditions away either winding coordinate.
-/

open SquareIce.Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

/-- The first sign field evaluated at a (nominally odd) face height. -/
def zetaPlusField (h : Lattice → ℤ) (x : Lattice) : ℤ := zetaPlus (h x)

/-- The second sign field evaluated at a (nominally odd) face height. -/
def zetaMinusField (h : Lattice → ℤ) (x : Lattice) : ℤ := zetaMinus (h x)

lemma oddSpin_eq_zetaFields {h : Lattice → ℤ} (h0 : Even (h 0))
    (hh : OneLipschitz h) {x : Lattice} (hx : OddFace x) :
    oddSpin h x = zetaPlusField h x * zetaMinusField h x := by
  exact oddSpin_eq_zetaPlus_mul_zetaMinus (odd_height_of_even_zero h0 hh hx)

lemma zetaMinusField_eq_of_evenSpin_eq_one {h : Lattice → ℤ}
    (h0 : Even (h 0)) (hh : OneLipschitz h) {x u v : Lattice}
    (hx : EvenFace x) (hs : evenSpin h x = 1)
    (hu : Adjacent x u) (hv : Adjacent x v) :
    zetaMinusField h u = zetaMinusField h v := by
  exact zetaMinus_eq_of_evenSpin_eq_one (even_height_of_even_zero h0 hh hx) hs
    (height_step_pm hh hu) (height_step_pm hh hv)

lemma zetaPlusField_eq_of_evenSpin_eq_neg_one {h : Lattice → ℤ}
    (h0 : Even (h 0)) (hh : OneLipschitz h) {x u v : Lattice}
    (hx : EvenFace x) (hs : evenSpin h x = -1)
    (hu : Adjacent x u) (hv : Adjacent x v) :
    zetaPlusField h u = zetaPlusField h v := by
  exact zetaPlus_eq_of_evenSpin_eq_neg_one (even_height_of_even_zero h0 hh hx) hs
    (height_step_pm hh hu) (height_step_pm hh hv)

/-- On the actual odd diagonal, a change of the first field forces the dual
even diagonal to agree and have plus spins, while the second field is constant
and the odd spins change. -/
lemma zetaPlusField_ne_on_oddDiagonal {h : Lattice → ℤ}
    (h0 : Even (h 0)) (hh : OneLipschitz h) (x : Lattice)
    (hne : zetaPlusField h (oddDiagonal x).1 ≠ zetaPlusField h (oddDiagonal x).2) :
    h (evenDiagonal x).1 = h (evenDiagonal x).2 ∧
      zetaMinusField h (oddDiagonal x).1 = zetaMinusField h (oddDiagonal x).2 ∧
      evenSpin h (evenDiagonal x).1 = 1 ∧ evenSpin h (evenDiagonal x).2 = 1 ∧
      oddSpin h (oddDiagonal x).1 ≠ oddSpin h (oddDiagonal x).2 := by
  by_cases hx : EvenFace x
  · have he₀ : Even (h x) := even_height_of_even_zero h0 hh hx
    have he₁ : Even (h (x + (1, 1))) :=
      even_height_of_even_zero h0 hh (evenFace_of_diagonal (Or.inl rfl) hx)
    have ha : Odd (h (x + (1, 0))) := odd_height_of_even_zero h0 hh
      (oddFace_of_even_adjacent (Or.inl rfl) hx)
    have hb : Odd (h (x + (0, 1))) := odd_height_of_even_zero h0 hh
      (oddFace_of_even_adjacent (Or.inr (Or.inr (Or.inl rfl))) hx)
    simp only [oddDiagonal, if_pos hx, zetaPlusField] at hne
    have H := square_zetaPlus_ne he₀ he₁ ha hb
      (height_step_pm hh (show Adjacent x (x + (1, 0)) from Or.inl rfl))
      (height_step_pm hh (show Adjacent x (x + (0, 1)) from
        Or.inr (Or.inr (Or.inl rfl))))
      (height_step_pm hh (show Adjacent (x + (1, 0)) (x + (1, 1)) from
        Or.inr (Or.inr (Or.inl (by abel)))))
      (height_step_pm hh (show Adjacent (x + (0, 1)) (x + (1, 1)) from
        Or.inl (by abel))) hne
    simpa only [evenDiagonal, oddDiagonal, if_pos hx, zetaMinusField, evenSpin, oddSpin] using H
  · have ho : OddFace x := (evenFace_or_oddFace x).resolve_left hx
    have he₀ : Even (h (x + (1, 0))) := even_height_of_even_zero h0 hh
      (evenFace_of_odd_adjacent (Or.inr (Or.inl rfl)) ho)
    have he₁ : Even (h (x + (0, 1))) := even_height_of_even_zero h0 hh
      (evenFace_of_odd_adjacent (Or.inr (Or.inr (Or.inr rfl))) ho)
    have ha : Odd (h x) := odd_height_of_even_zero h0 hh ho
    have hb : Odd (h (x + (1, 1))) :=
      odd_height_of_even_zero h0 hh (oddFace_of_diagonal (Or.inl rfl) ho)
    simp only [oddDiagonal, if_neg hx, zetaPlusField] at hne
    have H := square_zetaPlus_ne he₀ he₁ ha hb
      (height_step_pm hh (show Adjacent (x + (1, 0)) x from Or.inr (Or.inl rfl)))
      (height_step_pm hh (show Adjacent (x + (1, 0)) (x + (1, 1)) from
        Or.inr (Or.inr (Or.inl (by abel)))))
      (height_step_pm hh (show Adjacent x (x + (0, 1)) from
        Or.inr (Or.inr (Or.inl rfl))))
      (height_step_pm hh (show Adjacent (x + (1, 1)) (x + (0, 1)) from
        Or.inr (Or.inl (by abel)))) hne
    simpa only [evenDiagonal, oddDiagonal, if_neg hx, zetaMinusField, evenSpin, oddSpin] using H

/-- The symmetric `B⁻` change statement on the actual diagonals. -/
lemma zetaMinusField_ne_on_oddDiagonal {h : Lattice → ℤ}
    (h0 : Even (h 0)) (hh : OneLipschitz h) (x : Lattice)
    (hne : zetaMinusField h (oddDiagonal x).1 ≠ zetaMinusField h (oddDiagonal x).2) :
    h (evenDiagonal x).1 = h (evenDiagonal x).2 ∧
      zetaPlusField h (oddDiagonal x).1 = zetaPlusField h (oddDiagonal x).2 ∧
      evenSpin h (evenDiagonal x).1 = -1 ∧ evenSpin h (evenDiagonal x).2 = -1 ∧
      oddSpin h (oddDiagonal x).1 ≠ oddSpin h (oddDiagonal x).2 := by
  by_cases hx : EvenFace x
  · have he₀ : Even (h x) := even_height_of_even_zero h0 hh hx
    have he₁ : Even (h (x + (1, 1))) :=
      even_height_of_even_zero h0 hh (evenFace_of_diagonal (Or.inl rfl) hx)
    have ha : Odd (h (x + (1, 0))) := odd_height_of_even_zero h0 hh
      (oddFace_of_even_adjacent (Or.inl rfl) hx)
    have hb : Odd (h (x + (0, 1))) := odd_height_of_even_zero h0 hh
      (oddFace_of_even_adjacent (Or.inr (Or.inr (Or.inl rfl))) hx)
    simp only [oddDiagonal, if_pos hx, zetaMinusField] at hne
    have H := square_zetaMinus_ne he₀ he₁ ha hb
      (height_step_pm hh (show Adjacent x (x + (1, 0)) from Or.inl rfl))
      (height_step_pm hh (show Adjacent x (x + (0, 1)) from
        Or.inr (Or.inr (Or.inl rfl))))
      (height_step_pm hh (show Adjacent (x + (1, 0)) (x + (1, 1)) from
        Or.inr (Or.inr (Or.inl (by abel)))))
      (height_step_pm hh (show Adjacent (x + (0, 1)) (x + (1, 1)) from
        Or.inl (by abel))) hne
    simpa only [evenDiagonal, oddDiagonal, if_pos hx, zetaPlusField, evenSpin, oddSpin] using H
  · have ho : OddFace x := (evenFace_or_oddFace x).resolve_left hx
    have he₀ : Even (h (x + (1, 0))) := even_height_of_even_zero h0 hh
      (evenFace_of_odd_adjacent (Or.inr (Or.inl rfl)) ho)
    have he₁ : Even (h (x + (0, 1))) := even_height_of_even_zero h0 hh
      (evenFace_of_odd_adjacent (Or.inr (Or.inr (Or.inr rfl))) ho)
    have ha : Odd (h x) := odd_height_of_even_zero h0 hh ho
    have hb : Odd (h (x + (1, 1))) :=
      odd_height_of_even_zero h0 hh (oddFace_of_diagonal (Or.inl rfl) ho)
    simp only [oddDiagonal, if_neg hx, zetaMinusField] at hne
    have H := square_zetaMinus_ne he₀ he₁ ha hb
      (height_step_pm hh (show Adjacent (x + (1, 0)) x from Or.inr (Or.inl rfl)))
      (height_step_pm hh (show Adjacent (x + (1, 0)) (x + (1, 1)) from
        Or.inr (Or.inr (Or.inl (by abel)))))
      (height_step_pm hh (show Adjacent x (x + (0, 1)) from
        Or.inr (Or.inr (Or.inl rfl))))
      (height_step_pm hh (show Adjacent (x + (1, 1)) (x + (0, 1)) from
        Or.inr (Or.inl (by abel)))) hne
    simpa only [evenDiagonal, oddDiagonal, if_neg hx, zetaPlusField, evenSpin, oddSpin] using H

lemma gaugeHeight_zero_even {L : ℕ} [NeZero L] (a : E8Environment L × Bool) :
    Even (gaugeHeight a 0) := by
  cases hg : a.2 <;> simp [gaugeHeight, hg]

lemma gaugeHeight_oneLipschitz {L : ℕ} [NeZero L] (a : E8Environment L × Bool) :
    OneLipschitz (gaugeHeight a) := by
  intro x y hxy
  simpa only [gaugeHeight, add_sub_add_right_eq_sub] using
    normalizedHeight_oneLipschitz (periodicLift a.1.1) x y hxy

lemma even_gaugeHeight {L : ℕ} [NeZero L] (a : E8Environment L × Bool)
    {x : Lattice} (hx : EvenFace x) : Even (gaugeHeight a x) :=
  even_height_of_even_zero (gaugeHeight_zero_even a) (gaugeHeight_oneLipschitz a) hx

lemma odd_gaugeHeight {L : ℕ} [NeZero L] (a : E8Environment L × Bool)
    {x : Lattice} (hx : OddFace x) : Odd (gaugeHeight a x) :=
  odd_height_of_even_zero (gaugeHeight_zero_even a) (gaugeHeight_oneLipschitz a) hx

/-- The first field descended to the torus using the representative lift. -/
noncomputable def torusZetaPlusField {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (x : Vertex L) : ℤ :=
  zetaPlusField (gaugeHeight a) (vertexRep L x)

/-- The second field descended to the torus using the representative lift. -/
noncomputable def torusZetaMinusField {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (x : Vertex L) : ℤ :=
  zetaMinusField (gaugeHeight a) (vertexRep L x)

theorem torusZetaPlusField_vertexMod {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (x : Lattice) :
    torusZetaPlusField a (vertexMod L x) = zetaPlusField (gaugeHeight a) x := by
  unfold torusZetaPlusField zetaPlusField
  apply zetaPlus_eq_of_eight_dvd_sub
  simpa only [gaugeHeight, add_sub_add_right_eq_sub] using
    (hasEightPeriodGains_iff_same_residue a.1.1).mp a.1.2
      (vertexRep L (vertexMod L x)) x (vertexMod_vertexRep L (vertexMod L x))

theorem torusZetaMinusField_vertexMod {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (x : Lattice) :
    torusZetaMinusField a (vertexMod L x) = zetaMinusField (gaugeHeight a) x := by
  unfold torusZetaMinusField zetaMinusField
  apply zetaMinus_eq_of_eight_dvd_sub
  simpa only [gaugeHeight, add_sub_add_right_eq_sub] using
    (hasEightPeriodGains_iff_same_residue a.1.1).mp a.1.2
      (vertexRep L (vertexMod L x)) x (vertexMod_vertexRep L (vertexMod L x))

end SquareIce.TorusLimit.DKKLMAuxiliary


namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

/-- Open even edges whose two even endpoints have spin `+1`. -/
noncomputable def openPlusEdges {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (B : Finset (Vertex L)) : Finset (Vertex L) := by
  classical
  exact B.filter fun x =>
    torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).1) = true ∧
      torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).2) = true

/-- Open even edges whose two even endpoints have spin `-1`. -/
noncomputable def openMinusEdges {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (B : Finset (Vertex L)) : Finset (Vertex L) := by
  classical
  exact B.filter fun x =>
    torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).1) = false ∧
      torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).2) = false

@[simp] theorem mem_openPlusEdges {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (B : Finset (Vertex L)) (x : Vertex L) :
    x ∈ openPlusEdges a B ↔ x ∈ B ∧
      torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).1) = true ∧
      torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).2) = true := by
  classical
  simp [openPlusEdges]

@[simp] theorem mem_openMinusEdges {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (B : Finset (Vertex L)) (x : Vertex L) :
    x ∈ openMinusEdges a B ↔ x ∈ B ∧
      torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).1) = false ∧
      torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).2) = false := by
  classical
  simp [openMinusEdges]

theorem openPlusEdges_subset {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (B : Finset (Vertex L)) : openPlusEdges a B ⊆ B := by
  intro x hx
  exact (mem_openPlusEdges a B x).mp hx |>.1

theorem openMinusEdges_subset {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (B : Finset (Vertex L)) : openMinusEdges a B ⊆ B := by
  intro x hx
  exact (mem_openMinusEdges a B x).mp hx |>.1

theorem disjoint_openPlusEdges_openMinusEdges {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (B : Finset (Vertex L)) :
    Disjoint (openPlusEdges a B) (openMinusEdges a B) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxp hxm
  have hp := (mem_openPlusEdges a B x).mp hxp
  have hm := (mem_openMinusEdges a B x).mp hxm
  rw [hp.2.1] at hm
  simp at hm

/-- On an agreement subset, the two signed open pieces exhaust `B`. -/
theorem openPlusEdges_union_openMinusEdges {L : ℕ} [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hBA : B ⊆ evenAgreements a.1.1) :
    openPlusEdges a B ∪ openMinusEdges a B = B := by
  classical
  ext x
  simp only [Finset.mem_union, mem_openPlusEdges, mem_openMinusEdges]
  by_cases hxB : x ∈ B
  · have hs := (mem_evenAgreements_iff_torusSpin hL a x).mp (hBA hxB)
    cases hp : torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).1) <;>
      cases hm : torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).2) <;>
      simp_all
  · simp [hxB]

lemma torusSpin_eq_true_of_evenSpin_eq_one {L : ℕ} [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) {x : Lattice} (hx : EvenFace x)
    (hs : evenSpin (gaugeHeight a) x = 1) :
    torusSpin a (vertexMod L x) = true := by
  have hread := torusSpin_vertexMod hL a x
  simp only [faceSpin, if_pos hx] at hread
  cases ht : torusSpin a (vertexMod L x) <;> simp_all

lemma torusSpin_eq_false_of_evenSpin_eq_neg_one {L : ℕ} [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) {x : Lattice} (hx : EvenFace x)
    (hs : evenSpin (gaugeHeight a) x = -1) :
    torusSpin a (vertexMod L x) = false := by
  have hread := torusSpin_vertexMod hL a x
  simp only [faceSpin, if_pos hx] at hread
  cases ht : torusSpin a (vertexMod L x) <;> simp_all

lemma evenFace_evenDiagonal_fst {L : ℕ} [NeZero L] (x : Vertex L) :
    EvenFace (evenDiagonal (vertexRep L x)).1 := by
  by_cases hx : EvenFace (vertexRep L x)
  · simpa only [evenDiagonal, if_pos hx] using hx
  · have ho : OddFace (vertexRep L x) := (evenFace_or_oddFace _).resolve_left hx
    simpa only [evenDiagonal, if_neg hx] using
      (evenFace_of_odd_adjacent (show Adjacent (vertexRep L x + (1, 0)) (vertexRep L x)
        from Or.inr (Or.inl rfl)) ho)

lemma evenFace_evenDiagonal_snd {L : ℕ} [NeZero L] (x : Vertex L) :
    EvenFace (evenDiagonal (vertexRep L x)).2 := by
  by_cases hx : EvenFace (vertexRep L x)
  · simpa only [evenDiagonal, if_pos hx] using
      (evenFace_of_diagonal (show DiagonalAdjacent (vertexRep L x)
        (vertexRep L x + (1, 1)) from Or.inl rfl) hx)
  · have ho : OddFace (vertexRep L x) := (evenFace_or_oddFace _).resolve_left hx
    simpa only [evenDiagonal, if_neg hx] using
      (evenFace_of_odd_adjacent (show Adjacent (vertexRep L x + (0, 1)) (vertexRep L x)
        from Or.inr (Or.inr (Or.inr rfl))) ho)

/-- A change of the descended first field across an odd edge makes its dual
open and plus-signed.  The actual auxiliary cover supplies openness. -/
theorem mem_openPlusEdges_of_torusZetaPlusField_ne {L : ℕ} [NeZero L]
    (hL : Even L) (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (x : Vertex L)
    (hne : torusZetaPlusField a (vertexMod L (oddDiagonal (vertexRep L x)).1) ≠
      torusZetaPlusField a (vertexMod L (oddDiagonal (vertexRep L x)).2)) :
    x ∈ openPlusEdges a B := by
  classical
  rw [torusZetaPlusField_vertexMod, torusZetaPlusField_vertexMod] at hne
  obtain ⟨he, _hm, hp₁, hp₂, ho⟩ := zetaPlusField_ne_on_oddDiagonal
    (gaugeHeight_zero_even a) (gaugeHeight_oneLipschitz a) (vertexRep L x) hne
  have hxD : x ∉ oddAgreements a.1.1 := by
    simp only [oddAgreements, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hd
    apply ho
    have hg : gaugeHeight a (oddDiagonal (vertexRep L x)).1 =
        gaugeHeight a (oddDiagonal (vertexRep L x)).2 := by
      simp only [gaugeHeight, hd]
    simpa only [oddSpin] using congrArg (fun n : ℤ => signPow ((n - 1) / 2)) hg
  have hxB : x ∈ B := by
    have hxU : x ∈ B ∪ oddAgreements a.1.1 := by
      rw [hadm.2]
      exact Finset.mem_univ x
    exact (Finset.mem_union.mp hxU).resolve_right hxD
  exact (mem_openPlusEdges a B x).mpr ⟨hxB,
    torusSpin_eq_true_of_evenSpin_eq_one hL a (evenFace_evenDiagonal_fst x) hp₁,
    torusSpin_eq_true_of_evenSpin_eq_one hL a (evenFace_evenDiagonal_snd x) hp₂⟩

/-- The symmetric negative-signed change statement. -/
theorem mem_openMinusEdges_of_torusZetaMinusField_ne {L : ℕ} [NeZero L]
    (hL : Even L) (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (x : Vertex L)
    (hne : torusZetaMinusField a (vertexMod L (oddDiagonal (vertexRep L x)).1) ≠
      torusZetaMinusField a (vertexMod L (oddDiagonal (vertexRep L x)).2)) :
    x ∈ openMinusEdges a B := by
  classical
  rw [torusZetaMinusField_vertexMod, torusZetaMinusField_vertexMod] at hne
  obtain ⟨he, _hp, hm₁, hm₂, ho⟩ := zetaMinusField_ne_on_oddDiagonal
    (gaugeHeight_zero_even a) (gaugeHeight_oneLipschitz a) (vertexRep L x) hne
  have hxD : x ∉ oddAgreements a.1.1 := by
    simp only [oddAgreements, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hd
    apply ho
    have hg : gaugeHeight a (oddDiagonal (vertexRep L x)).1 =
        gaugeHeight a (oddDiagonal (vertexRep L x)).2 := by
      simp only [gaugeHeight, hd]
    simpa only [oddSpin] using congrArg (fun n : ℤ => signPow ((n - 1) / 2)) hg
  have hxB : x ∈ B := by
    have hxU : x ∈ B ∪ oddAgreements a.1.1 := by
      rw [hadm.2]
      exact Finset.mem_univ x
    exact (Finset.mem_union.mp hxU).resolve_right hxD
  exact (mem_openMinusEdges a B x).mpr ⟨hxB,
    torusSpin_eq_false_of_evenSpin_eq_neg_one hL a (evenFace_evenDiagonal_fst x) hm₁,
    torusSpin_eq_false_of_evenSpin_eq_neg_one hL a (evenFace_evenDiagonal_snd x) hm₂⟩

end SquareIce.TorusLimit.DKKLMAuxiliary


namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

/-- The other descended component is constant when the first one changes. -/
theorem torusZetaMinusField_eq_of_torusZetaPlusField_ne {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (x : Vertex L)
    (hne : torusZetaPlusField a (vertexMod L (oddDiagonal (vertexRep L x)).1) ≠
      torusZetaPlusField a (vertexMod L (oddDiagonal (vertexRep L x)).2)) :
    torusZetaMinusField a (vertexMod L (oddDiagonal (vertexRep L x)).1) =
      torusZetaMinusField a (vertexMod L (oddDiagonal (vertexRep L x)).2) := by
  rw [torusZetaPlusField_vertexMod, torusZetaPlusField_vertexMod] at hne
  rw [torusZetaMinusField_vertexMod, torusZetaMinusField_vertexMod]
  exact (zetaPlusField_ne_on_oddDiagonal (gaugeHeight_zero_even a)
    (gaugeHeight_oneLipschitz a) (vertexRep L x) hne).2.1

/-- The first descended component is constant when the second one changes. -/
theorem torusZetaPlusField_eq_of_torusZetaMinusField_ne {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (x : Vertex L)
    (hne : torusZetaMinusField a (vertexMod L (oddDiagonal (vertexRep L x)).1) ≠
      torusZetaMinusField a (vertexMod L (oddDiagonal (vertexRep L x)).2)) :
    torusZetaPlusField a (vertexMod L (oddDiagonal (vertexRep L x)).1) =
      torusZetaPlusField a (vertexMod L (oddDiagonal (vertexRep L x)).2) := by
  rw [torusZetaMinusField_vertexMod, torusZetaMinusField_vertexMod] at hne
  rw [torusZetaPlusField_vertexMod, torusZetaPlusField_vertexMod]
  exact (zetaMinusField_ne_on_oddDiagonal (gaugeHeight_zero_even a)
    (gaugeHeight_oneLipschitz a) (vertexRep L x) hne).2.1

/-- Thus the first field is constant across every odd edge outside `B⁺`. -/
theorem torusZetaPlusField_eq_of_not_mem_openPlusEdges {L : ℕ} [NeZero L]
    (hL : Even L) (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (x : Vertex L) (hx : x ∉ openPlusEdges a B) :
    torusZetaPlusField a (vertexMod L (oddDiagonal (vertexRep L x)).1) =
      torusZetaPlusField a (vertexMod L (oddDiagonal (vertexRep L x)).2) := by
  by_contra hne
  exact hx (mem_openPlusEdges_of_torusZetaPlusField_ne hL a hadm x hne)

/-- Thus the second field is constant across every odd edge outside `B⁻`. -/
theorem torusZetaMinusField_eq_of_not_mem_openMinusEdges {L : ℕ} [NeZero L]
    (hL : Even L) (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (x : Vertex L) (hx : x ∉ openMinusEdges a B) :
    torusZetaMinusField a (vertexMod L (oddDiagonal (vertexRep L x)).1) =
      torusZetaMinusField a (vertexMod L (oddDiagonal (vertexRep L x)).2) := by
  by_contra hne
  exact hx (mem_openMinusEdges_of_torusZetaMinusField_ne hL a hadm x hne)

end SquareIce.TorusLimit.DKKLMAuxiliary
