import SquareIce.RaySpinka.Exploration.ActualInitialDomains
import SquareIce.TorusLimit.Entropy.FiniteBox

set_option warningAsError true
set_option autoImplicit false

/-!
# Finite counting for alternating-boundary proper three-colourings

Elementary parity-preserving cones and lattice operations used to transplant
bounded independent reflected-box families into an exact `Height01` square.
No probability, infinite-volume limit or full O1 statement occurs here.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.RaySpinka.AlternatingBoundaryCount

open SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.TorusLimit
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess

noncomputable section

private lemma abs_eq_one_of_bounds_of_odd {d : ℤ}
    (hb : |d| ≤ 1) (ho : d % 2 = 1) : |d| = 1 := by
  have h := (abs_le).mp hb
  have hd : d = 1 ∨ d = -1 := by omega
  rcases hd with rfl | rfl <;> norm_num

private lemma minmax_abs_eq_one {op : ℤ → ℤ → ℤ}
    (hop : op = min ∨ op = max)
    {f g : (ℤ × ℤ) → ℤ}
    (hf : IsHeight f) (hg : IsHeight g)
    (hmf : ∀ z, f z % 2 = height01 z % 2)
    (hmg : ∀ z, g z % 2 = height01 z % 2)
    {z w : (ℤ × ℤ)} (hzw : ColoringAdjacent z w) :
    |op (f z) (g z) - op (f w) (g w)| = 1 := by
  have hf' := (isHeight_iff_adjacent f).mp hf z w hzw
  have hg' := (isHeight_iff_adjacent g).mp hg z w hzw
  have hp := evenVertex_iff_not_of_adjacent hzw
  have hpo : ∀ a b : ℤ, a % 2 = height01 z % 2 →
      b % 2 = height01 w % 2 → (a - b) % 2 = 1 := by
    intro a b ha hb
    by_cases hz : EvenVertex z
    · have hw : ¬ EvenVertex w := hp.mp hz
      simp [height01, hz, hw] at ha hb
      omega
    · have hw : EvenVertex w := by
        by_contra hnw
        exact hz (hp.mpr hnw)
      simp [height01, hz, hw] at ha hb
      omega
  have hfl := (abs_le).mp hf'.le
  have hgl := (abs_le).mp hg'.le
  have hfz := hmf z
  have hfw := hmf w
  have hgz := hmg z
  have hgw := hmg w
  rcases hop with rfl | rfl <;>
    simp only [min_def, max_def] <;>
    split <;> split <;>
    apply abs_eq_one_of_bounds_of_odd <;>
    first
      | exact hf'.le
      | exact hg'.le
      | (rw [abs_le]; constructor <;> omega)
      | exact hpo _ _ (by assumption) (by assumption)

lemma isHeight_min_of_modEq {f g : (ℤ × ℤ) → ℤ}
    (hf : IsHeight f) (hg : IsHeight g)
    (hmf : ∀ z, f z % 2 = height01 z % 2)
    (hmg : ∀ z, g z % 2 = height01 z % 2) :
    IsHeight (fun z => min (f z) (g z)) := by
  rw [isHeight_iff_adjacent]
  intro z w hzw
  exact minmax_abs_eq_one (Or.inl rfl) hf hg hmf hmg hzw

lemma isHeight_max_of_modEq {f g : (ℤ × ℤ) → ℤ}
    (hf : IsHeight f) (hg : IsHeight g)
    (hmf : ∀ z, f z % 2 = height01 z % 2)
    (hmg : ∀ z, g z % 2 = height01 z % 2) :
    IsHeight (fun z => max (f z) (g z)) := by
  rw [isHeight_iff_adjacent]
  intro z w hzw
  exact minmax_abs_eq_one (Or.inr rfl) hf hg hmf hmg hzw

private lemma min_modEq {f g : (ℤ × ℤ) → ℤ}
    (hmf : ∀ z, f z % 2 = height01 z % 2)
    (hmg : ∀ z, g z % 2 = height01 z % 2) (z) :
    min (f z) (g z) % 2 = height01 z % 2 := by
  simp only [min_def]
  split
  · exact hmf z
  · exact hmg z

private lemma max_modEq {f g : (ℤ × ℤ) → ℤ}
    (hmf : ∀ z, f z % 2 = height01 z % 2)
    (hmg : ∀ z, g z % 2 = height01 z % 2) (z) :
    max (f z) (g z) % 2 = height01 z % 2 := by
  simp only [max_def]
  split
  · exact hmg z
  · exact hmf z

private lemma natAbs_modEq (x : ℤ) : (x.natAbs : ℤ) % 2 = x % 2 := by
  by_cases hx : 0 ≤ x
  · rw [Int.natAbs_of_nonneg hx]
  · have hx' : 0 ≤ -x := by omega
    have hn : ((-x).natAbs : ℤ) = -x := Int.natAbs_of_nonneg hx'
    rw [← Int.natAbs_neg x]
    change ((-x).natAbs : ℤ) % 2 = x % 2
    rw [hn]
    omega

/-- Lower Manhattan cone with value `height01 e` at `e`. -/
def lowerCone (e z : (ℤ × ℤ)) : ℤ :=
  height01 e - (latticeRadius (z - e) : ℤ)

/-- Upper Manhattan cone with value `height01 e` at `e`. -/
def upperCone (e z : (ℤ × ℤ)) : ℤ :=
  height01 e + (latticeRadius (z - e) : ℤ)

lemma lowerCone_isHeight (e : (ℤ × ℤ)) : IsHeight (lowerCone e) := by
  intro z
  constructor
  · simp only [lowerCone, east, latticeRadius, Nat.cast_add, Int.natCast_natAbs, Prod.fst_sub, Prod.snd_sub]
    have heq : height01 e - (|z.1 + 1 - e.1| + |z.2 - e.2|) -
        (height01 e - (|z.1 - e.1| + |z.2 - e.2|)) =
        -(|z.1 - e.1 + 1| - |z.1 - e.1|) := by ring
    rw [heq, abs_neg]
    exact abs_abs_add_one_sub (z.1 - e.1)
  · simp only [lowerCone, north, latticeRadius, Nat.cast_add, Int.natCast_natAbs, Prod.fst_sub, Prod.snd_sub]
    have heq : height01 e - (|z.1 - e.1| + |z.2 + 1 - e.2|) -
        (height01 e - (|z.1 - e.1| + |z.2 - e.2|)) =
        -(|z.2 - e.2 + 1| - |z.2 - e.2|) := by ring
    rw [heq, abs_neg]
    exact abs_abs_add_one_sub (z.2 - e.2)

lemma upperCone_isHeight (e : (ℤ × ℤ)) : IsHeight (upperCone e) := by
  intro z
  constructor
  · simp only [upperCone, east, latticeRadius, Nat.cast_add, Int.natCast_natAbs, Prod.fst_sub, Prod.snd_sub]
    have heq : height01 e + (|z.1 + 1 - e.1| + |z.2 - e.2|) -
        (height01 e + (|z.1 - e.1| + |z.2 - e.2|)) =
        |z.1 - e.1 + 1| - |z.1 - e.1| := by ring
    rw [heq]
    exact abs_abs_add_one_sub (z.1 - e.1)
  · simp only [upperCone, north, latticeRadius, Nat.cast_add, Int.natCast_natAbs, Prod.fst_sub, Prod.snd_sub]
    have heq : height01 e + (|z.1 - e.1| + |z.2 + 1 - e.2|) -
        (height01 e + (|z.1 - e.1| + |z.2 - e.2|)) =
        |z.2 - e.2 + 1| - |z.2 - e.2| := by ring
    rw [heq]
    exact abs_abs_add_one_sub (z.2 - e.2)

private lemma coordinate_mod_two_eq_height01 (z : ℤ × ℤ) :
    (z.1 + z.2) % 2 = height01 z := by
  by_cases hz : EvenVertex z
  · have he : (z.1 + z.2) % 2 = 0 := Int.even_iff.mp hz
    simpa [height01, hz] using he
  · have ho : (z.1 + z.2) % 2 = 1 := by
      apply Int.odd_iff.mp
      exact Int.not_even_iff_odd.mp hz
    simpa [height01, hz] using ho

private lemma latticeRadius_sub_modEq (e z : ℤ × ℤ) :
    (latticeRadius (z - e) : ℤ) % 2 = (height01 z - height01 e) % 2 := by
  have hx := natAbs_modEq (z.1 - e.1)
  have hy := natAbs_modEq (z.2 - e.2)
  have hz := coordinate_mod_two_eq_height01 z
  have he := coordinate_mod_two_eq_height01 e
  unfold latticeRadius
  simp only [Prod.fst_sub, Prod.snd_sub, Nat.cast_add]
  rw [Int.add_emod, hx, hy]
  omega

lemma lowerCone_modEq (e z : (ℤ × ℤ)) :
    lowerCone e z % 2 = height01 z % 2 := by
  have hd := latticeRadius_sub_modEq e z
  change Int.ModEq 2 (lowerCone e z) (height01 z)
  apply Int.modEq_iff_dvd.mpr
  have hdvd : (2 : ℤ) ∣ (height01 z - height01 e) -
      (latticeRadius (z - e) : ℤ) := Int.modEq_iff_dvd.mp hd
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨height01 z - height01 e - k, ?_⟩
  simp only [lowerCone]
  linarith

lemma upperCone_modEq (e z : (ℤ × ℤ)) :
    upperCone e z % 2 = height01 z % 2 := by
  have hd := latticeRadius_sub_modEq e z
  change Int.ModEq 2 (upperCone e z) (height01 z)
  apply Int.modEq_iff_dvd.mpr
  have hdvd : (2 : ℤ) ∣ (height01 z - height01 e) -
      (latticeRadius (z - e) : ℤ) := Int.modEq_iff_dvd.mp hd
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  simp only [upperCone]
  linarith

/-- Pointwise finite upper and lower envelopes of all boundary cones. -/
noncomputable def lowerEnvelope (E : Finset (ℤ × ℤ)) (hE : E.Nonempty) : (ℤ × ℤ) → ℤ :=
  E.sup' hE lowerCone

noncomputable def upperEnvelope (E : Finset (ℤ × ℤ)) (hE : E.Nonempty) : (ℤ × ℤ) → ℤ :=
  E.inf' hE upperCone

lemma lowerEnvelope_apply (E : Finset (ℤ × ℤ)) (hE : E.Nonempty) (z : ℤ × ℤ) :
    lowerEnvelope E hE z = E.sup' hE (fun e => lowerCone e z) := by
  exact Finset.sup'_apply hE lowerCone z

lemma upperEnvelope_apply (E : Finset (ℤ × ℤ)) (hE : E.Nonempty) (z : ℤ × ℤ) :
    upperEnvelope E hE z = E.inf' hE (fun e => upperCone e z) := by
  exact Finset.inf'_apply hE upperCone z

lemma lowerEnvelope_isHeight (E : Finset (ℤ × ℤ)) (hE : E.Nonempty) :
    IsHeight (lowerEnvelope E hE) := by
  exact (Finset.sup'_induction hE lowerCone
    (p := fun f => IsHeight f ∧ ∀ z, f z % 2 = height01 z % 2)
    (fun f hf g hg => ⟨isHeight_max_of_modEq hf.1 hg.1 hf.2 hg.2,
      max_modEq hf.2 hg.2⟩)
    (fun e _ => ⟨lowerCone_isHeight e, lowerCone_modEq e⟩)).1

lemma upperEnvelope_isHeight (E : Finset (ℤ × ℤ)) (hE : E.Nonempty) :
    IsHeight (upperEnvelope E hE) := by
  exact (Finset.inf'_induction hE upperCone
    (p := fun f => IsHeight f ∧ ∀ z, f z % 2 = height01 z % 2)
    (fun f hf g hg => ⟨isHeight_min_of_modEq hf.1 hg.1 hf.2 hg.2,
      min_modEq hf.2 hg.2⟩)
    (fun e _ => ⟨upperCone_isHeight e, upperCone_modEq e⟩)).1

lemma lowerEnvelope_modEq (E : Finset (ℤ × ℤ)) (hE : E.Nonempty) (z : (ℤ × ℤ)) :
    lowerEnvelope E hE z % 2 = height01 z % 2 := by
  exact (Finset.sup'_induction hE lowerCone
    (p := fun f => IsHeight f ∧ ∀ z, f z % 2 = height01 z % 2)
    (fun f hf g hg => ⟨isHeight_max_of_modEq hf.1 hg.1 hf.2 hg.2,
      max_modEq hf.2 hg.2⟩)
    (fun e _ => ⟨lowerCone_isHeight e, lowerCone_modEq e⟩)).2 z

lemma upperEnvelope_modEq (E : Finset (ℤ × ℤ)) (hE : E.Nonempty) (z : (ℤ × ℤ)) :
    upperEnvelope E hE z % 2 = height01 z % 2 := by
  exact (Finset.inf'_induction hE upperCone
    (p := fun f => IsHeight f ∧ ∀ z, f z % 2 = height01 z % 2)
    (fun f hf g hg => ⟨isHeight_min_of_modEq hf.1 hg.1 hf.2 hg.2,
      min_modEq hf.2 hg.2⟩)
    (fun e _ => ⟨upperCone_isHeight e, upperCone_modEq e⟩)).2 z

private lemma height01_nonneg (z : (ℤ × ℤ)) : 0 ≤ height01 z := by
  simp [height01]
  split <;> norm_num

private lemma height01_le_one (z : (ℤ × ℤ)) : height01 z ≤ 1 := by
  simp [height01]
  split <;> norm_num

private lemma latticeRadius_neg (z : ℤ × ℤ) :
    latticeRadius (-z) = latticeRadius z := by
  simp [latticeRadius]

private lemma latticeRadius_pos_of_ne {z : (ℤ × ℤ)} (hz : z ≠ 0) : 0 < latticeRadius z := by
  rcases z with ⟨x, y⟩
  simp only [latticeRadius] at hz ⊢
  by_cases hx : x = 0
  · subst x
    have hy : y ≠ 0 := by
      intro hy
      apply hz
      simp [hy]
    exact Nat.add_pos_right _ (Int.natAbs_pos.mpr hy)
  · exact Nat.add_pos_left (Int.natAbs_pos.mpr hx) _

/-- Clamp a bounded height between the lower and upper boundary envelopes. -/
noncomputable def boundaryClamp (E : Finset (ℤ × ℤ)) (hE : E.Nonempty)
    (h : (ℤ × ℤ) → ℤ) : (ℤ × ℤ) → ℤ :=
  fun z => min (max (h z) (lowerEnvelope E hE z)) (upperEnvelope E hE z)

lemma boundaryClamp_isHeight (E : Finset (ℤ × ℤ)) (hE : E.Nonempty)
    {h : (ℤ × ℤ) → ℤ} (hh : IsHeight h) (hmod : ∀ z, h z % 2 = height01 z % 2) :
    IsHeight (boundaryClamp E hE h) := by
  have hm := isHeight_max_of_modEq hh (lowerEnvelope_isHeight E hE)
    hmod (lowerEnvelope_modEq E hE)
  exact isHeight_min_of_modEq hm (upperEnvelope_isHeight E hE)
    (max_modEq hmod (lowerEnvelope_modEq E hE)) (upperEnvelope_modEq E hE)

lemma boundaryClamp_modEq (E : Finset (ℤ × ℤ)) (hE : E.Nonempty)
    {h : (ℤ × ℤ) → ℤ} (hmod : ∀ z, h z % 2 = height01 z % 2) (z : (ℤ × ℤ)) :
    boundaryClamp E hE h z % 2 = height01 z % 2 := by
  exact min_modEq (max_modEq hmod (lowerEnvelope_modEq E hE))
    (upperEnvelope_modEq E hE) z

@[simp] lemma lowerCone_self (e : (ℤ × ℤ)) : lowerCone e e = height01 e := by
  simp [lowerCone, latticeRadius]

@[simp] lemma upperCone_self (e : (ℤ × ℤ)) : upperCone e e = height01 e := by
  simp [upperCone, latticeRadius]

private lemma cone_sub_le_latticeRadius (e z : (ℤ × ℤ)) :
    height01 e - height01 z ≤ (latticeRadius (z - e) : ℤ) := by
  by_cases hze : z = e
  · subst z
    simp [latticeRadius]
  have hd : 1 ≤ (latticeRadius (z - e) : ℤ) := by
    have hn : z - e ≠ 0 := sub_ne_zero.mpr hze
    have hp := latticeRadius_pos_of_ne hn
    exact_mod_cast hp
  have he0 := height01_nonneg e
  have he1 := height01_le_one e
  have hz0 := height01_nonneg z
  have hz1 := height01_le_one z
  omega

lemma lowerEnvelope_eq_on_mem (E : Finset (ℤ × ℤ)) (hE : E.Nonempty)
    {e : (ℤ × ℤ)} (he : e ∈ E) : lowerEnvelope E hE e = height01 e := by
  rw [lowerEnvelope_apply]
  apply le_antisymm
  · apply Finset.sup'_le
    intro c hc
    unfold lowerCone
    have h := cone_sub_le_latticeRadius c e
    omega
  · have hs := Finset.le_sup' (fun c => lowerCone c e) he
    rw [lowerCone_self] at hs
    exact hs

lemma upperEnvelope_eq_on_mem (E : Finset (ℤ × ℤ)) (hE : E.Nonempty)
    {e : (ℤ × ℤ)} (he : e ∈ E) : upperEnvelope E hE e = height01 e := by
  rw [upperEnvelope_apply]
  apply le_antisymm
  · have hs := Finset.inf'_le (fun c => upperCone c e) he
    rw [upperCone_self] at hs
    exact hs
  · apply Finset.le_inf'
    intro c hc
    unfold upperCone
    have h := cone_sub_le_latticeRadius e c
    have hr : latticeRadius (e - c) = latticeRadius (c - e) := by
      rw [show e - c = -(c - e) by abel, latticeRadius_neg]
    rw [hr]
    omega

lemma boundaryClamp_eq_on_mem (E : Finset (ℤ × ℤ)) (hE : E.Nonempty)
    (h : (ℤ × ℤ) → ℤ) {e : (ℤ × ℤ)} (he : e ∈ E) :
    boundaryClamp E hE h e = height01 e := by
  simp [boundaryClamp, lowerEnvelope_eq_on_mem E hE he,
    upperEnvelope_eq_on_mem E hE he]

lemma lowerEnvelope_le_of_forall (E : Finset (ℤ × ℤ)) (hE : E.Nonempty)
    {h : (ℤ × ℤ) → ℤ} {z : (ℤ × ℤ)}
    (hz : ∀ e ∈ E, lowerCone e z ≤ h z) : lowerEnvelope E hE z ≤ h z := by
  rw [lowerEnvelope_apply]
  exact Finset.sup'_le hE _ hz

lemma le_upperEnvelope_of_forall (E : Finset (ℤ × ℤ)) (hE : E.Nonempty)
    {h : (ℤ × ℤ) → ℤ} {z : (ℤ × ℤ)}
    (hz : ∀ e ∈ E, h z ≤ upperCone e z) : h z ≤ upperEnvelope E hE z := by
  rw [upperEnvelope_apply]
  exact Finset.le_inf' hE _ hz

lemma boundaryClamp_eq_of_between (E : Finset (ℤ × ℤ)) (hE : E.Nonempty)
    {h : (ℤ × ℤ) → ℤ} {z : (ℤ × ℤ)}
    (hl : lowerEnvelope E hE z ≤ h z) (hu : h z ≤ upperEnvelope E hE z) :
    boundaryClamp E hE h z = h z := by
  simp [boundaryClamp, max_eq_left hl, min_eq_left hu]

end
end SquareIce.RaySpinka.AlternatingBoundaryCount
