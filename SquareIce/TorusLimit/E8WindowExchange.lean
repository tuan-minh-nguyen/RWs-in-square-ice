import SquareIce.TorusLimit.DKKLMPolarDomain
import SquareIce.TorusLimit.DKKLMSpinLaw
import SquareIce.TorusLimit.DKKLMModEightForward

/-!
# Homogeneous-boundary height exchange in the E8 sector

The interior is inserted by adding a periodic correction to the exterior
height. The correction preserves each integer period gain of the exterior.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

variable {L : ℕ}

/-- The interior representatives have a one-face margin in the
fundamental square. -/
def InteriorInFundamentalSquare (D : PolarDomain L) : Prop :=
  ∀ v ∈ D.interior, 0 < (vertexRep L v).1 ∧ (vertexRep L v).1 < (L : ℤ) - 1 ∧
    0 < (vertexRep L v).2 ∧ (vertexRep L v).2 < (L : ℤ) - 1

/-- The reference height of the marked boundary representatives. -/
def windowLevel (D : PolarDomain L) (h : Lattice → ℤ) : ℤ :=
  h (vertexRep L (vertexMod L D.plusFace))

/-- Every marked boundary representative has the same positive-spin
height. -/
structure E8HomogeneousBoundary (D : PolarDomain L) (h : Lattice → ℤ) : Prop where
  level_dvd : (4 : ℤ) ∣ windowLevel D h
  level_eq : ∀ v : Vertex L, D.boundarySign v ≠ none → h (vertexRep L v) = windowLevel D h

variable [NeZero L]

/-- The endpoints of a step from the interior lie in the same translate
of the fundamental square. -/
theorem representatives_of_adjacent_inside {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) {x y : Lattice} (hxy : Adjacent x y) (hx : D.Inside x) :
    let u := vertexRep L (vertexMod L x)
    let v := vertexRep L (vertexMod L y)
    x - u = y - v ∧ Adjacent u v := by
  let u := vertexRep L (vertexMod L x)
  let v := vertexRep L (vertexMod L y)
  let w := u + (y - x)
  have hd : -1 ≤ y.1 - x.1 ∧ y.1 - x.1 ≤ 1 ∧ -1 ≤ y.2 - x.2 ∧ y.2 - x.2 ≤ 1 := by
    rcases hxy with rfl | rfl | rfl | rfl <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> omega
  obtain ⟨hx₁, hx₂, hx₃, hx₄⟩ := hD (vertexMod L x) hx
  have hb₁ : 0 ≤ w.1 ∧ w.1 < (L : ℤ) := by
    simp only [w, Prod.fst_add, Prod.fst_sub]
    change 0 < u.1 at hx₁
    change u.1 < (L : ℤ) - 1 at hx₂
    omega
  have hb₂ : 0 ≤ w.2 ∧ w.2 < (L : ℤ) := by
    simp only [w, Prod.snd_add, Prod.snd_sub]
    change 0 < u.2 at hx₃
    change u.2 < (L : ℤ) - 1 at hx₄
    omega
  have hmod : vertexMod L w = vertexMod L y := by
    dsimp [w, u]
    rw [vertexMod_add, vertexMod_vertexRep, vertexMod_sub]
    abel
  have hrep : vertexRep L (vertexMod L w) = w := by
    apply Prod.ext
    · change (((w.1 : ZMod L).val : ℤ)) = w.1
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hb₁.1 hb₁.2]
    · change (((w.2 : ZMod L).val : ℤ)) = w.2
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hb₂.1 hb₂.2]
  have hv : v = u + (y - x) := by
    change vertexRep L (vertexMod L y) = w
    rwa [hmod] at hrep
  change x - u = y - v ∧ Adjacent u v
  constructor
  · rw [hv]
    abel
  · rcases hxy with h | h | h | h
    · exact Or.inl (by rw [hv, h]; abel)
    · exact Or.inr (Or.inl (by rw [hv, h]; abel))
    · exact Or.inr (Or.inr (Or.inl (by rw [hv, h]; abel)))
    · exact Or.inr (Or.inr (Or.inr (by rw [hv, h]; abel)))

omit [NeZero L] in
private theorem gaugeHeight_add_period (a : E8Environment L × Bool) (x z : Lattice)
    (hz : vertexMod L z = 0) :
    gaugeHeight a (x + z) = gaugeHeight a x + normalizedHeight (periodicLift a.1.1) z := by
  have ht := periodicLift_translate L a.1.1 z
  rw [hz, zero_vadd] at ht
  have hh := congrFun (normalizedHeight_translate (periodicLift a.1.1) z) x
  rw [← ht] at hh
  dsimp only [gaugeHeight]
  omega

private theorem gaugeHeight_sub_eq_of_adjacent_inside {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) (a : E8Environment L × Bool)
    {x y : Lattice} (hxy : Adjacent x y) (hx : D.Inside x) :
    gaugeHeight a y - gaugeHeight a x =
      gaugeHeight a (vertexRep L (vertexMod L y)) - gaugeHeight a (vertexRep L (vertexMod L x)) := by
  let u := vertexRep L (vertexMod L x)
  let v := vertexRep L (vertexMod L y)
  let z := x - u
  have h := (representatives_of_adjacent_inside hD hxy hx).1
  change z = y - v at h
  have hz : vertexMod L z = 0 := by simp [z, u]
  have hx' : u + z = x := by dsimp only [z]; abel
  have hy' : v + z = y := by rw [h]; abel
  have hu := gaugeHeight_add_period a u z hz
  have hv := gaugeHeight_add_period a v z hz
  rw [hx'] at hu
  rw [hy'] at hv
  change gaugeHeight a y - gaugeHeight a x = gaugeHeight a v - gaugeHeight a u
  omega

/-- Insert the interior of `b` into `a` by a periodic height correction. -/
noncomputable def windowSpliceHeight (D : PolarDomain L) (a b : E8Environment L × Bool)
    (x : Lattice) : ℤ := by
  classical
  let v := vertexRep L (vertexMod L x)
  exact gaugeHeight a x + if D.Inside x then
    (gaugeHeight b v - gaugeHeight a v) +
      (windowLevel D (gaugeHeight a) - windowLevel D (gaugeHeight b)) else 0

omit [NeZero L] in
theorem windowSpliceHeight_outside (D : PolarDomain L) (a b : E8Environment L × Bool)
    {x : Lattice} (hx : ¬ D.Inside x) : windowSpliceHeight D a b x = gaugeHeight a x := by
  classical
  simp [windowSpliceHeight, hx]

theorem windowSpliceHeight_inside_rep (D : PolarDomain L) (a b : E8Environment L × Bool)
    {v : Vertex L} (hv : v ∈ D.interior) :
    windowSpliceHeight D a b (vertexRep L v) =
      gaugeHeight b (vertexRep L v) + (windowLevel D (gaugeHeight a) - windowLevel D (gaugeHeight b)) := by
  classical
  have hi : D.Inside (vertexRep L v) := by simpa only [PolarDomain.Inside, vertexMod_vertexRep] using hv
  simp only [windowSpliceHeight, if_pos hi, vertexMod_vertexRep]
  abel

theorem gaugeHeight_eq_of_outside_adjacent_inside {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) (a : E8Environment L × Bool)
    (ha : E8HomogeneousBoundary D (gaugeHeight a)) {x y z : Lattice}
    (hxy : Adjacent x y) (hxz : Adjacent x z) (hx : D.Inside x)
    (hy : ¬ D.Inside y) (hz : ¬ D.Inside z) :
    gaugeHeight a y = gaugeHeight a z := by
  have h₁ := gaugeHeight_sub_eq_of_adjacent_inside hD a hxy hx
  have h₂ := gaugeHeight_sub_eq_of_adjacent_inside hD a hxz hx
  rw [ha.level_eq _ (D.adjacent_boundary _ _ hxy hx hy)] at h₁
  rw [ha.level_eq _ (D.adjacent_boundary _ _ hxz hx hz)] at h₂
  omega

theorem windowSpliceHeight_sub_of_adjacent_inside {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a b : E8Environment L × Bool) (ha : E8HomogeneousBoundary D (gaugeHeight a))
    (hb : E8HomogeneousBoundary D (gaugeHeight b)) {x y : Lattice}
    (hxy : Adjacent x y) (hx : D.Inside x) :
    windowSpliceHeight D a b y - windowSpliceHeight D a b x = gaugeHeight b y - gaugeHeight b x := by
  classical
  have h₁ := gaugeHeight_sub_eq_of_adjacent_inside hD a hxy hx
  have h₂ := gaugeHeight_sub_eq_of_adjacent_inside hD b hxy hx
  by_cases hy : D.Inside y
  · simp only [windowSpliceHeight, if_pos hx, if_pos hy]
    omega
  · have hm := D.adjacent_boundary _ _ hxy hx hy
    rw [ha.level_eq _ hm] at h₁
    rw [hb.level_eq _ hm] at h₂
    simp only [windowSpliceHeight, if_pos hx, if_neg hy, add_zero]
    omega

theorem oneLipschitz_windowSpliceHeight {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a b : E8Environment L × Bool) (ha : E8HomogeneousBoundary D (gaugeHeight a))
    (hb : E8HomogeneousBoundary D (gaugeHeight b)) : OneLipschitz (windowSpliceHeight D a b) := by
  classical
  intro x y hxy
  by_cases hx : D.Inside x
  · rw [abs_sub_comm, windowSpliceHeight_sub_of_adjacent_inside hD a b ha hb hxy hx]
    exact gaugeHeight_oneLipschitz b y x (adjacent_symm hxy)
  · by_cases hy : D.Inside y
    · rw [windowSpliceHeight_sub_of_adjacent_inside hD a b ha hb (adjacent_symm hxy) hy]
      exact gaugeHeight_oneLipschitz b x y hxy
    · rw [windowSpliceHeight_outside D a b hx, windowSpliceHeight_outside D a b hy]
      exact gaugeHeight_oneLipschitz a x y hxy

omit [NeZero L] in
/-- The full integer gain of every torus period is preserved. -/
theorem windowSpliceHeight_period_gain (D : PolarDomain L) (a b : E8Environment L × Bool)
    {x y : Lattice} (hxy : vertexMod L x = vertexMod L y) :
    windowSpliceHeight D a b y - windowSpliceHeight D a b x = gaugeHeight a y - gaugeHeight a x := by
  classical
  simp only [windowSpliceHeight, PolarDomain.Inside, hxy]
  abel

private theorem exists_windowSplice {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a b : E8Environment L × Bool) (ha : E8HomogeneousBoundary D (gaugeHeight a))
    (hb : E8HomogeneousBoundary D (gaugeHeight b)) :
    ∃ e : E8Environment L × Bool, gaugeHeight e = windowSpliceHeight D a b := by
  apply exists_gaugeHeight_eq_of_e8_lift _ (oneLipschitz_windowSpliceHeight hD a b ha hb)
  · rw [windowSpliceHeight_outside D a b D.origin_outside]
    cases h : a.2 <;> simp [gaugeHeight, h]
  · intro x y hxy
    rw [windowSpliceHeight_period_gain D a b hxy]
    simpa only [gaugeHeight, add_sub_add_right_eq_sub] using
      (hasEightPeriodGains_iff_same_residue a.1.1).mp a.1.2 x y hxy

/-- The actual torus arrow field and gauge of the inserted height. -/
noncomputable def windowSplice {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a b : E8Environment L × Bool) (ha : E8HomogeneousBoundary D (gaugeHeight a))
    (hb : E8HomogeneousBoundary D (gaugeHeight b)) : E8Environment L × Bool :=
  (exists_windowSplice hD a b ha hb).choose

theorem gaugeHeight_windowSplice {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a b : E8Environment L × Bool) (ha : E8HomogeneousBoundary D (gaugeHeight a))
    (hb : E8HomogeneousBoundary D (gaugeHeight b)) :
    gaugeHeight (windowSplice hD a b ha hb) = windowSpliceHeight D a b :=
  (exists_windowSplice hD a b ha hb).choose_spec

theorem zeroWinding_windowSplice_iff {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a b : E8Environment L × Bool) (ha : E8HomogeneousBoundary D (gaugeHeight a))
    (hb : E8HomogeneousBoundary D (gaugeHeight b)) :
    ZeroWinding (windowSplice hD a b ha hb).1.1 ↔ ZeroWinding a.1.1 := by
  let e := windowSplice hD a b ha hb
  have gain (z : Lattice) (hz : vertexMod L z = vertexMod L 0) :
      normalizedHeight (periodicLift e.1.1) z = normalizedHeight (periodicLift a.1.1) z := by
    have h : gaugeHeight e z - gaugeHeight e 0 = gaugeHeight a z - gaugeHeight a 0 := by
      rw [gaugeHeight_windowSplice hD a b ha hb]
      exact windowSpliceHeight_period_gain D a b hz.symm
    simpa only [gaugeHeight, add_sub_add_right_eq_sub, normalizedHeight_zero, sub_zero] using h
  rw [zeroWinding_iff_periodicHeight, zeroWinding_iff_periodicHeight,
    gain (0, (L : ℤ)) (by simp [vertexMod]), gain ((L : ℤ), 0) (by simp [vertexMod])]

end SquareIce.TorusLimit.DKKLMAuxiliary
