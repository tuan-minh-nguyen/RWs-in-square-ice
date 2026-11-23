import SquareIce.TorusLimit.FiniteExpectation
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Exact planar/torus dictionary for zero-winding square-ice heights

This module supplies the deterministic representative check needed before
DCHLRR's finite-torus height estimate can be applied to the finite-volume
moments constructed in `SquareIce.TorusLimit`.

The shortest torus distance uses `ZMod.valMinAbs`.  In particular, no global
identification of a modular coordinate with its nonnegative representative is
asserted.  Exact planar/torus distance agreement is proved only eventually for
a fixed planar pair.  The logarithmic second-moment estimate itself is an
external probability input and is not proved here.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- The canonical nonnegative planar representative of a torus vertex. -/
def vertexRep (n : ℕ) (u : Vertex n) : Lattice :=
  ((u.1.val : ℤ), (u.2.val : ℤ))

@[simp] lemma vertexMod_vertexRep (n : ℕ) [NeZero n] (u : Vertex n) :
    vertexMod n (vertexRep n u) = u := by
  apply Prod.ext <;> simp [vertexMod, vertexRep]

/-- A height on torus vertices, normalized at the canonical representative of
zero.  On the zero-winding sector this is independent of representatives; see
`torusHeight_vertexMod`. -/
def torusHeight (n : ℕ) (ω : IceEnvironment n) (u : Vertex n) : ℤ :=
  normalizedHeight (periodicLift ω) (vertexRep n u)

/-- Squared difference of the descended torus heights. -/
def torusHeightSecondFunction (n : ℕ) (ω : IceEnvironment n)
    (u v : Vertex n) : ℝ :=
  ((torusHeight n ω u - torusHeight n ω v : ℤ) : ℝ) ^ 2

/-- The shortest one-dimensional displacement on a cyclic coordinate. -/
def cyclicDistance (n : ℕ) (a b : ZMod n) : ℕ :=
  (a - b).valMinAbs.natAbs

/-- The shortest `L¹` distance on the square torus, as used in DCHLRR's
Theorem 1.1. -/
def torusL1Distance (n : ℕ) (u v : Vertex n) : ℕ :=
  cyclicDistance n u.1 v.1 + cyclicDistance n u.2 v.2

/-- The signed shortest representative of an integer residue is the integer
itself throughout the exact interval `(-n/2,n/2]`. -/
lemma valMinAbs_intCast_of_mem {n : ℕ} [NeZero n] {d : ℤ}
    (hd : d * 2 ∈ Set.Ioc (-(n : ℤ)) (n : ℤ)) :
    (d : ZMod n).valMinAbs = d :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, hd⟩

/-- Exact planar/torus distance agreement under explicit component shortness
hypotheses. -/
lemma torusL1Distance_vertexMod_of_mem (n : ℕ) [NeZero n] (x y : Lattice)
    (h₁ : (x.1 - y.1) * 2 ∈ Set.Ioc (-(n : ℤ)) (n : ℤ))
    (h₂ : (x.2 - y.2) * 2 ∈ Set.Ioc (-(n : ℤ)) (n : ℤ)) :
    torusL1Distance n (vertexMod n x) (vertexMod n y) = l1Distance x y := by
  simp only [torusL1Distance, cyclicDistance, vertexMod, l1Distance,
    ← Int.cast_sub]
  rw [valMinAbs_intCast_of_mem h₁, valMinAbs_intCast_of_mem h₂]

/-- A uniform, elementary bound large enough to make both planar displacement
components shortest representatives. -/
lemma torusL1Distance_vertexMod_of_two_mul_lt (n : ℕ) [NeZero n]
    (x y : Lattice) (hn : 2 * l1Distance x y < n) :
    torusL1Distance n (vertexMod n x) (vertexMod n y) = l1Distance x y := by
  apply torusL1Distance_vertexMod_of_mem
  · rw [Set.mem_Ioc]
    rcases Int.natAbs_eq (x.1 - y.1) with h | h <;>
      simp only [l1Distance] at hn <;> omega
  · rw [Set.mem_Ioc]
    rcases Int.natAbs_eq (x.2 - y.2) with h | h <;>
      simp only [l1Distance] at hn <;> omega

/-- For every fixed planar pair, the torus `L¹` distance along the positive
even torus sequence is eventually exactly the planar `L¹` distance. -/
theorem torusL1Distance_vertexMod_eventually (x y : Lattice) :
    ∀ᶠ k in atTop,
      torusL1Distance (2 * (k + 1)) (vertexMod (2 * (k + 1)) x)
        (vertexMod (2 * (k + 1)) y) = l1Distance x y := by
  filter_upwards [eventually_ge_atTop (l1Distance x y)] with k hk
  apply torusL1Distance_vertexMod_of_two_mul_lt
  omega

/-- The periodic lift is unchanged by a horizontal torus period. -/
lemma translate_horizontal_period {n : ℕ} [NeZero n] (ω : IceEnvironment n) :
    translate ((n : ℤ), 0) (periodicLift ω) = periodicLift ω := by
  rw [← periodicLift_translate]
  have hz : vertexMod n ((n : ℤ), 0) = 0 := by simp [vertexMod]
  rw [hz, zero_vadd]

/-- The periodic lift is unchanged by a vertical torus period. -/
lemma translate_vertical_period {n : ℕ} [NeZero n] (ω : IceEnvironment n) :
    translate (0, (n : ℤ)) (periodicLift ω) = periodicLift ω := by
  rw [← periodicLift_translate]
  have hz : vertexMod n (0, (n : ℤ)) = 0 := by simp [vertexMod]
  rw [hz, zero_vadd]

/-- In the zero-winding sector, the normalized height is invariant under one
horizontal period, not merely under the underlying arrow field. -/
theorem zeroWinding_height_horizontal_period {n : ℕ} [NeZero n]
    (ω : IceEnvironment n) (hω : ZeroWinding ω) (x : Lattice) :
    normalizedHeight (periodicLift ω) (x + ((n : ℤ), 0)) =
      normalizedHeight (periodicLift ω) x := by
  have ht := congrFun (normalizedHeight_translate (periodicLift ω) ((n : ℤ), 0)) x
  rw [translate_horizontal_period, (zeroWinding_periodicHeight ω hω).2,
    sub_zero] at ht
  exact ht.symm

/-- Vertical-period invariance of the normalized height on zero winding. -/
theorem zeroWinding_height_vertical_period {n : ℕ} [NeZero n]
    (ω : IceEnvironment n) (hω : ZeroWinding ω) (x : Lattice) :
    normalizedHeight (periodicLift ω) (x + (0, (n : ℤ))) =
      normalizedHeight (periodicLift ω) x := by
  have ht := congrFun (normalizedHeight_translate (periodicLift ω) (0, (n : ℤ))) x
  rw [translate_vertical_period, (zeroWinding_periodicHeight ω hω).1,
    sub_zero] at ht
  exact ht.symm

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Iterating a period over an arbitrary integer multiple. -/
lemma eval_add_zsmul_period {H : Lattice → ℤ} {z : Lattice}
    (hz : ∀ w, H (w + z) = H w) (x : Lattice) (k : ℤ) :
    H (x + k • z) = H x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [add_zsmul, one_zsmul, ← add_assoc, hz, ih]
  | pred k ih =>
      have he : x + (-(k : ℤ) - 1) • z + z = x + (-(k : ℤ)) • z := by
        rw [sub_zsmul, one_zsmul]
        abel
      calc
        H (x + (-(k : ℤ) - 1) • z) = H (x + (-(k : ℤ) - 1) • z + z) :=
          (hz _).symm
        _ = H (x + (-(k : ℤ)) • z) := congrArg H he
        _ = H x := ih

lemma zeroWinding_height_horizontal_zsmul {n : ℕ} [NeZero n]
    (ω : IceEnvironment n) (hω : ZeroWinding ω) (x : Lattice) (k : ℤ) :
    normalizedHeight (periodicLift ω) (x + k • ((n : ℤ), 0)) =
      normalizedHeight (periodicLift ω) x :=
  eval_add_zsmul_period (zeroWinding_height_horizontal_period ω hω) x k

lemma zeroWinding_height_vertical_zsmul {n : ℕ} [NeZero n]
    (ω : IceEnvironment n) (hω : ZeroWinding ω) (x : Lattice) (k : ℤ) :
    normalizedHeight (periodicLift ω) (x + k • (0, (n : ℤ))) =
      normalizedHeight (periodicLift ω) x :=
  eval_add_zsmul_period (zeroWinding_height_vertical_period ω hω) x k

/-- Every planar point is its canonical modular representative plus one
horizontal and one vertical integer period multiple. -/
lemma eq_vertexRep_vertexMod_add_periods (n : ℕ) [NeZero n] (x : Lattice) :
    x = vertexRep n (vertexMod n x) +
      (x.1 / (n : ℤ)) • ((n : ℤ), 0) +
      (x.2 / (n : ℤ)) • (0, (n : ℤ)) := by
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero,
      vertexRep, vertexMod]
    rw [ZMod.val_intCast, mul_comm]
    exact (Int.emod_add_mul_ediv x.1 (n : ℤ)).symm
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero,
      vertexRep, vertexMod]
    rw [ZMod.val_intCast, mul_comm]
    exact (Int.emod_add_mul_ediv x.2 (n : ℤ)).symm

/-- On zero winding, every planar representative of a torus vertex has the
same normalized height as the canonical representative. -/
theorem zeroWinding_normalizedHeight_vertexRep {n : ℕ} [NeZero n]
    (ω : IceEnvironment n) (hω : ZeroWinding ω) (x : Lattice) :
    normalizedHeight (periodicLift ω) x =
      normalizedHeight (periodicLift ω) (vertexRep n (vertexMod n x)) := by
  calc
    normalizedHeight (periodicLift ω) x =
        normalizedHeight (periodicLift ω)
          (vertexRep n (vertexMod n x) +
            (x.1 / (n : ℤ)) • ((n : ℤ), 0) +
            (x.2 / (n : ℤ)) • (0, (n : ℤ))) :=
      congrArg (normalizedHeight (periodicLift ω))
        (eq_vertexRep_vertexMod_add_periods n x)
    _ = normalizedHeight (periodicLift ω)
          (vertexRep n (vertexMod n x) +
            (x.1 / (n : ℤ)) • ((n : ℤ), 0)) :=
      zeroWinding_height_vertical_zsmul ω hω _ _
    _ = normalizedHeight (periodicLift ω) (vertexRep n (vertexMod n x)) :=
      zeroWinding_height_horizontal_zsmul ω hω _ _

/-- The descended torus height evaluated at a modular planar point is exactly
the original normalized full-plane height. -/
theorem torusHeight_vertexMod {n : ℕ} [NeZero n]
    (ω : IceEnvironment n) (hω : ZeroWinding ω) (x : Lattice) :
    torusHeight n ω (vertexMod n x) = normalizedHeight (periodicLift ω) x := by
  exact (zeroWinding_normalizedHeight_vertexRep ω hω x).symm

@[simp] theorem torusHeight_zero (n : ℕ) [NeZero n] (ω : IceEnvironment n) :
    torusHeight n ω 0 = 0 := by
  change normalizedHeight (periodicLift ω)
    (((0 : ZMod n).val : ℤ), ((0 : ZMod n).val : ℤ)) = 0
  simp only [ZMod.val_zero, Nat.cast_zero]
  exact normalizedHeight_zero _

/-- Pointwise identification of the existing full-plane local observable with
the descended finite-torus observable. -/
theorem heightSecondFunction_periodicLift_eq_torus {n : ℕ} [NeZero n]
    (ω : IceEnvironment n) (hω : ZeroWinding ω) (x y : Lattice) :
    heightSecondFunction x y (periodicLift ω) =
      torusHeightSecondFunction n ω (vertexMod n x) (vertexMod n y) := by
  simp only [heightSecondFunction, heightDifferenceFunction,
    torusHeightSecondFunction, torusHeight_vertexMod ω hω, Int.cast_sub]

/-- The finite uniform average of the descended torus height second moment. -/
noncomputable def torusHeightSecondAverage (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (u v : Vertex n) : ℝ :=
  (∑ ω : ZeroWindingEnvironment n, torusHeightSecondFunction n ω.1 u v) /
    Fintype.card (ZeroWindingEnvironment n)

/-- Exact dictionary between the integrated zero-winding moment and the
finite torus-height average to which DCHLRR applies. -/
theorem zeroWindingHeightSecondMoment_eq_torusHeightSecondAverage
    (k : ℕ) (x y : Lattice) :
    zeroWindingHeightSecondMoment k x y =
      torusHeightSecondAverage (2 * (k + 1))
        (vertexMod (2 * (k + 1)) x) (vertexMod (2 * (k + 1)) y) := by
  rw [zeroWindingHeightSecondMoment_eq_average]
  unfold torusHeightSecondAverage
  apply congrArg (fun s : ℝ => s /
    (Fintype.card (ZeroWindingEnvironment (2 * (k + 1))) : ℝ))
  apply Finset.sum_congr rfl
  intro ω _
  exact heightSecondFunction_periodicLift_eq_torus ω.1 ω.2 x y

@[simp] lemma cyclicDistance_self (n : ℕ) (a : ZMod n) :
    cyclicDistance n a a = 0 := by
  simp [cyclicDistance]

lemma cyclicDistance_comm (n : ℕ) (a b : ZMod n) :
    cyclicDistance n a b = cyclicDistance n b a := by
  unfold cyclicDistance
  rw [show b - a = -(a - b) by abel, ZMod.natAbs_valMinAbs_neg]

@[simp] lemma torusL1Distance_self (n : ℕ) (u : Vertex n) :
    torusL1Distance n u u = 0 := by
  simp [torusL1Distance]

lemma torusL1Distance_comm (n : ℕ) (u v : Vertex n) :
    torusL1Distance n u v = torusL1Distance n v u := by
  simp only [torusL1Distance, cyclicDistance_comm n u.1 v.1,
    cyclicDistance_comm n u.2 v.2]

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Along a discrete line, unit increments imply the exact natural-distance
Lipschitz bound for every integer displacement. -/
lemma abs_eval_add_zsmul_sub_le {H : Lattice → ℤ} {z : Lattice}
    (hpos : ∀ w, |H (w + z) - H w| ≤ 1)
    (hneg : ∀ w, |H (w - z) - H w| ≤ 1) (x : Lattice) (k : ℤ) :
    |H (x + k • z) - H x| ≤ (k.natAbs : ℤ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [add_zsmul, one_zsmul, ← add_assoc]
      calc
        |H (x + (k : ℤ) • z + z) - H x| =
            |(H (x + (k : ℤ) • z + z) - H (x + (k : ℤ) • z)) +
              (H (x + (k : ℤ) • z) - H x)| := by congr 1; ring
        _ ≤ |H (x + (k : ℤ) • z + z) - H (x + (k : ℤ) • z)| +
              |H (x + (k : ℤ) • z) - H x| := abs_add_le _ _
        _ ≤ 1 + ((k : ℤ).natAbs : ℤ) := add_le_add (hpos _) ih
        _ = (((k + 1 : ℕ) : ℤ).natAbs : ℤ) := by
          rcases Int.natAbs_eq (((k + 1 : ℕ) : ℤ)) with h | h <;> omega
  | pred k ih =>
      rw [sub_zsmul, one_zsmul, ← add_assoc, ← sub_eq_add_neg]
      calc
        |H (x + (-(k : ℤ)) • z - z) - H x| =
            |(H (x + (-(k : ℤ)) • z - z) - H (x + (-(k : ℤ)) • z)) +
              (H (x + (-(k : ℤ)) • z) - H x)| := by congr 1; ring
        _ ≤ |H (x + (-(k : ℤ)) • z - z) - H (x + (-(k : ℤ)) • z)| +
              |H (x + (-(k : ℤ)) • z) - H x| := abs_add_le _ _
        _ ≤ 1 + ((-(k : ℤ)).natAbs : ℤ) := add_le_add (hneg _) ih
        _ = ((-(k : ℤ) - 1).natAbs : ℤ) := by
          rcases Int.natAbs_eq (-(k : ℤ) - 1) with h | h <;> omega

lemma abs_normalizedHeight_horizontal (ω : Environment)
    (x : Lattice) (d : ℤ) :
    |normalizedHeight ω (x + d • (1, 0)) - normalizedHeight ω x| ≤
      (d.natAbs : ℤ) := by
  apply abs_eval_add_zsmul_sub_le
  · intro w
    have h := normalizedHeight_oneLipschitz ω w (w + (1, 0)) (Or.inl rfl)
    rw [abs_sub_comm] at h
    exact h.le
  · intro w
    have h := normalizedHeight_oneLipschitz ω (w - (1, 0)) w
      (Or.inl (by abel))
    exact h.le

lemma abs_normalizedHeight_vertical (ω : Environment)
    (x : Lattice) (d : ℤ) :
    |normalizedHeight ω (x + d • (0, 1)) - normalizedHeight ω x| ≤
      (d.natAbs : ℤ) := by
  apply abs_eval_add_zsmul_sub_le
  · intro w
    have h := normalizedHeight_oneLipschitz ω w (w + (0, 1))
      (Or.inr (Or.inr (Or.inl rfl)))
    rw [abs_sub_comm] at h
    exact h.le
  · intro w
    have h := normalizedHeight_oneLipschitz ω (w - (0, 1)) w
      (Or.inr (Or.inr (Or.inl (by abel))))
    exact h.le

/-- The normalized full-plane height is `1`-Lipschitz for planar `L¹`
distance. -/
theorem abs_normalizedHeight_sub_le (ω : Environment) (x y : Lattice) :
    |normalizedHeight ω x - normalizedHeight ω y| ≤ (l1Distance x y : ℤ) := by
  let z := y + (x.1 - y.1) • (1, 0)
  have hx : x = z + (x.2 - y.2) • (0, 1) := by
    apply Prod.ext <;> simp [z]
  have hv := abs_normalizedHeight_vertical ω z (x.2 - y.2)
  have hh := abs_normalizedHeight_horizontal ω y (x.1 - y.1)
  rw [← hx] at hv
  calc
    |normalizedHeight ω x - normalizedHeight ω y| =
        |(normalizedHeight ω x - normalizedHeight ω z) +
          (normalizedHeight ω z - normalizedHeight ω y)| := by congr 1; ring
    _ ≤ |normalizedHeight ω x - normalizedHeight ω z| +
          |normalizedHeight ω z - normalizedHeight ω y| := abs_add_le _ _
    _ ≤ ((x.2 - y.2).natAbs : ℤ) + ((x.1 - y.1).natAbs : ℤ) := by
      apply add_le_add hv
      simpa [z] using hh
    _ = (l1Distance x y : ℤ) := by simp [l1Distance, add_comm]

/-- The descended torus height is `1`-Lipschitz for the shortest torus `L¹`
distance.  The proof uses the signed `valMinAbs` representatives and the
zero-winding period identities. -/
theorem abs_torusHeight_sub_le {n : ℕ} [NeZero n]
    (ω : IceEnvironment n) (hω : ZeroWinding ω) (u v : Vertex n) :
    |torusHeight n ω u - torusHeight n ω v| ≤ (torusL1Distance n u v : ℤ) := by
  let d₁ := (v.1 - u.1).valMinAbs
  let d₂ := (v.2 - u.2).valMinAbs
  let x := vertexRep n u
  let w := x + (d₁, d₂)
  have hw : vertexMod n w = v := by
    apply Prod.ext
    · simp only [w, x, d₁, vertexMod, vertexRep, Prod.fst_add, Int.cast_add,
        ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_zmod_val]
      abel
    · simp only [w, x, d₂, vertexMod, vertexRep, Prod.snd_add, Int.cast_add,
        ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_zmod_val]
      abel
  have hv : torusHeight n ω v = normalizedHeight (periodicLift ω) w := by
    rw [← hw]
    exact torusHeight_vertexMod ω hω w
  rw [hv]
  change |normalizedHeight (periodicLift ω) x - normalizedHeight (periodicLift ω) w| ≤ _
  calc
    |normalizedHeight (periodicLift ω) x - normalizedHeight (periodicLift ω) w| ≤
        (l1Distance x w : ℤ) := abs_normalizedHeight_sub_le _ _ _
    _ = (torusL1Distance n u v : ℤ) := by
      rw [torusL1Distance_comm n u v]
      simp [w, l1Distance, torusL1Distance, cyclicDistance, d₁, d₂]

/-- Pointwise quadratic bound in the exact torus distance. -/
theorem torusHeightSecondFunction_le {n : ℕ} [NeZero n]
    (ω : IceEnvironment n) (hω : ZeroWinding ω) (u v : Vertex n) :
    torusHeightSecondFunction n ω u v ≤ (torusL1Distance n u v : ℝ) ^ 2 := by
  have h := abs_torusHeight_sub_le ω hω u v
  have hr : |((torusHeight n ω u - torusHeight n ω v : ℤ) : ℝ)| ≤
      (torusL1Distance n u v : ℝ) := by
    exact_mod_cast h
  have hs := pow_le_pow_left₀ (abs_nonneg
    (((torusHeight n ω u - torusHeight n ω v : ℤ) : ℝ))) hr 2
  simpa only [torusHeightSecondFunction, sq_abs] using hs

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- The uniform torus average inherits the pointwise quadratic bound.  This is
only a deterministic Lipschitz estimate, not the logarithmic DCHLRR theorem. -/
theorem torusHeightSecondAverage_le (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (u v : Vertex n) :
    torusHeightSecondAverage n u v ≤ (torusL1Distance n u v : ℝ) ^ 2 := by
  have hc : (0 : ℝ) < Fintype.card (ZeroWindingEnvironment n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ZeroWindingEnvironment n))
  rw [torusHeightSecondAverage, div_le_iff₀ hc]
  calc
    (∑ ω : ZeroWindingEnvironment n, torusHeightSecondFunction n ω.1 u v) ≤
        ∑ _ω : ZeroWindingEnvironment n, (torusL1Distance n u v : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro ω _
      exact torusHeightSecondFunction_le ω.1 ω.2 u v
    _ = (torusL1Distance n u v : ℝ) ^ 2 *
        Fintype.card (ZeroWindingEnvironment n) := by
      simp [mul_comm]

end
end SquareIce.TorusLimit
