/-
Finite six-vertex winding-sector dictionary.

The row-count and restricted partition-function definitions mirror
PottsDiscontinuity-lean's SixVertex/Defs.lean at commit
435fb57856860eda7a65c8fec9e5fb29eff2b46b (Apache-2.0).  The bridge to the
native ZMod torus and the finite winding-sector equivalences are proved here
under Lean 4.33.1.  No infinite-volume or balanced-torus limit is asserted.
-/
import SquareIce.SixVertex.WeightedBridge
import SquareIce.TorusLimit.WindingSectorCardinalities

namespace SquareIce.Environment.Torus.SixVertexWindingDictionary

open Finset
open scoped BigOperators
open SquareIce.TorusLimit
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexWeightedBridge

/-- The public finite cyclic-index equivalence, in the direction used by the
upstream `Fin n` model and the native `ZMod n` model. -/
def finZModEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n :=
  (ZMod.finEquiv n).toEquiv

/-- The zero index on a nonempty finite cycle. -/
def finZero (n : ℕ) [NeZero n] : Fin n :=
  ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩

@[simp] lemma finZModEquiv_finZero (n : ℕ) [NeZero n] :
    finZModEquiv n (finZero n) = 0 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- The existing positive-square configuration equivalence, packaged for every
nonzero size rather than only for a syntactic successor. -/
def configurationEquivOfNeZero (n : ℕ) [NeZero n] :
    Configuration n ≃ ArrowConfig n n := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact SixVertexBridge.configurationEquiv n

/-- Read a `Fin n` Boolean arrow field as a native `ZMod n` configuration. -/
def ofArrowConfigOfNeZero {n : ℕ} [NeZero n] (ω : ArrowConfig n n) :
    Configuration n := (configurationEquivOfNeZero n).symm ω

@[simp] lemma ofArrowConfigOfNeZero_arrow_vert {n : ℕ} [NeZero n]
    (ω : ArrowConfig n n) (i j : Fin n) :
    (ofArrowConfigOfNeZero ω).arrow
      (finZModEquiv n i, finZModEquiv n j) 1 =
        Arrow.equivBool.symm (ω.vert (i, j)) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- The native ice predicate is exactly the incoming-degree-two predicate for
the all-positive-size arrow dictionary. -/
theorem iceConfiguration_ofArrowConfigOfNeZero_iff {n : ℕ} [NeZero n]
    (ω : ArrowConfig n n) :
    IceConfiguration (ofArrowConfigOfNeZero ω) ↔ ω.IceRule := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact SixVertexBridge.iceConfiguration_iff ω

/-- Native ice environments are equivalent to upstream-style ice arrow fields
at every nonzero torus size. -/
def iceEnvironmentEquivOfNeZero (n : ℕ) [NeZero n] :
    IceEnvironment n ≃ {ω : ArrowConfig n n // ω.IceRule} := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact SixVertexBridge.iceEnvironmentEquiv n

@[simp] lemma iceEnvironmentEquivOfNeZero_symm_configuration {n : ℕ} [NeZero n]
    (ω : {ω : ArrowConfig n n // ω.IceRule}) :
    ((iceEnvironmentEquivOfNeZero n).symm ω).1 = ofArrowConfigOfNeZero ω.1 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- The number of up arrows on the vertical edges leaving row `j`. -/
def _root_.SquareIce.Environment.Torus.SixVertexBridge.ArrowConfig.rowUp
    {N M : ℕ} (ω : ArrowConfig N M) (j : Fin M) : ℕ :=
  (univ.filter fun i : Fin N => ω.vert (i, j) = true).card

/-- The source's `|ω|`: the up-arrow count in row zero, with zero as the
empty-height convention. -/
def _root_.SquareIce.Environment.Torus.SixVertexBridge.ArrowConfig.absUp
    {N M : ℕ} (ω : ArrowConfig N M) : ℕ :=
  if h : 0 < M then ω.rowUp ⟨0, h⟩ else 0

/-- The restricted finite-torus partition function with `absUp = k`. -/
def Z6Vn (c : ℝ) (N M k : ℕ) : ℝ :=
  ∑ ω : ArrowConfig N M with ω.absUp = k, w6V1 c ω

/-- Ice configurations in the vertical half-filling sector. -/
def VerticalHalfIceEnvironment (n : ℕ) :=
  {ω : ArrowConfig n n // ω.IceRule ∧ ω.absUp = n / 2}

noncomputable instance verticalHalfIceEnvironmentFintype (n : ℕ) :
    Fintype (VerticalHalfIceEnvironment n) := by
  classical
  exact Subtype.fintype _

lemma absUp_square_eq_rowUp_finZero {n : ℕ} [NeZero n]
    (ω : ArrowConfig n n) : ω.absUp = ω.rowUp (finZero n) := by
  simp [ArrowConfig.absUp, ArrowConfig.rowUp, finZero,
    Nat.pos_of_ne_zero (NeZero.ne n)]
  rfl

private lemma sum_arrowIntValue_bool {ι : Type} (s : Finset ι) (f : ι → Bool) :
    (∑ x ∈ s, arrowIntValue (Arrow.equivBool.symm (f x))) =
      2 * ((s.filter fun x => f x = true).card : ℤ) - s.card := by
  have h (x : ι) : arrowIntValue (Arrow.equivBool.symm (f x)) =
      2 * (if f x = true then (1 : ℤ) else 0) - 1 := by
    cases f x <;> simp [Arrow.equivBool, arrowIntValue]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Finset.sum_boole]

/-- A Boolean row's signed arrow sum is twice its up-count minus its length. -/
theorem signedSum_rowUp {N M : ℕ} (ω : ArrowConfig N M) (j : Fin M) :
    (∑ i : Fin N, arrowIntValue (Arrow.equivBool.symm (ω.vert (i, j)))) =
      2 * (ω.rowUp j : ℤ) - N := by
  simpa [ArrowConfig.rowUp] using
    (sum_arrowIntValue_bool (univ : Finset (Fin N)) (fun i => ω.vert (i, j)))

/-- The base-row signed vertical sum of the native configuration is given by
exactly the same up-arrow count. -/
theorem zeroRow_signedSum_ofArrowConfigOfNeZero {n : ℕ} [NeZero n]
    (ω : ArrowConfig n n) :
    (∑ a : ZMod n, arrowIntValue
      ((ofArrowConfigOfNeZero ω).arrow (a, 0) 1)) =
        2 * (ω.rowUp (finZero n) : ℤ) - n := by
  let F : ZMod n → ℤ := fun a =>
    arrowIntValue ((ofArrowConfigOfNeZero ω).arrow (a, 0) 1)
  calc
    (∑ a : ZMod n, F a) = ∑ i : Fin n, F (finZModEquiv n i) :=
      (Equiv.sum_comp (finZModEquiv n) F).symm
    _ = ∑ i : Fin n, arrowIntValue
        ((ofArrowConfigOfNeZero ω).arrow
          (finZModEquiv n i, finZModEquiv n (finZero n)) 1) := by
      simp only [F, finZModEquiv_finZero]
    _ = ∑ i : Fin n, arrowIntValue
        (Arrow.equivBool.symm (ω.vert (i, finZero n))) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg arrowIntValue
        (ofArrowConfigOfNeZero_arrow_vert ω i (finZero n))
    _ = 2 * (ω.rowUp (finZero n) : ℤ) - n := signedSum_rowUp ω (finZero n)

/-- On an even nonzero torus, vertical half-filling of an ice arrow field is
exactly the native additional zero-horizontal-winding constraint. -/
theorem zeroHorizontalWinding_iff_absUp_half {n : ℕ} [NeZero n]
    (hn : Even n) (ω : {ω : ArrowConfig n n // ω.IceRule}) :
    ZeroHorizontalWinding ((iceEnvironmentEquivOfNeZero n).symm ω) ↔
      ω.1.absUp = n / 2 := by
  have hbase : (∑ a : ZMod n, arrowIntValue
      (((iceEnvironmentEquivOfNeZero n).symm ω).1.arrow (a, 0) 1)) =
        2 * (ω.1.rowUp (finZero n) : ℤ) - n := by
    rw [iceEnvironmentEquivOfNeZero_symm_configuration]
    exact zeroRow_signedSum_ofArrowConfigOfNeZero ω.1
  rw [zeroHorizontalWinding_iff_base, hbase, absUp_square_eq_rowUp_finZero]
  obtain ⟨k, rfl⟩ := hn
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  constructor <;> intro h
  · have hk : (ω.1.rowUp (finZero (k + k)) : ℤ) = k := by
      push_cast at h ⊢
      linarith
    exact_mod_cast hk
  · have hk : (ω.1.rowUp (finZero (k + k)) : ℤ) = k := by exact_mod_cast h
    push_cast at hk ⊢
    linarith

/-- The actual native horizontal-zero-winding ice environments are equivalent
to upstream-style ice configurations with `n / 2` up arrows per row. -/
def horizontalZeroWindingEquivVerticalHalf (n : ℕ) [NeZero n] (hn : Even n) :
    HorizontalZeroWindingEnvironment n ≃ VerticalHalfIceEnvironment n :=
  (Equiv.subtypeEquiv (iceEnvironmentEquivOfNeZero n)
    (fun ω => by
      simpa only [Equiv.symm_apply_apply] using
        zeroHorizontalWinding_iff_absUp_half hn
          (iceEnvironmentEquivOfNeZero n ω))).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun ω : ArrowConfig n n => ω.IceRule) (fun ω => ω.absUp = n / 2))

/-- The all-`NeZero n` specialization of the existing unit-partition count. -/
theorem card_iceEnvironmentOfNeZero (n : ℕ) [NeZero n] :
    Fintype.card (IceEnvironment n) =
      Fintype.card {ω : ArrowConfig n n // ω.IceRule} :=
  Fintype.card_congr (iceEnvironmentEquivOfNeZero n)

/-- At unit parameters the unrestricted partition function counts the actual
native ice state space, for every nonzero size. -/
theorem Z6V1_unit_eq_card_iceEnvironment (n : ℕ) [NeZero n] :
    Z6V1 1 n n = (Fintype.card (IceEnvironment n) : ℝ) := by
  rw [card_iceEnvironmentOfNeZero]
  exact Z6V_one_eq_card_ice n n

/-- The unit-weight half-row sector is exactly the cardinality of the native
horizontal-zero-winding sector on every even nonzero torus. -/
theorem Z6Vn_unit_half_eq_card_horizontalZeroWinding (n : ℕ) [NeZero n]
    (hn : Even n) :
    Z6Vn 1 n n (n / 2) =
      (Fintype.card (HorizontalZeroWindingEnvironment n) : ℝ) := by
  classical
  rw [Fintype.card_congr (horizontalZeroWindingEquivVerticalHalf n hn)]
  unfold Z6Vn
  simp only [w6V1, w6V_one_eq_indicator]
  rw [← Finset.sum_filter]
  have hfilter :
      (univ.filter fun ω : ArrowConfig n n => ω.absUp = n / 2).filter
        (fun ω => ω.IceRule) =
      univ.filter (fun ω : ArrowConfig n n => ω.IceRule ∧ ω.absUp = n / 2) := by
    ext ω
    simp [and_comm]
  rw [hfilter]
  rw [Finset.sum_subtype
    (p := fun ω : ArrowConfig n n => ω.IceRule ∧ ω.absUp = n / 2)
    (F := verticalHalfIceEnvironmentFintype n)
    (univ.filter (fun ω : ArrowConfig n n => ω.IceRule ∧ ω.absUp = n / 2))
    (by simp) (fun _ => (1 : ℝ))]
  simp [VerticalHalfIceEnvironment]
  exact Finset.card_univ

/-- The separate transposed dictionary identifies the two finite sector
cardinalities; it does not turn vertical half-filling into balancedness. -/
theorem Z6Vn_unit_half_eq_card_balanced (n : ℕ) [NeZero n] (hn : Even n) :
    Z6Vn 1 n n (n / 2) = (Fintype.card (BalancedEnvironment n) : ℝ) := by
  rw [Z6Vn_unit_half_eq_card_horizontalZeroWinding n hn,
    card_horizontalZeroWindingEnvironment]

end SquareIce.Environment.Torus.SixVertexWindingDictionary
