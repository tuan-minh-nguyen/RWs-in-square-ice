/-
Finite square-torus arrow-configuration bridge.

The upstream conventions mirrored here are from PottsDiscontinuity's
SixVertex/Defs.lean at commit 435fb57856860eda7a65c8fec9e5fb29eff2b46b.
This is an independent Lean 4.33.1 proof, not an import of that project.
-/
import SquareIce.Environment.Finite
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

namespace SquareIce.Environment.Torus.SixVertexBridge

open Finset
open scoped BigOperators

/-- Cyclic successor, with the same convention as upstream `SixVertex.nxt`. -/
abbrev nxt {n : ℕ} (i : Fin n) : Fin n := finRotate n i

/-- Cyclic predecessor, with the same convention as upstream `SixVertex.prv`. -/
abbrev prv {n : ℕ} (i : Fin n) : Fin n := (finRotate n).symm i

/-- Literal rectangular Boolean-edge mirror of upstream `SixVertex.ArrowConfig`. -/
@[ext] structure ArrowConfig (N M : ℕ) where
  horiz : Fin N × Fin M → Bool
  vert : Fin N × Fin M → Bool

namespace ArrowConfig

/-- The upstream product-of-fields equivalence. -/
def equivProd (N M : ℕ) :
    ArrowConfig N M ≃ (Fin N × Fin M → Bool) × (Fin N × Fin M → Bool) where
  toFun ω := (ω.horiz, ω.vert)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (N M : ℕ) : Fintype (ArrowConfig N M) :=
  Fintype.ofEquiv _ (ArrowConfig.equivProd N M).symm

instance (N M : ℕ) : DecidableEq (ArrowConfig N M) := fun ω η =>
  decidable_of_iff (ω.horiz = η.horiz ∧ ω.vert = η.vert)
    ⟨fun h => ArrowConfig.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Incoming arrow on the edge immediately to the left. -/
def left (ω : ArrowConfig N M) (v : Fin N × Fin M) : Bool :=
  ω.horiz (prv v.1, v.2)

/-- Outgoing-right arrow (`false` means incoming from the right). -/
def right (ω : ArrowConfig N M) (v : Fin N × Fin M) : Bool := ω.horiz v

/-- Incoming arrow on the edge immediately below. -/
def below (ω : ArrowConfig N M) (v : Fin N × Fin M) : Bool :=
  ω.vert (v.1, prv v.2)

/-- Outgoing-up arrow (`false` means incoming from above). -/
def above (ω : ArrowConfig N M) (v : Fin N × Fin M) : Bool := ω.vert v

end ArrowConfig

/-- Literal mirror of upstream `SixVertex.inDegree`. -/
def inDegree (l r d u : Bool) : ℕ :=
  (if l then 1 else 0) + (if r then 0 else 1) +
    (if d then 1 else 0) + (if u then 0 else 1)

/-- Literal mirror of upstream `SixVertex.ArrowConfig.IceRule`. -/
def ArrowConfig.IceRule (ω : ArrowConfig N M) : Prop :=
  ∀ v : Fin N × Fin M,
    inDegree (ω.left v) (ω.right v) (ω.below v) (ω.above v) = 2

instance (ω : ArrowConfig N M) : Decidable ω.IceRule := by
  unfold ArrowConfig.IceRule
  infer_instance

/-- On positive square tori, `ZMod (n+1)` and `Fin (n+1)` are definitionally equal. -/
def ofArrowConfig {n : ℕ} (ω : ArrowConfig (n + 1) (n + 1)) : Configuration (n + 1) where
  arrow x i := Arrow.equivBool.symm (if i = 0 then ω.horiz x else ω.vert x)

@[simp] lemma ofArrowConfig_apply_zero {n : ℕ} (ω : ArrowConfig (n + 1) (n + 1))
    (x : Vertex (n + 1)) :
    (ofArrowConfig ω).arrow x 0 = Arrow.equivBool.symm (ω.horiz x) := rfl

@[simp] lemma ofArrowConfig_apply_one {n : ℕ} (ω : ArrowConfig (n + 1) (n + 1))
    (x : Vertex (n + 1)) :
    (ofArrowConfig ω).arrow x 1 = Arrow.equivBool.symm (ω.vert x) := rfl

/-- Read the two `Fin 2` root arrow coordinates as horizontal and vertical Booleans. -/
def toArrowConfig {n : ℕ} (ω : Configuration (n + 1)) :
    ArrowConfig (n + 1) (n + 1) where
  horiz v := Arrow.equivBool (ω.arrow v 0)
  vert v := Arrow.equivBool (ω.arrow v 1)

/-- Exact finite configuration equivalence for every positive square torus. -/
def configurationEquiv (n : ℕ) : Configuration (n + 1) ≃ ArrowConfig (n + 1) (n + 1) where
  toFun := toArrowConfig
  invFun := ofArrowConfig
  left_inv ω := by
    apply Configuration.ext
    funext x i
    fin_cases i <;> simp [toArrowConfig, ofArrowConfig]
  right_inv ω := by
    apply ArrowConfig.ext <;> funext v <;>
      simp [toArrowConfig, ofArrowConfig]

@[simp] lemma configurationEquiv_apply (n : ℕ) (ω : Configuration (n + 1)) :
    configurationEquiv n ω = toArrowConfig ω := rfl

@[simp] lemma configurationEquiv_symm_apply (n : ℕ) (ω : ArrowConfig (n + 1) (n + 1)) :
    (configurationEquiv n).symm ω = ofArrowConfig ω := rfl

@[simp] lemma sub_step_zero {n : ℕ} (v : Fin (n + 1) × Fin (n + 1)) :
    (show Vertex (n + 1) from v) - step (n + 1) 0 =
      (show Vertex (n + 1) from (prv v.1, v.2)) := by
  apply Prod.ext
  · change v.1 - 1 = (finRotate (n + 1)).symm v.1
    rw [finRotate_symm_apply]
  · change v.2 - 0 = v.2
    exact sub_zero _

@[simp] lemma sub_step_one {n : ℕ} (v : Fin (n + 1) × Fin (n + 1)) :
    (show Vertex (n + 1) from v) - step (n + 1) 1 =
      (show Vertex (n + 1) from (v.1, prv v.2)) := by
  apply Prod.ext
  · change v.1 - 0 = v.1
    exact sub_zero _
  · change v.2 - 1 = (finRotate (n + 1)).symm v.2
    rw [finRotate_symm_apply]

@[simp] lemma to_arrowConfig_right {n : ℕ} (ω : Configuration (n + 1))
    (v : Fin (n + 1) × Fin (n + 1)) :
    (toArrowConfig ω).right v = Arrow.equivBool (ω.arrow v 0) := rfl

@[simp] lemma to_arrowConfig_above {n : ℕ} (ω : Configuration (n + 1))
    (v : Fin (n + 1) × Fin (n + 1)) :
    (toArrowConfig ω).above v = Arrow.equivBool (ω.arrow v 1) := rfl

@[simp] lemma to_arrowConfig_left {n : ℕ} (ω : Configuration (n + 1))
    (v : Fin (n + 1) × Fin (n + 1)) :
    (toArrowConfig ω).left v = Arrow.equivBool
      (ω.arrow ((show Vertex (n + 1) from v) - step (n + 1) 0) 0) := by
  change Arrow.equivBool (ω.arrow (prv v.1, v.2) 0) = _
  rw [sub_step_zero]

@[simp] lemma to_arrowConfig_below {n : ℕ} (ω : Configuration (n + 1))
    (v : Fin (n + 1) × Fin (n + 1)) :
    (toArrowConfig ω).below v = Arrow.equivBool
      (ω.arrow ((show Vertex (n + 1) from v) - step (n + 1) 1) 1) := by
  change Arrow.equivBool (ω.arrow (v.1, prv v.2) 1) = _
  rw [sub_step_one]

/-- The signed root divergence is exactly the Boolean incoming-degree ice rule. -/
theorem iceAt_iff_toArrowConfig {n : ℕ} (ω : Configuration (n + 1))
    (v : Fin (n + 1) × Fin (n + 1)) :
    IceAt ω v ↔
      inDegree ((toArrowConfig ω).left v) ((toArrowConfig ω).right v)
        ((toArrowConfig ω).below v) ((toArrowConfig ω).above v) = 2 := by
  unfold IceAt
  rw [Fin.sum_univ_two]
  simp only [to_arrowConfig_left, to_arrowConfig_right,
    to_arrowConfig_below, to_arrowConfig_above]
  unfold inDegree
  cases h₀ : ω.arrow v 0 <;>
  cases h₁ : ω.arrow ((show Vertex (n + 1) from v) - step (n + 1) 0) 0 <;>
  cases h₂ : ω.arrow v 1 <;>
  cases h₃ : ω.arrow ((show Vertex (n + 1) from v) - step (n + 1) 1) 1 <;>
  norm_num [Arrow.value, Arrow.equivBool]

/-- Inverse-map form of the exact local ice-rule bridge. -/
theorem iceAt_ofArrowConfig_iff {n : ℕ} (ω : ArrowConfig (n + 1) (n + 1))
    (v : Fin (n + 1) × Fin (n + 1)) :
    IceAt (ofArrowConfig ω) v ↔
      inDegree (ω.left v) (ω.right v) (ω.below v) (ω.above v) = 2 := by
  have h : toArrowConfig (ofArrowConfig ω) = ω := (configurationEquiv n).right_inv ω
  have hh := iceAt_iff_toArrowConfig (ofArrowConfig ω) v
  rw [h] at hh
  exact hh

/-- The bridge sends the literal root ice predicate to the literal upstream ice predicate. -/
theorem iceConfiguration_iff {n : ℕ} (ω : ArrowConfig (n + 1) (n + 1)) :
    IceConfiguration (ofArrowConfig ω) ↔ ω.IceRule := by
  constructor <;> intro h v
  · exact (iceAt_ofArrowConfig_iff ω v).1 (h v)
  · exact (iceAt_ofArrowConfig_iff ω v).2 (h v)

/-- Root ice configurations are equivalent to upstream-style ice configurations. -/
def iceEnvironmentEquiv (n : ℕ) :
    IceEnvironment (n + 1) ≃ {ω : ArrowConfig (n + 1) (n + 1) // ω.IceRule} :=
  Equiv.subtypeEquiv (configurationEquiv n) (fun ω => by
    change IceConfiguration ω ↔ (toArrowConfig ω).IceRule
    rw [← iceConfiguration_iff (toArrowConfig ω)]
    have h : ofArrowConfig (toArrowConfig ω) = ω := (configurationEquiv n).left_inv ω
    rw [h])

/-- The finite index sets used by the two uniform square-ice models have the same cardinality. -/
theorem card_iceEnvironment (n : ℕ) :
    Fintype.card (IceEnvironment (n + 1)) =
      Fintype.card {ω : ArrowConfig (n + 1) (n + 1) // ω.IceRule} :=
  Fintype.card_congr (iceEnvironmentEquiv n)

/-- Cardinality as the explicit filtered-finset partition index. -/
theorem card_iceEnvironment_filter (n : ℕ) :
    Fintype.card (IceEnvironment (n + 1)) =
      (univ.filter fun ω : ArrowConfig (n + 1) (n + 1) => ω.IceRule).card :=
  (card_iceEnvironment n).trans (Fintype.card_subtype _)

/-- Reciprocal-cardinality uniform mass on the mirrored ice-configuration subtype. -/
noncomputable def upstreamUniformMass (n : ℕ)
    (_ : {ω : ArrowConfig (n + 1) (n + 1) // ω.IceRule}) : ℝ :=
  (Fintype.card {ω : ArrowConfig (n + 1) (n + 1) // ω.IceRule} : ℝ)⁻¹

/-- The subtype equivalence transports the existing root uniform mass pointwise. -/
theorem uniformData_mass_eq_upstreamUniformMass (n : ℕ) (ω : IceEnvironment (n + 1)) :
    (uniformData (n + 1)).mass ω = upstreamUniformMass n (iceEnvironmentEquiv n ω) := by
  change (Fintype.card (IceEnvironment (n + 1)) : ℝ)⁻¹ =
    (Fintype.card {ω : ArrowConfig (n + 1) (n + 1) // ω.IceRule} : ℝ)⁻¹
  rw [card_iceEnvironment]

/-- The mirrored reciprocal-cardinality weights therefore sum to one. -/
theorem upstreamUniformMass_total (n : ℕ) :
    ∑ ω, upstreamUniformMass n ω = 1 := by
  have h := Fintype.sum_equiv (iceEnvironmentEquiv n)
    (fun ω => (uniformData (n + 1)).mass ω) (upstreamUniformMass n)
    (uniformData_mass_eq_upstreamUniformMass n)
  rw [← h]
  exact uniformData_total_mass (n + 1)

/-- On the one-by-one torus, left and right are the same loop edge. -/
lemma left_eq_right_one (ω : ArrowConfig 1 1) (v : Fin 1 × Fin 1) :
    ω.left v = ω.right v := by
  unfold ArrowConfig.left ArrowConfig.right
  congr 2
  exact Subsingleton.elim _ _

/-- On the one-by-one torus, below and above are the same loop edge. -/
lemma below_eq_above_one (ω : ArrowConfig 1 1) (v : Fin 1 × Fin 1) :
    ω.below v = ω.above v := by
  unfold ArrowConfig.below ArrowConfig.above
  congr 2
  exact Subsingleton.elim _ _

/-- Every Boolean edge field obeys the loop torus conventions at `(1,1)`. -/
theorem iceRule_one (ω : ArrowConfig 1 1) : ω.IceRule := by
  intro v
  rw [left_eq_right_one, below_eq_above_one]
  generalize ω.right v = r
  generalize ω.above v = u
  cases r <;> cases u <;> decide

/-- There is no configuration equivalence at size zero: the upstream vertex type is empty,
whereas the root `ZMod 0` vertex type is `ℤ × ℤ` and supports distinct constant fields. -/
theorem no_configurationEquiv_zero :
    ¬ Nonempty (Configuration 0 ≃ ArrowConfig 0 0) := by
  rintro ⟨e⟩
  let hs : Subsingleton (ArrowConfig 0 0) := ⟨fun ω η => by
    apply ArrowConfig.ext <;> funext v <;> exact Fin.elim0 v.1⟩
  let backward : Configuration 0 := ⟨fun _ _ => .backward⟩
  have h : e (allForward 0) = e backward := @Subsingleton.elim _ hs _ _
  have h' := congrArg e.symm h
  simp only [Equiv.symm_apply_apply] at h'
  have harrow := congrArg (fun ω : Configuration 0 => ω.arrow 0 0) h'
  exact Arrow.noConfusion harrow

/-- Consequently the positive-size bridge cannot be extended to a family over all natural sizes. -/
theorem no_configurationEquiv_all_sizes :
    ¬ Nonempty (∀ n : ℕ, Configuration n ≃ ArrowConfig n n) := by
  rintro ⟨e⟩
  exact no_configurationEquiv_zero ⟨e 0⟩

end SquareIce.Environment.Torus.SixVertexBridge
