import SquareIce.TorusLimit.CommonLimit.BoxEntropy

/-!
# Disjoint grid boxes and two remainder strips

For side lengths `s = m+1` and `N = n+1`, write `N = q*s+r`.
The `q^2` translated `s×s` boxes tile the core.  The right and top strips
(each allowed to overlap the other) cover the remainder and each has `r*N`
sites.  This gives the entropy remainder `2*r*N*log 3 ≤ 2*s*N*log 3`.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

noncomputable section

lemma coloringAdjacent_add (t v w : Lattice) :
    ColoringAdjacent (v + t) (w + t) ↔ ColoringAdjacent v w := by
  rcases t with ⟨a, b⟩
  rcases v with ⟨x, y⟩
  rcases w with ⟨x', y'⟩
  simp only [ColoringAdjacent, east, north, Prod.mk_add_mk, Prod.ext_iff]
  constructor <;> intro h <;> rcases h with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Embed one small grid box into the large coordinate rectangle. -/
def gridEmbedding (m n q : ℕ) (hscale : q * (m + 1) ≤ n + 1)
    (a b : Fin q) (v : Rectangle (m : ℤ) (m : ℤ)) :
    Rectangle (n : ℤ) (n : ℤ) := by
  refine ⟨(v : Lattice) + (((a.1 * (m + 1) : ℕ) : ℤ),
      ((b.1 * (m + 1) : ℕ) : ℤ)), ?_⟩
  have ha0 : a.1 + 1 ≤ q := Nat.succ_le_of_lt a.2
  have ha : (a.1 + 1) * (m + 1) ≤ n + 1 :=
    (Nat.mul_le_mul_right (m + 1) ha0).trans hscale
  have hb0 : b.1 + 1 ≤ q := Nat.succ_le_of_lt b.2
  have hb : (b.1 + 1) * (m + 1) ≤ n + 1 :=
    (Nat.mul_le_mul_right (m + 1) hb0).trans hscale
  simp only [Nat.succ_mul] at ha hb
  have haZ : ((a.1 * (m + 1) : ℕ) : ℤ) + (m : ℤ) + 1 ≤ (n : ℤ) + 1 := by
    exact_mod_cast ha
  have hbZ : ((b.1 * (m + 1) : ℕ) : ℤ) + (m : ℤ) + 1 ≤ (n : ℤ) + 1 := by
    exact_mod_cast hb
  have hv := v.2
  simp only [Rectangle, Set.mem_Icc, Prod.le_def, Prod.add_def] at hv ⊢
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- Restriction to one of the disjoint grid boxes. -/
def gridRestriction (m n q : ℕ) (hscale : q * (m + 1) ≤ n + 1)
    (a b : Fin q) (c : BoxColoring n) : BoxColoring m where
  val v := c.1 (gridEmbedding m n q hscale a b v)
  property := by
    intro v w hvw
    apply c.2
    exact (coloringAdjacent_add
      ((((a.1 * (m + 1) : ℕ) : ℤ), ((b.1 * (m + 1) : ℕ) : ℤ))) v w).mpr hvw

@[simp] lemma gridRestriction_apply (m n q : ℕ) (hscale : q * (m + 1) ≤ n + 1)
    (a b : Fin q) (c : BoxColoring n) (v : Rectangle (m : ℤ) (m : ℤ)) :
    (gridRestriction m n q hscale a b c).1 v =
      c.1 (gridEmbedding m n q hscale a b v) := rfl

/-- Right-strip coordinates: `q*(m+1)+i` and `j`, with `i<r`. -/
def rightEmbedding (m n q r : ℕ) (hqr : q * (m + 1) + r = n + 1)
    (i : Fin r) (j : Fin (n + 1)) : Rectangle (n : ℤ) (n : ℤ) := by
  refine ⟨(((q * (m + 1) + i.1 : ℕ) : ℤ), (j.1 : ℤ)), ?_⟩
  have hqrZ : ((q * (m + 1) : ℕ) : ℤ) + (r : ℤ) = (n : ℤ) + 1 := by
    exact_mod_cast hqr
  have hi : (i.1 : ℤ) < (r : ℤ) := by exact_mod_cast i.2
  have hj : (j.1 : ℤ) < (n : ℤ) + 1 := by exact_mod_cast j.2
  simp only [Rectangle, Set.mem_Icc, Prod.le_def]
  push_cast at hqrZ ⊢
  exact ⟨⟨by positivity, by positivity⟩, by omega, by omega⟩

/-- Top-strip coordinates: `i` and `q*(m+1)+j`, with `j<r`. -/
def topEmbedding (m n q r : ℕ) (hqr : q * (m + 1) + r = n + 1)
    (i : Fin (n + 1)) (j : Fin r) : Rectangle (n : ℤ) (n : ℤ) := by
  refine ⟨((i.1 : ℤ), ((q * (m + 1) + j.1 : ℕ) : ℤ)), ?_⟩
  have hqrZ : ((q * (m + 1) : ℕ) : ℤ) + (r : ℤ) = (n : ℤ) + 1 := by
    exact_mod_cast hqr
  have hi : (i.1 : ℤ) < (n : ℤ) + 1 := by exact_mod_cast i.2
  have hj : (j.1 : ℤ) < (r : ℤ) := by exact_mod_cast j.2
  simp only [Rectangle, Set.mem_Icc, Prod.le_def]
  push_cast at hqrZ ⊢
  exact ⟨⟨by positivity, by positivity⟩, by omega, by omega⟩

/-- Unconstrained colour coordinates in the right remainder strip. -/
def rightRestriction (m n q r : ℕ) (hqr : q * (m + 1) + r = n + 1)
    (c : BoxColoring n) : (Fin r × Fin (n + 1)) → ZMod 3 :=
  fun p => c.1 (rightEmbedding m n q r hqr p.1 p.2)

/-- Unconstrained colour coordinates in the top remainder strip. -/
def topRestriction (m n q r : ℕ) (hqr : q * (m + 1) + r = n + 1)
    (c : BoxColoring n) : (Fin (n + 1) × Fin r) → ZMod 3 :=
  fun p => c.1 (topEmbedding m n q r hqr p.1 p.2)

@[simp] lemma rightRestriction_apply (m n q r : ℕ)
    (hqr : q * (m + 1) + r = n + 1) (c : BoxColoring n)
    (i : Fin r) (j : Fin (n + 1)) :
    rightRestriction m n q r hqr c (i, j) =
      c.1 (rightEmbedding m n q r hqr i j) := rfl

@[simp] lemma topRestriction_apply (m n q r : ℕ)
    (hqr : q * (m + 1) + r = n + 1) (c : BoxColoring n)
    (i : Fin (n + 1)) (j : Fin r) :
    topRestriction m n q r hqr c (i, j) =
      c.1 (topEmbedding m n q r hqr i j) := rfl

/-- A grid restriction of a full-plane `n`-box is the translated full-plane
`m`-box restriction. -/
lemma gridRestriction_comp_boxRestriction
    (m n q : ℕ) (hscale : q * (m + 1) ≤ n + 1) (a b : Fin q) :
    (gridRestriction m n q hscale a b) ∘ (boxRestriction n) =
      (boxRestriction m) ∘ nativeColorTranslate
        (((a.1 * (m + 1) : ℕ) : ℤ), ((b.1 * (m + 1) : ℕ) : ℤ)) := by
  funext c
  apply Subtype.ext
  funext v
  rfl

end
end SquareIce.TorusLimit.M7

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

noncomputable section

/-- Every site in the grid core has an explicit grid-box witness. -/
lemma exists_gridEmbedding_eq_of_core (m n q : ℕ)
    (hscale : q * (m + 1) ≤ n + 1) (v : Rectangle (n : ℤ) (n : ℤ))
    (hx : v.1.1 < ((q * (m + 1) : ℕ) : ℤ))
    (hy : v.1.2 < ((q * (m + 1) : ℕ) : ℤ)) :
    ∃ a b u, gridEmbedding m n q hscale a b u = v := by
  have hv := v.2
  simp only [Rectangle, Set.mem_Icc, Prod.le_def] at hv
  have hx0 : 0 ≤ v.1.1 := hv.1.1
  have hy0 : 0 ≤ v.1.2 := hv.1.2
  have hxN : v.1.1.toNat < q * (m + 1) := (Int.toNat_lt hx0).mpr hx
  have hyN : v.1.2.toNat < q * (m + 1) := (Int.toNat_lt hy0).mpr hy
  let a : Fin q := ⟨v.1.1.toNat / (m + 1),
    Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hxN)⟩
  let b : Fin q := ⟨v.1.2.toNat / (m + 1),
    Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hyN)⟩
  have hmx : v.1.1.toNat % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
  have hmy : v.1.2.toNat % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
  let u : Rectangle (m : ℤ) (m : ℤ) :=
    ⟨(Prod.mk ((v.1.1.toNat % (m + 1) : ℕ) : ℤ)
      ((v.1.2.toNat % (m + 1) : ℕ) : ℤ)), by
      simp only [Rectangle, Set.mem_Icc, Prod.le_def]
      exact ⟨⟨by positivity, by positivity⟩, by omega, by omega⟩⟩
  refine ⟨a, b, u, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change ((v.1.1.toNat % (m + 1) : ℕ) : ℤ) +
      ((v.1.1.toNat / (m + 1) * (m + 1) : ℕ) : ℤ) = v.1.1
    rw [← Nat.cast_add, Nat.mul_comm (v.1.1.toNat / (m + 1)) (m + 1),
      Nat.mod_add_div, Int.toNat_of_nonneg hx0]
  · change ((v.1.2.toNat % (m + 1) : ℕ) : ℤ) +
      ((v.1.2.toNat / (m + 1) * (m + 1) : ℕ) : ℤ) = v.1.2
    rw [← Nat.cast_add, Nat.mul_comm (v.1.2.toNat / (m + 1)) (m + 1),
      Nat.mod_add_div, Int.toNat_of_nonneg hy0]

/-- Every site at or to the right of the grid core has a right-strip witness. -/
lemma exists_rightEmbedding_eq_of_core_le (m n q r : ℕ)
    (hqr : q * (m + 1) + r = n + 1) (v : Rectangle (n : ℤ) (n : ℤ))
    (hx : ((q * (m + 1) : ℕ) : ℤ) ≤ v.1.1) :
    ∃ i j, rightEmbedding m n q r hqr i j = v := by
  have hv := v.2
  simp only [Rectangle, Set.mem_Icc, Prod.le_def] at hv
  have hx0 : 0 ≤ v.1.1 := hv.1.1
  have hy0 : 0 ≤ v.1.2 := hv.1.2
  have hxN : q * (m + 1) ≤ v.1.1.toNat := by
    have h := Int.toNat_le_toNat hx
    rw [Int.toNat_natCast] at h
    exact h
  have hyN : v.1.2.toNat < n + 1 := (Int.toNat_lt hy0).mpr (by omega)
  have hxr : v.1.1.toNat < q * (m + 1) + r := by
    have hlt : v.1.1.toNat < n + 1 := (Int.toNat_lt hx0).mpr (by omega)
    omega
  let i : Fin r := ⟨v.1.1.toNat - q * (m + 1), by omega⟩
  let j : Fin (n + 1) := ⟨v.1.2.toNat, hyN⟩
  refine ⟨i, j, ?_⟩
  have hycast := Int.toNat_of_nonneg hy0
  have hid : q * (m + 1) + (v.1.1.toNat - q * (m + 1)) = v.1.1.toNat :=
    Nat.add_sub_of_le hxN
  have hidZ := congrArg (fun k : ℕ => (k : ℤ)) hid
  push_cast at hidZ
  rw [Int.toNat_of_nonneg hx0] at hidZ
  apply Subtype.ext
  apply Prod.ext
  · simp only [rightEmbedding, i]
    push_cast
    exact hidZ
  · simp only [rightEmbedding, j, hycast]

/-- Every site at or above the grid core has a top-strip witness. -/
lemma exists_topEmbedding_eq_of_core_le (m n q r : ℕ)
    (hqr : q * (m + 1) + r = n + 1) (v : Rectangle (n : ℤ) (n : ℤ))
    (hy : ((q * (m + 1) : ℕ) : ℤ) ≤ v.1.2) :
    ∃ i j, topEmbedding m n q r hqr i j = v := by
  have hv := v.2
  simp only [Rectangle, Set.mem_Icc, Prod.le_def] at hv
  have hx0 : 0 ≤ v.1.1 := hv.1.1
  have hy0 : 0 ≤ v.1.2 := hv.1.2
  have hyN : q * (m + 1) ≤ v.1.2.toNat := by
    have h := Int.toNat_le_toNat hy
    rw [Int.toNat_natCast] at h
    exact h
  have hxN : v.1.1.toNat < n + 1 := (Int.toNat_lt hx0).mpr (by omega)
  have hyr : v.1.2.toNat < q * (m + 1) + r := by
    have hlt : v.1.2.toNat < n + 1 := (Int.toNat_lt hy0).mpr (by omega)
    omega
  let i : Fin (n + 1) := ⟨v.1.1.toNat, hxN⟩
  let j : Fin r := ⟨v.1.2.toNat - q * (m + 1), by omega⟩
  refine ⟨i, j, ?_⟩
  have hxcast := Int.toNat_of_nonneg hx0
  have hid : q * (m + 1) + (v.1.2.toNat - q * (m + 1)) = v.1.2.toNat :=
    Nat.add_sub_of_le hyN
  have hidZ := congrArg (fun k : ℕ => (k : ℤ)) hid
  push_cast at hidZ
  rw [Int.toNat_of_nonneg hy0] at hidZ
  apply Subtype.ext
  apply Prod.ext
  · simp only [topEmbedding, i, hxcast]
  · simp only [topEmbedding, j]
    push_cast
    exact hidZ

end
end SquareIce.TorusLimit.M7

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

noncomputable section

/-- Indices for the grid boxes and the two remainder strips. -/
abbrev CoverIndex (q : ℕ) := (Fin q × Fin q) ⊕ Bool

/-- The observation attached to each grid box or remainder strip. -/
def CoverTarget (m n q r : ℕ) : CoverIndex q → Type
  | Sum.inl _ => BoxColoring m
  | Sum.inr false => (Fin r × Fin (n + 1)) → ZMod 3
  | Sum.inr true => (Fin (n + 1) × Fin r) → ZMod 3

noncomputable instance coverTargetFintype (m n q r : ℕ) (i : CoverIndex q) :
    Fintype (CoverTarget m n q r i) := by
  cases i with
  | inl g => exact boxColoringFintype m
  | inr b => cases b <;> dsimp [CoverTarget] <;> infer_instance

noncomputable instance coverTargetMeasurableSpace (m n q r : ℕ) (i : CoverIndex q) :
    MeasurableSpace (CoverTarget m n q r i) := by
  cases i with
  | inl g => exact boxColoringMeasurableSpace m
  | inr b => cases b <;> dsimp [CoverTarget] <;> infer_instance

noncomputable instance coverTargetMeasurableSingletonClass (m n q r : ℕ)
    (i : CoverIndex q) : MeasurableSingletonClass (CoverTarget m n q r i) := by
  cases i with
  | inl g => exact inferInstanceAs (MeasurableSingletonClass (BoxColoring m))
  | inr b => cases b <;> dsimp [CoverTarget] <;> infer_instance

noncomputable instance coverTargetNonempty (m n q r : ℕ) (i : CoverIndex q) :
    Nonempty (CoverTarget m n q r i) := by
  cases i with
  | inl g => exact inferInstanceAs (Nonempty (BoxColoring m))
  | inr b => cases b <;> dsimp [CoverTarget] <;> infer_instance

/-- The joint observation of all grid boxes and both remainder strips. -/
def coverObservation (m n q r : ℕ) (hqr : q * (m + 1) + r = n + 1) :
    ∀ i : CoverIndex q, BoxColoring n → CoverTarget m n q r i
  | Sum.inl (a, b), c => gridRestriction m n q (by omega) a b c
  | Sum.inr false, c => rightRestriction m n q r hqr c
  | Sum.inr true, c => topRestriction m n q r hqr c

/-- The grid and strip observations jointly recover every site of the large
box, so the generic entropy subadditivity theorem applies. -/
lemma coverObservation_joint_injective (m n q r : ℕ)
    (hqr : q * (m + 1) + r = n + 1) :
    Function.Injective
      (fun c i => coverObservation m n q r hqr i c) := by
  intro c d h
  apply Subtype.ext
  funext v
  have hscale : q * (m + 1) ≤ n + 1 := by omega
  by_cases hx : v.1.1 < ((q * (m + 1) : ℕ) : ℤ)
  · by_cases hy : v.1.2 < ((q * (m + 1) : ℕ) : ℤ)
    · obtain ⟨a, b, u, hu⟩ := exists_gridEmbedding_eq_of_core m n q hscale v hx hy
      have hab := congrFun h (Sum.inl (a, b))
      have hh := congrArg (fun e : BoxColoring m => e.1 u) hab
      change c.1 (gridEmbedding m n q hscale a b u) =
        d.1 (gridEmbedding m n q hscale a b u) at hh
      rwa [hu] at hh
    · obtain ⟨i, j, hij⟩ := exists_topEmbedding_eq_of_core_le m n q r hqr v (by omega)
      have hh := congrFun (congrFun h (Sum.inr true)) (i, j)
      change c.1 (topEmbedding m n q r hqr i j) =
        d.1 (topEmbedding m n q r hqr i j) at hh
      rwa [hij] at hh
  · obtain ⟨i, j, hij⟩ := exists_rightEmbedding_eq_of_core_le m n q r hqr v (by omega)
    have hh := congrFun (congrFun h (Sum.inr false)) (i, j)
    change c.1 (rightEmbedding m n q r hqr i j) =
      d.1 (rightEmbedding m n q r hqr i j) at hh
    rwa [hij] at hh

end
end SquareIce.TorusLimit.M7

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

noncomputable section

/-- The law of one grid-box or remainder-strip observation. -/
noncomputable def coverLaw (μ : ProbabilityMeasure ProperColoring) (m n q r : ℕ)
    (hqr : q * (m + 1) + r = n + 1) (i : CoverIndex q) :
    ProbabilityMeasure (CoverTarget m n q r i) :=
  marginal (boxLaw μ n) (coverObservation m n q r hqr i)

lemma probabilityEntropy_boxLaw_le_sum_coverLaw (μ : ProbabilityMeasure ProperColoring)
    (m n q r : ℕ) (hqr : q * (m + 1) + r = n + 1) :
    probabilityEntropy (boxLaw μ n) ≤
      ∑ i, probabilityEntropy (coverLaw μ m n q r hqr i) := by
  classical
  exact probabilityEntropy_le_sum_probabilityEntropy_marginal (boxLaw μ n)
    (coverObservation m n q r hqr) (coverObservation_joint_injective m n q r hqr)

lemma coverLaw_grid (μ : ProbabilityMeasure ProperColoring) (m n q r : ℕ)
    (hqr : q * (m + 1) + r = n + 1) (a b : Fin q) :
    coverLaw μ m n q r hqr (Sum.inl (a, b)) =
      translatedBoxLaw μ m (((a.1 * (m + 1) : ℕ) : ℤ),
        ((b.1 * (m + 1) : ℕ) : ℤ)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (gridRestriction m n q (by omega) a b)
      (Measure.map (boxRestriction n) (μ : Measure ProperColoring)) =
    Measure.map ((boxRestriction m) ∘ nativeColorTranslate
      (((a.1 * (m + 1) : ℕ) : ℤ), ((b.1 * (m + 1) : ℕ) : ℤ)))
      (μ : Measure ProperColoring)
  rw [Measure.map_map Measurable.of_discrete (measurable_boxRestriction n)]
  exact congrArg (fun f => Measure.map f (μ : Measure ProperColoring))
    (gridRestriction_comp_boxRestriction m n q (by omega) a b)

lemma coverLaw_grid_eq_boxLaw_of_measurePreserving
    {μ : ProbabilityMeasure ProperColoring} (m n q r : ℕ)
    (hqr : q * (m + 1) + r = n + 1)
    (hstat : ∀ z : Lattice, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring)) (a b : Fin q) :
    coverLaw μ m n q r hqr (Sum.inl (a, b)) = boxLaw μ m := by
  rw [coverLaw_grid]
  exact translatedBoxLaw_eq_boxLaw_of_measurePreserving _ (hstat _) m

lemma probabilityEntropy_coverLaw_right_le (μ : ProbabilityMeasure ProperColoring)
    (m n q r : ℕ) (hqr : q * (m + 1) + r = n + 1) :
    probabilityEntropy (coverLaw μ m n q r hqr (Sum.inr false)) ≤
      (r * (n + 1) : ℕ) * Real.log 3 := by
  have h := probabilityEntropy_le_log_card
    (coverLaw μ m n q r hqr (Sum.inr false))
  simpa [CoverTarget, Fintype.card_fun, Fintype.card_prod, Real.log_pow,
    Nat.cast_mul] using h

lemma probabilityEntropy_coverLaw_top_le (μ : ProbabilityMeasure ProperColoring)
    (m n q r : ℕ) (hqr : q * (m + 1) + r = n + 1) :
    probabilityEntropy (coverLaw μ m n q r hqr (Sum.inr true)) ≤
      (r * (n + 1) : ℕ) * Real.log 3 := by
  have h := probabilityEntropy_le_log_card
    (coverLaw μ m n q r hqr (Sum.inr true))
  simpa [CoverTarget, Fintype.card_fun, Fintype.card_prod, Real.log_pow,
    Nat.cast_mul, Nat.mul_comm] using h

/-- The exact grid-plus-two-strips entropy inequality. -/
theorem probabilityEntropy_boxLaw_le_grid_add_remainder
    {μ : ProbabilityMeasure ProperColoring} (m n q r : ℕ)
    (hqr : q * (m + 1) + r = n + 1)
    (hstat : ∀ z : Lattice, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring)) :
    probabilityEntropy (boxLaw μ n) ≤
      (q ^ 2 : ℕ) * probabilityEntropy (boxLaw μ m) +
        2 * (r * (n + 1) : ℕ) * Real.log 3 := by
  classical
  have hlarge := probabilityEntropy_boxLaw_le_sum_coverLaw μ m n q r hqr
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at hlarge
  have hgrid (a b : Fin q) :
      probabilityEntropy (coverLaw μ m n q r hqr (Sum.inl (a, b))) =
        probabilityEntropy (boxLaw μ m) := by
    exact congrArg probabilityEntropy
      (coverLaw_grid_eq_boxLaw_of_measurePreserving m n q r hqr hstat a b)
  simp_rw [hgrid] at hlarge
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul] at hlarge
  have hright := probabilityEntropy_coverLaw_right_le μ m n q r hqr
  have htop := probabilityEntropy_coverLaw_top_le μ m n q r hqr
  push_cast at hlarge hright htop ⊢
  simp only [pow_two] at hlarge ⊢
  linarith

/-- With `r < m+1`, the two-strip remainder is at most `2*(m+1)*(n+1)*log 3`. -/
theorem probabilityEntropy_boxLaw_le_grid_add_two_mul
    {μ : ProbabilityMeasure ProperColoring} (m n q r : ℕ)
    (hqr : q * (m + 1) + r = n + 1) (hr : r < m + 1)
    (hstat : ∀ z : Lattice, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring)) :
    probabilityEntropy (boxLaw μ n) ≤
      (q ^ 2 : ℕ) * probabilityEntropy (boxLaw μ m) +
        2 * ((m + 1) * (n + 1) : ℕ) * Real.log 3 := by
  have h := probabilityEntropy_boxLaw_le_grid_add_remainder m n q r hqr hstat
  push_cast at h ⊢
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hr' : (r : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hr.le
  have hN : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  have hrN : (r : ℝ) * ((n + 1 : ℕ) : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hr' hN
  have hmul := mul_le_mul_of_nonneg_left hrN hlog
  push_cast at hrN hmul
  ring_nf at h hmul ⊢
  linarith

end
end SquareIce.TorusLimit.M7
