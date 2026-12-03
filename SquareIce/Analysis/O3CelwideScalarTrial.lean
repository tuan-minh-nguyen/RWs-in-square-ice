import SquareIce.Analysis.O2StationaryComparison
import SquareIce.Analysis.CellGrid

/-!
# Scalar-comparison trial fields on the actual rectangular grid

This module realizes stationary `Lp` observables as full-lattice fields and
constructs the cutoff trial pair from `celtrial`.  The geometric part proves
its literal `potZero`/`solZero` admissibility.  The analytic part records the
actual full-lattice resolvent moment bounds already available for the two
potentials.  It does not assert the final scalar energy inequality.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory

namespace SquareIce.Analysis.O3CelwideScalarTrial

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector

noncomputable section

/-- The canonical pointwise full-lattice realization of an augmented `Lp`
observable.  No independence or choice of a spatially stationary representative
is hidden here: evaluation is literally precomposition with `augTranslate`. -/
def spatial {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) : Ω → ℂ :=
  fun ω => u (augTranslate z ω)

/-- The real observable used by the real rectangular cell. -/
def spatialReal {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) : Ω → ℝ :=
  fun ω => (spatial D u z ω).re

lemma memLp_spatial {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) : MemLp (spatial D u z) p (law D) := by
  exact (Lp.memLp u).comp_measurePreserving (measurePreserving_augTranslate D z)

lemma eLpNorm_spatial {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) :
    eLpNorm (spatial D u z) p (law D) = eLpNorm (u : Ω → ℂ) p (law D) := by
  exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u)
    (measurePreserving_augTranslate D z)

lemma memLp_spatialReal {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) : MemLp (spatialReal D u z) p (law D) := by
  exact (memLp_spatial D u z).re

lemma eLpNorm_spatialReal_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) :
    eLpNorm (spatialReal D u z) p (law D) ≤ ‖u‖ₑ := by
  calc
    _ ≤ eLpNorm (spatial D u z) p (law D) :=
      eLpNorm_mono_enorm (fun ω => by
        simpa only [spatialReal, spatial, enorm_le_iff_norm_le, Real.norm_eq_abs] using
          Complex.abs_re_le_norm (u (augTranslate z ω)))
    _ = eLpNorm (u : Ω → ℂ) p (law D) := eLpNorm_spatial D u z
    _ = ‖u‖ₑ := (Lp.enorm_def u).symm

/-- Restriction of a full-lattice scalar to the literal vertices of `U`. -/
def restrictVertex (U : Rect) (v : Lattice → ℝ) : Vertex U → ℝ :=
  fun x => v (x.1.val, x.2.val)

/-- Restriction of a full-lattice cutoff and potential to a real vertex
function, including the cut-off product itself. -/
def restrictCutoffPotential (U : Rect) (χ v : Lattice → ℝ) : Vertex U → ℝ :=
  restrictVertex U (fun z => χ z * v z)

/-- The manuscript's forward difference on a full-lattice scalar. -/
def forwardDifference (i : Fin 2) (v : Lattice → ℝ) : Lattice → ℝ :=
  fun z => v (z + step i) - v z

/-- The two backward curl rows from `celtrial`. -/
def backwardCurl (g : Lattice → ℝ) (z : Lattice) : Fin 2 → ℝ :=
  ![g z - g (z - step 1), g (z - step 0) - g z]

/-- Exact forward product rule used for `f = ∇(χv)`. -/
theorem forwardDifference_mul (i : Fin 2) (χ v : Lattice → ℝ) (z : Lattice) :
    forwardDifference i (fun z => χ z * v z) z =
      χ (z + step i) * forwardDifference i v z +
        (χ (z + step i) - χ z) * v z := by
  simp only [forwardDifference]
  ring

/-- Exact backward product rules used for `j = ∇⊥(χw)`. -/
theorem backwardCurl_mul_zero (χ w : Lattice → ℝ) (z : Lattice) :
    backwardCurl (fun z => χ z * w z) z 0 =
      χ z * (w z - w (z - step 1)) +
        (χ z - χ (z - step 1)) * w (z - step 1) := by
  simp only [backwardCurl, Matrix.cons_val_zero]
  ring

theorem backwardCurl_mul_one (χ w : Lattice → ℝ) (z : Lattice) :
    backwardCurl (fun z => χ z * w z) z 1 =
      χ z * (w (z - step 0) - w z) +
        (χ (z - step 0) - χ z) * w (z - step 0) := by
  simp [backwardCurl]
  ring

/-- The finite backward curl, with zero extension outside the rectangle. -/
def finiteBackwardCurl (U : Rect) (g : Vertex U → ℝ) : EdgeField U
  | Sum.inl e => extendVertices U g e.1.val e.2.val -
      extendVertices U g e.1.val (e.2.val - 1)
  | Sum.inr e => extendVertices U g (e.1.val - 1) e.2.val -
      extendVertices U g e.1.val e.2.val

/-- The exact finite version of the first curl product rule. -/
theorem finiteBackwardCurl_mul_horizontal (U : Rect) (χ w : Vertex U → ℝ)
    (e : HEdge U) :
    finiteBackwardCurl U (fun x => χ x * w x) (Sum.inl e) =
      extendVertices U χ e.1.val e.2.val *
          (extendVertices U w e.1.val e.2.val -
            extendVertices U w e.1.val (e.2.val - 1)) +
        (extendVertices U χ e.1.val e.2.val -
          extendVertices U χ e.1.val (e.2.val - 1)) *
            extendVertices U w e.1.val (e.2.val - 1) := by
  simp only [finiteBackwardCurl, extendVertices]
  split_ifs <;> ring

/-- The exact finite version of the second curl product rule. -/
theorem finiteBackwardCurl_mul_vertical (U : Rect) (χ w : Vertex U → ℝ)
    (e : VEdge U) :
    finiteBackwardCurl U (fun x => χ x * w x) (Sum.inr e) =
      extendVertices U χ e.1.val e.2.val *
          (extendVertices U w (e.1.val - 1) e.2.val -
            extendVertices U w e.1.val e.2.val) +
        (extendVertices U χ (e.1.val - 1) e.2.val -
          extendVertices U χ e.1.val e.2.val) *
            extendVertices U w (e.1.val - 1) e.2.val := by
  simp only [finiteBackwardCurl, extendVertices]
  split_ifs <;> ring

/-- Support away from the top and right boundary edges.  This is implied by
vanishing within distance one of every boundary side. -/
def AwayFromFarBoundary (U : Rect) (g : Vertex U → ℝ) : Prop :=
  ∀ x : Vertex U, x.1.val + 1 ≥ U.m ∨ x.2.val + 1 ≥ U.n → g x = 0

lemma extend_eq_zero_of_far (U : Rect) {g : Vertex U → ℝ}
    (hg : AwayFromFarBoundary U g) {i j : ℕ}
    (hi : i + 1 ≥ U.m ∨ j + 1 ≥ U.n) : extendVertices U g i j = 0 := by
  unfold extendVertices
  split_ifs with hi' hj'
  · apply hg
    simpa only using hi
  · rfl
  · rfl

lemma finiteBackwardCurl_top_eq_zero (U : Rect) {g : Vertex U → ℝ}
    (hg : AwayFromFarBoundary U g) (i : Fin U.m) :
    finiteBackwardCurl U g (Sum.inl (i, ⟨U.n, Nat.lt_succ_self U.n⟩)) = 0 := by
  simp only [finiteBackwardCurl]
  rw [extend_eq_zero_of_far U hg (Or.inr (by omega)),
    extend_eq_zero_of_far U hg (Or.inr (by omega)), sub_self]

lemma finiteBackwardCurl_right_eq_zero (U : Rect) {g : Vertex U → ℝ}
    (hg : AwayFromFarBoundary U g) (j : Fin U.n) :
    finiteBackwardCurl U g (Sum.inr (⟨U.m, Nat.lt_succ_self U.m⟩, j)) = 0 := by
  simp only [finiteBackwardCurl]
  rw [extend_eq_zero_of_far U hg (Or.inl (by omega)),
    extend_eq_zero_of_far U hg (Or.inl (by omega)), sub_self]

lemma finiteBackwardCurl_bottom_eq_zero (U : Rect) (g : Vertex U → ℝ)
    (i : Fin U.m) :
    finiteBackwardCurl U g (Sum.inl (i, ⟨0, Nat.succ_pos U.n⟩)) = 0 := by
  simp [finiteBackwardCurl]

lemma finiteBackwardCurl_left_eq_zero (U : Rect) (g : Vertex U → ℝ)
    (j : Fin U.n) :
    finiteBackwardCurl U g (Sum.inr (⟨0, Nat.succ_pos U.m⟩, j)) = 0 := by
  simp [finiteBackwardCurl]

/-- Natural-index predecessor with zero at the left/bottom exterior. -/
private def predAt (A : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then 0 else A (i - 1) j

private lemma sum_range_forward_pair (A Z : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, A i * (Z (i + 1) - Z i)) =
      (∑ i ∈ Finset.range (n + 1),
        ((if i = 0 then 0 else A (i - 1)) - A i) * Z i) + A n * Z n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Finset.sum_range_succ]
      have hn : n + 1 ≠ 0 := Nat.succ_ne_zero n
      simp only [hn, ↓reduceIte, Nat.add_sub_cancel]
      ring

/-- The full unweighted rectangular curl/gradient orthogonality, proved by
summation by parts in both coordinates. -/
private lemma natural_curlGradient (G Z : ℕ → ℕ → ℝ) (m n : ℕ)
    (hGm : ∀ j, G m j = 0) (hGn : ∀ i, G i n = 0)
    (hGleft : ∀ j, G 0 j = 0) (hGbottom : ∀ i, G i 0 = 0) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (n + 1),
      (G i j - G i (j - 1)) * (Z (i + 1) j - Z i j)) +
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range n,
      (G (i - 1) j - G i j) * (Z i (j + 1) - Z i j)) = 0 := by
  have hH (j : ℕ) :
      (∑ i ∈ Finset.range m,
        (G i j - G i (j - 1)) * (Z (i + 1) j - Z i j)) =
      ∑ i ∈ Finset.range (m + 1),
        ((if i = 0 then 0 else G (i - 1) j - G (i - 1) (j - 1)) -
          (G i j - G i (j - 1))) * Z i j := by
    have hAm : G m j - G m (j - 1) = 0 := by
      rw [hGm j, hGm (j - 1), sub_self]
    rw [sum_range_forward_pair (fun i => G i j - G i (j - 1))
      (fun i => Z i j) m, hAm, zero_mul, add_zero]
  rw [Finset.sum_comm]
  simp_rw [hH]
  have hV (i : ℕ) :
      (∑ j ∈ Finset.range n,
        (G (i - 1) j - G i j) * (Z i (j + 1) - Z i j)) =
      ∑ j ∈ Finset.range (n + 1),
        ((if j = 0 then 0 else G (i - 1) (j - 1) - G i (j - 1)) -
          (G (i - 1) j - G i j)) * Z i j := by
    have hBn : G (i - 1) n - G i n = 0 := by
      rw [hGn i, hGn (i - 1), sub_self]
    rw [sum_range_forward_pair (fun j => G (i - 1) j - G i j)
      (fun j => Z i j) n, hBn, zero_mul, add_zero]
  simp_rw [hV]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hi0 : i = 0
  · subst i
    by_cases hj0 : j = 0
    · subst j
      simp [hGleft]
    · simp [hj0, hGleft]
  · by_cases hj0 : j = 0
    · subst j
      simp [hi0, hGbottom]
    · simp only [hi0, hj0, ↓reduceIte]
      ring



/-- Zero on every geometric boundary side. -/
def BoundaryZero (U : Rect) (g : Vertex U → ℝ) : Prop :=
  ∀ x : Vertex U, onBoundary U x → g x = 0

private lemma sum_fin_two_val {m n : ℕ} (A : ℕ → ℕ → ℝ) :
    (∑ i : Fin m, ∑ j : Fin n, A i.val j.val) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, A i j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n, A i j.val) m]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fin.sum_univ_eq_sum_range (fun j => A i j) n]

private lemma gradient_horizontal_extend (U : Rect) (z : Vertex U → ℝ)
    (i : Fin U.m) (j : Fin (U.n + 1)) :
    gradient U z (Sum.inl (i, j)) = extendVertices U z (i.val + 1) j.val -
      extendVertices U z i.val j.val := by
  have hi : i.val < U.m + 1 := Nat.lt_succ_of_lt i.isLt
  have hi1 : i.val + 1 < U.m + 1 := Nat.succ_lt_succ i.isLt
  simp only [gradient_h, extendVertices, hi, hi1, j.isLt, dite_true]
  have xi0 : i.castSucc = ⟨i.val, hi⟩ := rfl
  have xi1 : i.succ = ⟨i.val + 1, hi1⟩ := by apply Fin.ext; simp
  simp only [xi0, xi1]

private lemma gradient_vertical_extend (U : Rect) (z : Vertex U → ℝ)
    (i : Fin (U.m + 1)) (j : Fin U.n) :
    gradient U z (Sum.inr (i, j)) = extendVertices U z i.val (j.val + 1) -
      extendVertices U z i.val j.val := by
  have hj : j.val < U.n + 1 := Nat.lt_succ_of_lt j.isLt
  have hj1 : j.val + 1 < U.n + 1 := Nat.succ_lt_succ j.isLt
  simp only [gradient_v, extendVertices, hj, hj1, i.isLt, dite_true]
  have xj0 : j.castSucc = ⟨j.val, hj⟩ := rfl
  have xj1 : j.succ = ⟨j.val + 1, hj1⟩ := by apply Fin.ext; simp
  simp only [xj0, xj1]

/-- The weighted finite-cell gradient/curl pairing vanishes.  The far-layer
hypothesis is exactly what makes every half-weight top/right edge harmless. -/
theorem inner_gradient_finiteBackwardCurl (U : Rect) {g : Vertex U → ℝ}
    (hg : AwayFromFarBoundary U g) (hb : BoundaryZero U g)
    (z : Vertex U → ℝ) :
    inner ℝ (gradient U z) (finiteBackwardCurl U g) = 0 := by
  let G := extendVertices U g
  let Z := extendVertices U z
  have hH : (∑ e : HEdge U, coordWeight U.n e.2 *
      gradient U z (Sum.inl e) * finiteBackwardCurl U g (Sum.inl e)) =
      ∑ i ∈ Finset.range U.m, ∑ j ∈ Finset.range (U.n + 1),
        (G i j - G i (j - 1)) * (Z (i + 1) j - Z i j) := by
    rw [show (∑ e : HEdge U, coordWeight U.n e.2 *
        gradient U z (Sum.inl e) * finiteBackwardCurl U g (Sum.inl e)) =
        ∑ i : Fin U.m, ∑ j : Fin (U.n + 1), coordWeight U.n j *
          gradient U z (Sum.inl (i, j)) * finiteBackwardCurl U g (Sum.inl (i, j)) by
      rw [Fintype.sum_prod_type]]
    calc
      _ = ∑ i : Fin U.m, ∑ j : Fin (U.n + 1),
          (G i.val j.val - G i.val (j.val - 1)) *
            (Z (i.val + 1) j.val - Z i.val j.val) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [gradient_horizontal_extend]
        by_cases hj0 : j.val = 0
        · have hjeq : j = ⟨0, Nat.succ_pos U.n⟩ := Fin.ext hj0
          subst j
          simp [coordWeight, finiteBackwardCurl, G]
        · by_cases hjn : j.val = U.n
          · have hjeq : j = ⟨U.n, Nat.lt_succ_self U.n⟩ := Fin.ext hjn
            subst j
            rw [finiteBackwardCurl_top_eq_zero U hg]
            simp only [mul_zero]
            dsimp only [G]
            rw [extend_eq_zero_of_far U hg (Or.inr (by omega)),
              extend_eq_zero_of_far U hg (Or.inr (by omega)), sub_self, zero_mul]
          · have hw : coordWeight U.n j = 1 := by
              simp [coordWeight, hj0, hjn]
            rw [hw, one_mul]
            change _ * finiteBackwardCurl U g (Sum.inl (i, j)) = _
            simp only [finiteBackwardCurl]
            dsimp only [G, Z]
            ring
      _ = _ := sum_fin_two_val (fun i j =>
        (G i j - G i (j - 1)) * (Z (i + 1) j - Z i j))
  have hV : (∑ e : VEdge U, coordWeight U.m e.1 *
      gradient U z (Sum.inr e) * finiteBackwardCurl U g (Sum.inr e)) =
      ∑ i ∈ Finset.range (U.m + 1), ∑ j ∈ Finset.range U.n,
        (G (i - 1) j - G i j) * (Z i (j + 1) - Z i j) := by
    rw [show (∑ e : VEdge U, coordWeight U.m e.1 *
        gradient U z (Sum.inr e) * finiteBackwardCurl U g (Sum.inr e)) =
        ∑ i : Fin (U.m + 1), ∑ j : Fin U.n, coordWeight U.m i *
          gradient U z (Sum.inr (i, j)) * finiteBackwardCurl U g (Sum.inr (i, j)) by
      rw [Fintype.sum_prod_type]]
    calc
      _ = ∑ i : Fin (U.m + 1), ∑ j : Fin U.n,
          (G (i.val - 1) j.val - G i.val j.val) *
            (Z i.val (j.val + 1) - Z i.val j.val) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [gradient_vertical_extend]
        by_cases hi0 : i.val = 0
        · have hieq : i = ⟨0, Nat.succ_pos U.m⟩ := Fin.ext hi0
          subst i
          simp [coordWeight, finiteBackwardCurl, G]
        · by_cases him : i.val = U.m
          · have hieq : i = ⟨U.m, Nat.lt_succ_self U.m⟩ := Fin.ext him
            subst i
            rw [finiteBackwardCurl_right_eq_zero U hg]
            simp only [mul_zero]
            dsimp only [G]
            rw [extend_eq_zero_of_far U hg (Or.inl (by omega)),
              extend_eq_zero_of_far U hg (Or.inl (by omega)), sub_self, zero_mul]
          · have hw : coordWeight U.m i = 1 := by
              simp [coordWeight, hi0, him]
            rw [hw, one_mul]
            change _ * finiteBackwardCurl U g (Sum.inr (i, j)) = _
            simp only [finiteBackwardCurl]
            dsimp only [G, Z]
            ring
      _ = _ := sum_fin_two_val (fun i j =>
        (G (i - 1) j - G i j) * (Z i (j + 1) - Z i j))
  rw [inner_eq_edgeInner]
  unfold edgeInner
  simp only [edgeWeight]
  rw [Fintype.sum_sum_type, hH, hV]
  have hzero := natural_curlGradient G Z U.m U.n
    (fun j => by dsimp [G]; exact extend_eq_zero_of_far U hg (Or.inl (by omega)))
    (fun i => by dsimp [G]; exact extend_eq_zero_of_far U hg (Or.inr (by omega)))
    (fun j => by dsimp [G]; exact extendVertices_dirichlet U ⟨g, hb⟩ (i := 0) (j := j) (Or.inl rfl))
    (fun i => by dsimp [G]; exact extendVertices_dirichlet U ⟨g, hb⟩ (i := i) (j := 0) (Or.inr (Or.inr (Or.inl rfl))))
  rw [hzero, mul_zero]

/-- Literal membership of the backward cutoff curl in `L²_sol,0(U)`. -/
theorem finiteBackwardCurl_mem_solZero (U : Rect) {g : Vertex U → ℝ}
    (hg : AwayFromFarBoundary U g) (hb : BoundaryZero U g) :
    finiteBackwardCurl U g ∈ solZero U := by
  rw [solZero, Submodule.mem_orthogonal']
  intro F hF
  obtain ⟨z, rfl⟩ := hF
  rw [real_inner_comm]
  exact inner_gradient_finiteBackwardCurl U hg hb z

/-- Product by a boundary-zero cutoff preserves zero Dirichlet data. -/
theorem mul_mem_dirichlet_of_boundaryZero (U : Rect) {χ : Vertex U → ℝ}
    (hχ : BoundaryZero U χ) (v : Vertex U → ℝ) :
    (fun x => χ x * v x) ∈ dirichlet U := by
  intro x hx
  simp [hχ x hx]

/-- Product by a zero-boundary cutoff also satisfies the far-layer condition
needed by the weighted solenoidal statement. -/
theorem mul_awayFromFarBoundary (U : Rect) {χ : Vertex U → ℝ}
    (hχ : AwayFromFarBoundary U χ) (v : Vertex U → ℝ) :
    AwayFromFarBoundary U (fun x => χ x * v x) := by
  intro x hx
  simp [hχ x hx]

/-- The two fields in `celtrial`, with real data `p,q` and the literal real
powers of `s = \bar{\mathbf s}`. -/
def trialF (U : Rect) (s : ℝ) (p : Fin 2 → ℝ) (χ v : Vertex U → ℝ) :
    EdgeField U :=
  constantField U (fun i => s ^ (-1 / 2 : ℝ) * p i) +
    s ^ (-3 / 2 : ℝ) • gradient U (fun x => χ x * v x)

def trialJ (U : Rect) (s : ℝ) (q : Fin 2 → ℝ) (χ w : Vertex U → ℝ) :
    EdgeField U :=
  constantField U (fun i => s ^ (1 / 2 : ℝ) * q i) +
    s ^ (-1 / 2 : ℝ) • finiteBackwardCurl U (fun x => χ x * w x)

/-- Primal cutoff admissibility: `f(q) ∈ L²_pot,0(U)`. -/
theorem trialF_correction_mem_potZero (U : Rect) {χ : Vertex U → ℝ}
    (hχ : BoundaryZero U χ) (v : Vertex U → ℝ) :
    gradient U (fun x => χ x * v x) ∈ potZero U := by
  exact ⟨⟨fun x => χ x * v x, mul_mem_dirichlet_of_boundaryZero U hχ v⟩, rfl⟩

/-- Dual cutoff admissibility: `j(p) ∈ L²_sol,0(U)`. -/
theorem trialJ_correction_mem_solZero (U : Rect) {χ : Vertex U → ℝ}
    (hχ : AwayFromFarBoundary U χ) (hbχ : BoundaryZero U χ) (w : Vertex U → ℝ) :
    finiteBackwardCurl U (fun x => χ x * w x) ∈ solZero U := by
  exact finiteBackwardCurl_mem_solZero U (mul_awayFromFarBoundary U hχ w)
    (mul_mem_dirichlet_of_boundaryZero U hbχ w)

/-- The literal centered admissibility statement for the complete scaled pair
in `celtrial`.  The memberships are pointwise; no moment or probability
hypothesis is used. -/
theorem trialPair_admissible (U : Rect) (s : ℝ) (p q : Fin 2 → ℝ)
    {χ : Vertex U → ℝ} (hχ : AwayFromFarBoundary U χ) (hbχ : BoundaryZero U χ)
    (v w : Vertex U → ℝ) :
    trialF U s p χ v - constantField U (fun i => s ^ (-1 / 2 : ℝ) * p i) ∈
        potZero U ∧
      trialJ U s q χ w - constantField U (fun i => s ^ (1 / 2 : ℝ) * q i) ∈
        solZero U := by
  constructor
  · rw [trialF]
    simp only [add_sub_cancel_left]
    exact (potZero U).smul_mem _ (trialF_correction_mem_potZero U hbχ v)
  · rw [trialJ]
    simp only [add_sub_cancel_left]
    exact (solZero U).smul_mem _ (trialJ_correction_mem_solZero U hχ hbχ w)


/-- `Lp` realization of a translated spatial observable. -/
def spatialLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) : Lp ℂ p (law D) :=
  (memLp_spatial D u z).toLp (spatial D u z)

lemma spatialLp_eq_translateLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) :
    spatialLp D u z = translateLp D p z u := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (memLp_spatial D u z),
    coeFn_translateLp D p z u] with ω h₁ h₂
  exact h₁.trans h₂.symm

@[simp] lemma norm_spatialLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) : ‖spatialLp D u z‖ = ‖u‖ := by
  rw [spatialLp_eq_translateLp, norm_translateLp]

/-- The forward difference of the spatial realization is the realization of
exactly the same `differenceLp` on the augmented `Lp` space. -/
lemma spatialLp_forwardDifference {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) (i : Fin 2) :
    spatialLp D u (z + step i) - spatialLp D u z =
      spatialLp D (differenceLp D p (step i) u) z := by
  simp only [spatialLp_eq_translateLp, differenceLp_apply, map_sub]
  rw [← translateLp_add]
  rw [add_comm (step i) z]

/-- Real full-lattice potentials obtained from the actual manuscript sources
`v(q)` and `w(p)`, not from a finite or periodic surrogate. -/
def comparisonVSpatial (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : ℝ) (ψ : Lp ℂ p (law D)) (q : Fin 2 → ℝ) (z : Lattice) : Ω → ℝ :=
  spatialReal D (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)) z

def comparisonWSpatial (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : ℝ) (ψ : Lp ℂ p (law D)) (v : Fin 2 → ℝ) (z : Lattice) : Ω → ℝ :=
  spatialReal D (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ)) z

/-- The arbitrary-translation form of `celproj` for the primal potential. -/
theorem norm_spatial_comparisonV_le {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (q : Fin 2 → ℝ) (z : Lattice) :
    ‖spatialLp D (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)) z‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) := by
  rw [norm_spatialLp]
  exact norm_comparisonV_le D p hμ ψ (q 0 : ℂ) (q 1 : ℂ)

/-- The arbitrary-translation form of `celproj` for the dual potential. -/
theorem norm_spatial_comparisonW_le {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (v : Fin 2 → ℝ) (z : Lattice) :
    ‖spatialLp D (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ)) z‖ ≤
      8 * Real.sqrt (Real.pi / μ) * ‖ψ‖ * (‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ)‖) := by
  rw [norm_spatialLp]
  exact norm_comparisonW_le D p hμ ψ (v 0 : ℂ) (v 1 : ℂ)

/-- The actual spatial-gradient budget for `v(q)`. -/
theorem norm_spatial_gradient_comparisonV_le {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (q : Fin 2 → ℝ) (z : Lattice) (i : Fin 2) :
    ‖spatialLp D (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)) (z + step i) -
      spatialLp D (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)) z‖ ≤
      ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p *
        ‖ψ‖ * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) := by
  rw [spatialLp_forwardDifference, norm_spatialLp]
  exact norm_difference_comparisonV_le D p hp hμ ψ (q 0 : ℂ) (q 1 : ℂ) i

/-- The actual spatial-gradient budget for `w(p)`, in the discrete-curl row
corresponding to `i`; the other curl row has the same bound with `i` swapped. -/
theorem norm_spatial_backwardDifference_comparisonW_le {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (v : Fin 2 → ℝ) (z : Lattice) (i : Fin 2) :
    ‖spatialLp D (differenceLp D p (-step i)
      (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ))) z‖ ≤
      (4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p) *
        ‖ψ‖ * (‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ)‖) := by
  rw [norm_spatialLp]
  exact norm_difference_comparisonW_le D p hp hμ ψ (v 0 : ℂ) (v 1 : ℂ) i

/-- The full second-difference budget used by `celproj` for `v(q)`. -/
theorem norm_spatial_secondDifference_comparisonV_le {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (q : Fin 2 → ℝ) (z z' : Lattice) (i : Fin 2) :
    ‖spatialLp D (differenceLp D p z' (differenceLp D p (step i)
        (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)))) z‖ ≤
      ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p *
        ‖differenceLp D p z' ψ‖ * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) := by
  rw [norm_spatialLp]
  exact (norm_secondDifference_comparison_le D p hp hμ ψ
    (q 0 : ℂ) (q 1 : ℂ) i z').1

/-- The full second-difference budget used by `celproj` for `w(p)`. -/
theorem norm_spatial_secondDifference_comparisonW_le {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (v : Fin 2 → ℝ) (z z' : Lattice) (i : Fin 2) :
    ‖spatialLp D (differenceLp D p z' (differenceLp D p (-step i)
        (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ)))) z‖ ≤
      (4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p) *
        ‖differenceLp D p z' ψ‖ * (‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ)‖) := by
  rw [norm_spatialLp]
  exact (norm_secondDifference_comparison_le D p hp hμ ψ
    (v 0 : ℂ) (v 1 : ℂ) i z').2

/-- A scalar ramp which is zero at distance at most two and reaches its
plateau after `a` further lattice steps. -/
def plateauRamp (a d : ℕ) : ℝ :=
  min 1 (((d - 2 : ℕ) : ℝ) / (a : ℝ))

lemma plateauRamp_nonneg (a d : ℕ) : 0 ≤ plateauRamp a d := by
  exact le_min (by norm_num) (by positivity)

lemma plateauRamp_le_one (a d : ℕ) : plateauRamp a d ≤ 1 :=
  min_le_left _ _

lemma plateauRamp_eq_zero_of_le_two {a d : ℕ} (hd : d ≤ 2) : plateauRamp a d = 0 := by
  unfold plateauRamp
  rw [Nat.sub_eq_zero_of_le hd]
  simp

lemma plateauRamp_eq_one_of_large {a d : ℕ} (ha : 0 < a) (hd : a + 2 ≤ d) :
    plateauRamp a d = 1 := by
  unfold plateauRamp
  apply min_eq_left
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  apply (one_le_div haR).mpr
  exact_mod_cast (show a ≤ d - 2 by omega)

/-- The one-axis cutoff, extended by zero outside `[0,L]`. -/
def axisPlateauCutoff (L a : ℕ) (z : ℤ) : ℝ :=
  if 0 ≤ z ∧ z ≤ (L : ℤ) then
    plateauRamp a (min z.toNat (L - z.toNat)) else 0

lemma axisPlateauCutoff_nonneg (L a : ℕ) (z : ℤ) :
    0 ≤ axisPlateauCutoff L a z := by
  unfold axisPlateauCutoff
  split_ifs
  · exact plateauRamp_nonneg _ _
  · exact le_rfl

lemma axisPlateauCutoff_le_one (L a : ℕ) (z : ℤ) :
    axisPlateauCutoff L a z ≤ 1 := by
  unfold axisPlateauCutoff
  split_ifs
  · exact plateauRamp_le_one _ _
  · exact zero_le_one

lemma axisPlateauCutoff_eq_zero_of_far {L a i : ℕ}
    (hi : i + 1 ≥ L) (hiL : i ≤ L) : axisPlateauCutoff L a i = 0 := by
  have hd : min i (L - i) ≤ 2 := by omega
  simp [axisPlateauCutoff, hiL, plateauRamp_eq_zero_of_le_two hd]

/-- The actual two-dimensional deterministic cutoff on the integer lattice. -/
def latticePlateauCutoff (U : Rect) (a : ℕ) (z : Lattice) : ℝ :=
  axisPlateauCutoff U.m a z.1 * axisPlateauCutoff U.n a z.2

lemma latticePlateauCutoff_nonneg (U : Rect) (a : ℕ) (z : Lattice) :
    0 ≤ latticePlateauCutoff U a z :=
  mul_nonneg (axisPlateauCutoff_nonneg _ _ _) (axisPlateauCutoff_nonneg _ _ _)

lemma latticePlateauCutoff_le_one (U : Rect) (a : ℕ) (z : Lattice) :
    latticePlateauCutoff U a z ≤ 1 := by
  have h₁ := axisPlateauCutoff_nonneg U.m a z.1
  have h₂ := axisPlateauCutoff_le_one U.m a z.1
  have h₃ := axisPlateauCutoff_nonneg U.n a z.2
  have h₄ := axisPlateauCutoff_le_one U.n a z.2
  exact (mul_le_mul h₂ h₄ h₃ (by norm_num)).trans_eq (one_mul 1)

lemma latticePlateauCutoff_boundary (U : Rect) (a : ℕ) :
    BoundaryZero U (restrictVertex U (latticePlateauCutoff U a)) := by
  intro x hx
  rcases hx with hx | hx | hx | hx
  · simp [restrictVertex, latticePlateauCutoff, axisPlateauCutoff, hx,
      plateauRamp_eq_zero_of_le_two]
  · have hz : axisPlateauCutoff U.m a (x.1.val : ℤ) = 0 :=
      axisPlateauCutoff_eq_zero_of_far (by omega) (by omega)
    simp [restrictVertex, latticePlateauCutoff, hz]
  · simp [restrictVertex, latticePlateauCutoff, axisPlateauCutoff, hx,
      plateauRamp_eq_zero_of_le_two]
  · have hz : axisPlateauCutoff U.n a (x.2.val : ℤ) = 0 :=
      axisPlateauCutoff_eq_zero_of_far (by omega) (by omega)
    simp [restrictVertex, latticePlateauCutoff, hz]

lemma latticePlateauCutoff_far (U : Rect) (a : ℕ) :
    AwayFromFarBoundary U (restrictVertex U (latticePlateauCutoff U a)) := by
  intro x hx
  rcases hx with hx | hx
  · have hz : axisPlateauCutoff U.m a (x.1.val : ℤ) = 0 :=
      axisPlateauCutoff_eq_zero_of_far hx (by omega)
    simp [restrictVertex, latticePlateauCutoff, hz]
  · have hz : axisPlateauCutoff U.n a (x.2.val : ℤ) = 0 :=
      axisPlateauCutoff_eq_zero_of_far hx (by omega)
    simp [restrictVertex, latticePlateauCutoff, hz]

/-- Evaluation of the plateau at distance at least `a+2`. -/
lemma axisPlateauCutoff_eq_one_of_interior {L a i : ℕ} (ha : 0 < a)
    (hiL : i ≤ L) (hd : a + 2 ≤ min i (L - i)) : axisPlateauCutoff L a i = 1 := by
  simp [axisPlateauCutoff, hiL, plateauRamp_eq_one_of_large ha hd]

/-- Actual downstream admissibility of the real parts of the full-lattice
stream/curl resolvent trial fields, evaluated environment by environment. -/
theorem actual_resolvent_trialPair_admissible {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : StationaryModel) (U : Rect) (a : ℕ) (μ s : ℝ)
    (ψ : Lp ℂ p (law D)) (q v : Fin 2 → ℝ) (ω : Ω) :
    trialF U s q (restrictVertex U (latticePlateauCutoff U a))
        (fun x => comparisonVSpatial D p μ ψ q (x.1.val, x.2.val) ω) -
        constantField U (fun i => s ^ (-1 / 2 : ℝ) * q i) ∈ potZero U ∧
      trialJ U s v (restrictVertex U (latticePlateauCutoff U a))
        (fun x => comparisonWSpatial D p μ ψ v (x.1.val, x.2.val) ω) -
        constantField U (fun i => s ^ (1 / 2 : ℝ) * v i) ∈ solZero U := by
  exact trialPair_admissible U s q v (latticePlateauCutoff_far U a)
    (latticePlateauCutoff_boundary U a) _ _

end

end SquareIce.Analysis.O3CelwideScalarTrial
