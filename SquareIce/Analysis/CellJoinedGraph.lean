import SquareIce.Analysis.CellGrid
import SquareIce.CellMoserConvex

/-!
# The boundary-identified graph of a finite rectangular cell

The two copies in `(qjoin)` agree on the geometric boundary.  We represent the
resulting vertices by one full copy and a second copy of the interior only.
Boundary masses are doubled; interior masses are not.  The positive bonds of
both copies induce a symmetric conductance matrix on this type.

The main generator theorem below is the symmetric (zero-stream) graph input to
`CellMoserConvex.weightedHalfPowerSum_le_generatorPairing`.  It is not claimed
to construct the nonzero-stream `I ± K_g` generator, to prove its masked-rate
bound, or to prove the full Sobolev/Moser iteration `(qmax)`.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- Boundary membership is decidable by finite coordinate comparisons. -/
instance (U : Rect) : DecidablePred (onBoundary U) := by
  intro x
  unfold onBoundary
  infer_instance

/-- The vertices having two representatives before the `(qjoin)` boundary
identification. -/
abbrev Interior (U : Rect) := {x : Vertex U // ¬ onBoundary U x}

/-- One common copy at the boundary and two copies at every interior vertex. -/
abbrev JoinedVertex (U : Rect) := Vertex U ⊕ Interior U

instance (U : Rect) : Fintype (Interior U) := Subtype.fintype _
instance (U : Rect) : DecidableEq (Interior U) := inferInstance
instance (U : Rect) : Fintype (JoinedVertex U) := inferInstance
instance (U : Rect) : DecidableEq (JoinedVertex U) := inferInstance

/-- Embed either copy in the boundary-identified vertex type.  `false` is the
full (minus) copy and `true` is the second (plus) copy. -/
def copyVertex (U : Rect) (s : Bool) (x : Vertex U) : JoinedVertex U :=
  if s then (if hx : onBoundary U x then Sum.inl x else Sum.inr ⟨x, hx⟩)
  else Sum.inl x

/-- The exact joined mass: twice `w_U(x)` on the boundary and `w_U(x)` in the
interior.  There is no scalar or isotropic approximation here. -/
def joinedWeight (U : Rect) : JoinedVertex U → ℝ
  | Sum.inl x => if onBoundary U x then 2 * vertexWeight U x else vertexWeight U x
  | Sum.inr x => vertexWeight U x.1

lemma joinedWeight_pos (U : Rect) (z : JoinedVertex U) : 0 < joinedWeight U z := by
  cases z with
  | inl x =>
      by_cases hx : onBoundary U x <;>
        simp [joinedWeight, hx, vertexWeight_pos]
  | inr x => exact vertexWeight_pos U x.1

lemma joinedWeight_ne_zero (U : Rect) (z : JoinedVertex U) : joinedWeight U z ≠ 0 :=
  (joinedWeight_pos U z).ne'

/-- Split off the second-copy mass as an ordinary sum over all old vertices. -/
lemma sum_interior_weight (U : Rect) :
    (∑ x : Interior U, vertexWeight U x.1) =
      ∑ x : Vertex U, if ¬ onBoundary U x then vertexWeight U x else 0 := by
  classical
  let s : Finset (Vertex U) := Finset.univ.filter (fun x => ¬ onBoundary U x)
  have hs : ∀ x : Vertex U, x ∈ s ↔ ¬ onBoundary U x := by
    intro x
    simp [s]
  have h := Finset.sum_subtype (F := inferInstanceAs (Fintype (Interior U)))
    s hs (vertexWeight U)
  simpa only [s, Finset.sum_filter, Finset.sum_const_zero] using h.symm

/-- The joined mass is exactly twice the original cell mass.  In particular,
its total is `2 |U|`, the normalization stated below `(qjoin)`. -/
theorem total_joinedWeight (U : Rect) :
    (∑ z : JoinedVertex U, joinedWeight U z) = 2 * area U := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [joinedWeight]
  rw [sum_interior_weight]
  calc
    (∑ x : Vertex U, if onBoundary U x then 2 * vertexWeight U x else vertexWeight U x) +
          (∑ x : Vertex U, if ¬ onBoundary U x then vertexWeight U x else 0) =
        ∑ x : Vertex U,
          ((if onBoundary U x then 2 * vertexWeight U x else vertexWeight U x) +
            (if ¬ onBoundary U x then vertexWeight U x else 0)) := by
              rw [Finset.sum_add_distrib]
    _ = ∑ x : Vertex U, 2 * vertexWeight U x := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : onBoundary U x
      · simp [hx]
      · simp [hx]
        ring
    _ = 2 * area U := by
      rw [← Finset.mul_sum, total_vertexWeight]

/-- Boundary agreement is the sole compatibility condition on a pair. -/
def BoundaryAgree (U : Rect) (fminus fplus : Vertex U → ℝ) : Prop :=
  ∀ x, onBoundary U x → fminus x = fplus x

/-- Turn a boundary-compatible pair into a function on the joined graph. -/
def pairToJoined (U : Rect) (fminus fplus : Vertex U → ℝ) : JoinedVertex U → ℝ
  | Sum.inl x => fminus x
  | Sum.inr x => fplus x.1

@[simp] lemma pairToJoined_copy_false (U : Rect) (fminus fplus : Vertex U → ℝ)
    (x : Vertex U) :
    pairToJoined U fminus fplus (copyVertex U false x) = fminus x := rfl

lemma pairToJoined_copy_true (U : Rect) {fminus fplus : Vertex U → ℝ}
    (h : BoundaryAgree U fminus fplus) (x : Vertex U) :
    pairToJoined U fminus fplus (copyVertex U true x) = fplus x := by
  by_cases hx : onBoundary U x
  · simp [copyVertex, pairToJoined, hx, h x hx]
  · simp [copyVertex, pairToJoined, hx]

/-- The second-copy values of an arbitrary joined function, extended back to
its common boundary representative. -/
def splitPlus (U : Rect) (f : JoinedVertex U → ℝ) (x : Vertex U) : ℝ :=
  if hx : ¬ onBoundary U x then f (Sum.inr ⟨x, hx⟩) else f (Sum.inl x)

lemma boundaryAgree_splits (U : Rect) (f : JoinedVertex U → ℝ) :
    BoundaryAgree U (fun x => f (Sum.inl x)) (splitPlus U f) := by
  intro x hx
  simp [splitPlus, hx]

/-- Every joined function has a boundary-compatible pair representation. -/
theorem exists_boundaryAgree_pair (U : Rect) (f : JoinedVertex U → ℝ) :
    ∃ fminus fplus : Vertex U → ℝ, BoundaryAgree U fminus fplus ∧
      pairToJoined U fminus fplus = f := by
  refine ⟨fun x => f (Sum.inl x), splitPlus U f, boundaryAgree_splits U f, ?_⟩
  funext z
  cases z with
  | inl x => rfl
  | inr x => simp [pairToJoined, splitPlus, x.2]

/-- The pair representation is unique when both pairs obey boundary agreement. -/
theorem pairToJoined_injective (U : Rect) {fminus fplus gminus gplus : Vertex U → ℝ}
    (hf : BoundaryAgree U fminus fplus) (hg : BoundaryAgree U gminus gplus)
    (h : pairToJoined U fminus fplus = pairToJoined U gminus gplus) :
    fminus = gminus ∧ fplus = gplus := by
  have hminus : fminus = gminus := by
    funext x
    exact congrFun h (Sum.inl x)
  refine ⟨hminus, ?_⟩
  funext x
  by_cases hx : onBoundary U x
  · rw [← hf x hx, ← hg x hx, hminus]
  · exact congrFun h (Sum.inr ⟨x, hx⟩)

/-- The two endpoints of a positive cell bond, in gradient order. -/
def leftEndpoint (U : Rect) : Edge U → Vertex U
  | Sum.inl e => (e.1.castSucc, e.2)
  | Sum.inr e => (e.1, e.2.castSucc)

def rightEndpoint (U : Rect) : Edge U → Vertex U
  | Sum.inl e => (e.1.succ, e.2)
  | Sum.inr e => (e.1, e.2.succ)

@[simp] lemma gradient_eq_endpoints (U : Rect) (f : Vertex U → ℝ) (e : Edge U) :
    gradient U f e = f (rightEndpoint U e) - f (leftEndpoint U e) := by
  cases e <;> rfl

/-- The indicator of the two orientations of an unordered bond. -/
def bondIndicator {ι : Type*} [DecidableEq ι] (a b x y : ι) : ℝ :=
  if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0

lemma bondIndicator_comm {ι : Type*} [DecidableEq ι] (a b x y : ι) :
    bondIndicator a b x y = bondIndicator a b y x := by
  by_cases hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · have hyx : (y = a ∧ x = b) ∨ (y = b ∧ x = a) := by tauto
    simp [bondIndicator, hxy, hyx]
  · have hyx : ¬ ((y = a ∧ x = b) ∨ (y = b ∧ x = a)) := by tauto
    simp [bondIndicator, hxy, hyx]

lemma bondIndicator_nonneg {ι : Type*} [DecidableEq ι] (a b x y : ι) :
    0 ≤ bondIndicator a b x y := by
  unfold bondIndicator
  split <;> norm_num

/-- One ordered orientation of a bond. -/
def orderedBondIndicator {ι : Type*} [DecidableEq ι] (a b x y : ι) : ℝ :=
  if x = a ∧ y = b then 1 else 0

lemma sum_orderedBondIndicator_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (F : ι → ι → ℝ) :
    (∑ x, ∑ y, orderedBondIndicator a b x y * F x y) = F a b := by
  classical
  calc
    (∑ x, ∑ y, orderedBondIndicator a b x y * F x y) =
        ∑ y, orderedBondIndicator a b a y * F a y := by
      apply Finset.sum_eq_single a
      · intro x _ hxa
        apply Finset.sum_eq_zero
        intro y _
        simp [orderedBondIndicator, hxa]
      · simp
    _ = orderedBondIndicator a b a b * F a b := by
      apply Finset.sum_eq_single b
      · intro y _ hyb
        simp [orderedBondIndicator, hyb]
      · simp
    _ = F a b := by simp [orderedBondIndicator]

/-- A symmetric matrix with zero diagonal has its complete matrix sum equal to
twice its unordered-bond sum. -/
lemma sum_bondIndicator_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (F : ι → ι → ℝ) (hF : ∀ x, F x x = 0) :
    (∑ x, ∑ y, bondIndicator a b x y * F x y) = F a b + F b a := by
  classical
  by_cases hab : a = b
  · subst b
    have hzero : ∀ x y : ι, bondIndicator a a x y * F x y = 0 := by
      intro x y
      by_cases hxy : x = a ∧ y = a
      · rcases hxy with ⟨rfl, rfl⟩
        simp [hF]
      · have hor : ¬ ((x = a ∧ y = a) ∨ (x = a ∧ y = a)) := by simpa using hxy
        simp only [bondIndicator, hor, if_false, zero_mul]
    simp_rw [hzero]
    simp [hF]
  · have hind : ∀ x y : ι, bondIndicator a b x y * F x y =
        orderedBondIndicator a b x y * F x y +
          orderedBondIndicator b a x y * F x y := by
      intro x y
      by_cases h1 : x = a ∧ y = b
      · by_cases h2 : x = b ∧ y = a
        · rcases h1 with ⟨rfl, rfl⟩
          exact (hab h2.1).elim
        · unfold bondIndicator orderedBondIndicator
          rw [if_pos (Or.inl h1), if_pos h1, if_neg h2]
          ring
      · by_cases h2 : x = b ∧ y = a
        · unfold bondIndicator orderedBondIndicator
          rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]
          ring
        · unfold bondIndicator orderedBondIndicator
          rw [if_neg (by tauto), if_neg h1, if_neg h2]
          ring
    simp_rw [hind]
    simp only [Finset.sum_add_distrib]
    rw [sum_orderedBondIndicator_mul, sum_orderedBondIndicator_mul]

/-- Exact two-copy, positive-bond conductance on the joined cell.  Multiple
bonds, including the two copies of a completely boundary bond, are summed. -/
def joinedConductance (U : Rect) (x y : JoinedVertex U) : ℝ :=
  ∑ z : Bool × Edge U, edgeWeight U z.2 *
    bondIndicator
      (copyVertex U z.1 (leftEndpoint U z.2))
      (copyVertex U z.1 (rightEndpoint U z.2)) x y

lemma joinedConductance_comm (U : Rect) (x y : JoinedVertex U) :
    joinedConductance U x y = joinedConductance U y x := by
  unfold joinedConductance
  apply Finset.sum_congr rfl
  intro z _
  rw [bondIndicator_comm]

lemma joinedConductance_nonneg (U : Rect) (x y : JoinedVertex U) :
    0 ≤ joinedConductance U x y := by
  unfold joinedConductance
  apply Finset.sum_nonneg
  intro z _
  exact mul_nonneg (edgeWeight_pos U z.2).le (bondIndicator_nonneg _ _ _ _)

/-! A standard conductance generator, stated explicitly so that its row and
weighted-column identities can be checked rather than inferred from symmetry
of an unweighted matrix. -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def offDiagRate (m : ι → ℝ) (c : ι → ι → ℝ) (x y : ι) : ℝ :=
  if x = y then 0 else (m x)⁻¹ * c x y

def conductanceGenerator (m : ι → ℝ) (c : ι → ι → ℝ) (x y : ι) : ℝ :=
  if x = y then -∑ z, offDiagRate m c x z else offDiagRate m c x y

def massConductance (_m : ι → ℝ) (c : ι → ι → ℝ) (x y : ι) : ℝ :=
  if x = y then 0 else c x y

lemma conductanceGenerator_apply (m : ι → ℝ) (c : ι → ι → ℝ) (x y : ι) :
    conductanceGenerator m c x y = offDiagRate m c x y -
      if x = y then ∑ z, offDiagRate m c x z else 0 := by
  by_cases hxy : x = y <;> simp [conductanceGenerator, offDiagRate, hxy]

lemma conductanceGenerator_row (m : ι → ℝ) (c : ι → ι → ℝ) (x : ι) :
    (∑ y, conductanceGenerator m c x y) = 0 := by
  simp_rw [conductanceGenerator_apply]
  rw [Finset.sum_sub_distrib]
  simp

omit [Fintype ι] in
lemma mass_mul_offDiagRate (m : ι → ℝ) (c : ι → ι → ℝ)
    (hm : ∀ x, m x ≠ 0) (x y : ι) :
    m x * offDiagRate m c x y = massConductance m c x y := by
  by_cases hxy : x = y <;> simp [offDiagRate, massConductance, hxy, hm x]

lemma mass_mul_conductanceGenerator (m : ι → ℝ) (c : ι → ι → ℝ)
    (hm : ∀ x, m x ≠ 0) (x y : ι) :
    m x * conductanceGenerator m c x y = massConductance m c x y -
      if x = y then ∑ z, massConductance m c x z else 0 := by
  by_cases hxy : x = y
  · subst y
    simp only [conductanceGenerator, massConductance, if_true]
    rw [mul_neg, Finset.mul_sum]
    simp only [zero_sub, neg_inj]
    apply Finset.sum_congr rfl
    intro z _
    exact mass_mul_offDiagRate m c hm x z
  · simp [conductanceGenerator, hxy, massConductance,
      mass_mul_offDiagRate m c hm]

lemma conductanceGenerator_col (m : ι → ℝ) (c : ι → ι → ℝ)
    (hm : ∀ x, m x ≠ 0) (hc : ∀ x y, c x y = c y x) (y : ι) :
    (∑ x, m x * conductanceGenerator m c x y) = 0 := by
  have hcond : ∀ x z, massConductance m c x z = massConductance m c z x := by
    intro x z
    by_cases hxz : x = z
    · simp [massConductance, hxz]
    · simp [massConductance, hxz, Ne.symm hxz, hc]
  simp_rw [mass_mul_conductanceGenerator m c hm]
  rw [Finset.sum_sub_distrib]
  have hdiag : (∑ x, if x = y then ∑ z, massConductance m c x z else 0) =
      ∑ z, massConductance m c y z := by simp
  rw [hdiag]
  have hsum : (∑ x, massConductance m c x y) = ∑ z, massConductance m c y z := by
    apply Finset.sum_congr rfl
    intro x _
    exact hcond x y
  rw [hsum, sub_self]

lemma conductanceGenerator_offDiag_nonneg (m : ι → ℝ) (c : ι → ι → ℝ)
    (hm : ∀ x, 0 < m x) (hc : ∀ x y, 0 ≤ c x y)
    (x y : ι) (hxy : x ≠ y) :
    0 ≤ conductanceGenerator m c x y := by
  simp only [conductanceGenerator, hxy, ↓reduceIte, offDiagRate]
  exact mul_nonneg (inv_nonneg.mpr (hm x).le) (hc x y)

/-- The actual symmetric joined-cell generator on both copies of every positive
bond. -/
def joinedGenerator (U : Rect) : JoinedVertex U → JoinedVertex U → ℝ :=
  conductanceGenerator (joinedWeight U) (joinedConductance U)

lemma joinedGenerator_row (U : Rect) (x : JoinedVertex U) :
    (∑ y, joinedGenerator U x y) = 0 :=
  conductanceGenerator_row _ _ _

lemma joinedGenerator_col (U : Rect) (y : JoinedVertex U) :
    (∑ x, joinedWeight U x * joinedGenerator U x y) = 0 :=
  conductanceGenerator_col _ _ (joinedWeight_ne_zero U) (joinedConductance_comm U) y

lemma joinedGenerator_offDiag_nonneg (U : Rect) (x y : JoinedVertex U)
    (hxy : x ≠ y) : 0 ≤ joinedGenerator U x y :=
  conductanceGenerator_offDiag_nonneg _ _ (joinedWeight_pos U)
    (joinedConductance_nonneg U) x y hxy

/-- The even-power convex-test inequality on the actual joined rectangular
cell.  The matrix in the conclusion retains every copy and every positive-bond
weight through `joinedConductance`; no rates have been discarded. -/
theorem joined_weightedHalfPowerSum_le_generatorPairing (U : Rect)
    (n : ℕ) {b : ℝ} (hb : 0 < b) (f : JoinedVertex U → ℝ) :
    weightedHalfPowerSum n b (joinedWeight U) (offDiag (joinedGenerator U)) f ≤
      -∑ x, joinedWeight U x * phiDeriv n b (f x) *
        generatorIncrement (joinedGenerator U) f x := by
  exact weightedHalfPowerSum_le_generatorPairing n hb (joinedWeight U)
    (joinedGenerator U) (fun x => (joinedWeight_pos U x).le)
    (joinedGenerator_offDiag_nonneg U) (joinedGenerator_row U)
    (joinedGenerator_col U) f

lemma offDiag_joinedGenerator (U : Rect) (x y : JoinedVertex U) :
    offDiag (joinedGenerator U) x y =
      offDiagRate (joinedWeight U) (joinedConductance U) x y := by
  by_cases hxy : x = y <;>
    simp [offDiag, joinedGenerator, conductanceGenerator, offDiagRate, hxy]

/-- The literal weighted sum over both copies of all positive cell bonds. -/
def bondHalfPowerSum (U : Rect) (n : ℕ) (b : ℝ) (f : JoinedVertex U → ℝ) : ℝ :=
  ∑ z : Bool × Edge U, edgeWeight U z.2 *
    halfPowerIncrementSq n b
      (f (copyVertex U z.1 (rightEndpoint U z.2)))
      (f (copyVertex U z.1 (leftEndpoint U z.2)))

lemma halfPowerIncrementSq_comm (n : ℕ) (b s t : ℝ) :
    halfPowerIncrementSq n b s t = halfPowerIncrementSq n b t s := by
  unfold halfPowerIncrementSq
  ring

lemma massConductance_mul_halfPowerIncrementSq (U : Rect) (n : ℕ) (b : ℝ)
    (f : JoinedVertex U → ℝ) (x y : JoinedVertex U) :
    massConductance (joinedWeight U) (joinedConductance U) x y *
        halfPowerIncrementSq n b (f y) (f x) =
      ∑ z : Bool × Edge U,
        (edgeWeight U z.2 * bondIndicator
          (copyVertex U z.1 (leftEndpoint U z.2))
          (copyVertex U z.1 (rightEndpoint U z.2)) x y) *
          halfPowerIncrementSq n b (f y) (f x) := by
  by_cases hxy : x = y
  · subst y
    simp [massConductance, halfPowerIncrementSq]
  · simp [massConductance, hxy, joinedConductance, Finset.sum_mul]

/-- Exact conversion from the generator matrix to the two-copy positive-bond
sum.  No boundary term is dropped: boundary bonds from the two copies appear
as two summands in `bondHalfPowerSum`. -/
theorem weightedHalfPowerSum_joined_eq_two_bondHalfPowerSum (U : Rect)
    (n : ℕ) (b : ℝ) (f : JoinedVertex U → ℝ) :
    weightedHalfPowerSum n b (joinedWeight U) (offDiag (joinedGenerator U)) f =
      2 * bondHalfPowerSum U n b f := by
  rw [bondHalfPowerSum, Finset.mul_sum]
  unfold weightedHalfPowerSum
  simp_rw [offDiag_joinedGenerator,
    mass_mul_offDiagRate _ _ (joinedWeight_ne_zero U),
    massConductance_mul_halfPowerIncrementSq]
  calc
    (∑ x, ∑ y, ∑ z : Bool × Edge U,
        (edgeWeight U z.2 * bondIndicator
          (copyVertex U z.1 (leftEndpoint U z.2))
          (copyVertex U z.1 (rightEndpoint U z.2)) x y) *
          halfPowerIncrementSq n b (f y) (f x)) =
        ∑ z : Bool × Edge U, ∑ x, ∑ y,
          (edgeWeight U z.2 * bondIndicator
            (copyVertex U z.1 (leftEndpoint U z.2))
            (copyVertex U z.1 (rightEndpoint U z.2)) x y) *
            halfPowerIncrementSq n b (f y) (f x) := by
      calc
        _ = ∑ x, ∑ z : Bool × Edge U, ∑ y,
            (edgeWeight U z.2 * bondIndicator
              (copyVertex U z.1 (leftEndpoint U z.2))
              (copyVertex U z.1 (rightEndpoint U z.2)) x y) *
              halfPowerIncrementSq n b (f y) (f x) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      let a := copyVertex U z.1 (leftEndpoint U z.2)
      let c := copyVertex U z.1 (rightEndpoint U z.2)
      let F : JoinedVertex U → JoinedVertex U → ℝ :=
        fun x y => halfPowerIncrementSq n b (f y) (f x)
      have hF : ∀ x, F x x = 0 := by
        intro x
        simp [F, halfPowerIncrementSq]
      calc
        (∑ x, ∑ y, (edgeWeight U z.2 * bondIndicator a c x y) * F x y) =
            edgeWeight U z.2 * ∑ x, ∑ y, bondIndicator a c x y * F x y := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
        _ = edgeWeight U z.2 * (F a c + F c a) := by
          rw [sum_bondIndicator_mul a c F hF]
        _ = 2 * (edgeWeight U z.2 * F a c) := by
          rw [show F c a = F a c by
            exact halfPowerIncrementSq_comm n b (f a) (f c)]
          ring
        _ = 2 * (edgeWeight U z.2 *
            halfPowerIncrementSq n b
              (f (copyVertex U z.1 (rightEndpoint U z.2)))
              (f (copyVertex U z.1 (leftEndpoint U z.2)))) := by rfl

/-- The positive-bond form of the joined-cell convex-test estimate.  The
generator pairing still contains the literal doubled boundary masses; the left
side is exactly two copies of the original weighted bond sum. -/
theorem two_bondHalfPowerSum_le_generatorPairing (U : Rect)
    (n : ℕ) {b : ℝ} (hb : 0 < b) (f : JoinedVertex U → ℝ) :
    2 * bondHalfPowerSum U n b f ≤
      -∑ x, joinedWeight U x * phiDeriv n b (f x) *
        generatorIncrement (joinedGenerator U) f x := by
  rw [← weightedHalfPowerSum_joined_eq_two_bondHalfPowerSum]
  exact joined_weightedHalfPowerSum_le_generatorPairing U n hb f

/-! ## A concrete nondegenerate two-by-two cell -/

/-- The two-by-two rectangular cell, constructed here without importing any
counterexample or response module. -/
def rect22 : Rect where
  m := 2
  n := 2
  hm := by norm_num
  hn := by norm_num

def corner22 : Vertex rect22 := (0, 0)
def center22 : Vertex rect22 := (1, 1)

lemma not_onBoundary_center22 : ¬ onBoundary rect22 center22 := by
  norm_num [onBoundary, rect22, center22]

def interiorCenter22 : Interior rect22 := ⟨center22, not_onBoundary_center22⟩

lemma interior22_eq_center (x : Interior rect22) : x = interiorCenter22 := by
  rcases x with ⟨⟨i, j⟩, hi⟩
  apply Subtype.ext
  fin_cases i <;> fin_cases j <;>
    first | rfl | (simp [onBoundary, rect22] at hi)

lemma card_interior22 : Fintype.card (Interior rect22) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨interiorCenter22, interior22_eq_center⟩

/-- The concrete joined graph has nine common representatives and one extra
interior representative, not a zero-mass dummy vertex. -/
theorem card_joinedVertex22 : Fintype.card (JoinedVertex rect22) = 10 := by
  rw [Fintype.card_sum, card_interior22]
  norm_num [rect22]

theorem total_joinedWeight22 :
    (∑ z : JoinedVertex rect22, joinedWeight rect22 z) = 8 := by
  rw [total_joinedWeight]
  norm_num [area, rect22]

/-- The corner's two copies are literally the same joined vertex and its
corner weight `1/4` is doubled to `1/2`. -/
theorem joinedWeight22_corner :
    joinedWeight rect22 (copyVertex rect22 false corner22) = 1 / 2 := by
  norm_num [copyVertex, joinedWeight, vertexWeight, coordWeight,
    corner22, onBoundary, rect22]

theorem copyVertex22_boundary :
    copyVertex rect22 false corner22 = copyVertex rect22 true corner22 := by
  norm_num [copyVertex, onBoundary, rect22, corner22]

/-- The two copies of the central vertex remain distinct. -/
theorem copyVertex22_interior_ne :
    copyVertex rect22 false center22 ≠ copyVertex rect22 true center22 := by
  simp [copyVertex, onBoundary, rect22, center22]

end

end SquareIce.CellGrid.Rect
