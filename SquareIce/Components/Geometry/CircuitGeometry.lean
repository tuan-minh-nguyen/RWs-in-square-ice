import SquareIce.Components.Geometry.DualFill

/-!
# Actual signed agreement circuits and their rectangle geometry

Finite paths are lists of selected faces whose consecutive entries are actual
agreement diagonals of the normalized square-ice height.  No circuit tail is
postulated.  We prove the elementary deterministic facts used in the crossing
construction: constant height on a path, disjointness of opposite-sign paths,
and the exact rectangle containment/arithmetic at scale `t`.
-/

open Classical
namespace SquareIce

open Components

/-- A finite path in the selected-spin-`κ` agreement graph. -/
def SignedAgreementPath (h : ℤ × ℤ → ℤ) (κ : ℤ) (γ : List (ℤ × ℤ)) : Prop :=
  γ.Forall (fun u => EvenFace u ∧ evenSpin h u = κ) ∧
    γ.IsChain (AgreementDiagonal h)

/-- A self-avoiding signed agreement circuit, represented as a closed list.
The repeated closing vertex is the only repetition (`dropLast` is nodup). -/
def SignedAgreementCircuit (h : ℤ × ℤ → ℤ) (κ : ℤ) (γ : List (ℤ × ℤ)) : Prop :=
  SignedAgreementPath h κ γ ∧ γ.head? = γ.getLast? ∧
    γ.dropLast.Nodup ∧ 5 ≤ γ.length

lemma SignedAgreementCircuit.path {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) : SignedAgreementPath h κ γ := C.1

@[simp] lemma evenSpin_mem_signedAgreementPath {h : ℤ × ℤ → ℤ} {κ : ℤ}
    {γ : List (ℤ × ℤ)} (hp : SignedAgreementPath h κ γ)
    {u : ℤ × ℤ} (hu : u ∈ γ) : evenSpin h u = κ :=
  (List.forall_iff_forall_mem.mp hp.1 u hu).2

lemma evenFace_mem_signedAgreementPath {h : ℤ × ℤ → ℤ} {κ : ℤ}
    {γ : List (ℤ × ℤ)} (hp : SignedAgreementPath h κ γ)
    {u : ℤ × ℤ} (hu : u ∈ γ) : EvenFace u :=
  (List.forall_iff_forall_mem.mp hp.1 u hu).1

lemma agreementDiagonal_adjacent_signedAgreementPath {h : ℤ × ℤ → ℤ} {κ : ℤ}
    {γ : List (ℤ × ℤ)} (hp : SignedAgreementPath h κ γ) :
    γ.IsChain (AgreementDiagonal h) := hp.2

/-- A signed circuit only depends on the spins of its vertices. -/
lemma SignedAgreementCircuit.of_evenSpin_eq
    {h g : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ)
    (heq : ∀ z ∈ γ, EvenFace z → evenSpin g z = evenSpin h z) :
    SignedAgreementCircuit g κ γ := by
  have hspin (z : ℤ × ℤ) (hz : z ∈ γ) : evenSpin g z = κ :=
    (heq z hz (evenFace_mem_signedAgreementPath C.path hz)).trans
      (evenSpin_mem_signedAgreementPath C.path hz)
  refine ⟨⟨?_, ?_⟩, C.2⟩
  · exact List.forall_iff_forall_mem.mpr fun z hz =>
      ⟨evenFace_mem_signedAgreementPath C.path hz, hspin z hz⟩
  · apply C.path.2.imp_of_mem_imp
    intro u v hu hv huv
    exact ⟨huv.1, huv.2.1, (hspin u hu).trans (hspin v hv).symm⟩

/-- Fixing the heights on the union of two circuits preserves both signs. -/
lemma SignedAgreementCircuit.pair_of_height_eq
    {h g : ℤ × ℤ → ℤ} {σ τ : ℤ} {γ δ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h σ γ) (D : SignedAgreementCircuit h τ δ)
    (heq : ∀ z ∈ γ.toFinset ∪ δ.toFinset, g z = h z) :
    SignedAgreementCircuit g σ γ ∧ SignedAgreementCircuit g τ δ := by
  constructor
  · apply C.of_evenSpin_eq
    intro z hz _
    simp only [evenSpin]
    rw [heq z (Finset.mem_union.mpr (.inl (List.mem_toFinset.mpr hz)))]
  · apply D.of_evenSpin_eq
    intro z hz _
    simp only [evenSpin]
    rw [heq z (Finset.mem_union.mpr (.inr (List.mem_toFinset.mpr hz)))]

/-- Opposite-sign agreement paths cannot share a selected face. -/
theorem disjoint_signedAgreementPath_one_neg_one {h : ℤ × ℤ → ℤ}
    {γ δ : List (ℤ × ℤ)}
    (hp : SignedAgreementPath h 1 γ) (hq : SignedAgreementPath h (-1) δ) :
    γ.Disjoint δ := by
  rw [List.disjoint_left]
  intro u hu hud
  have hu1 := evenSpin_mem_signedAgreementPath hp hu
  have hu2 := evenSpin_mem_signedAgreementPath hq hud
  rw [hu1] at hu2
  norm_num at hu2

/-- Two opposite-sign circuits are vertex-disjoint. -/
theorem disjoint_signedAgreementCircuit_one_neg_one {h : ℤ × ℤ → ℤ}
    {γ δ : List (ℤ × ℤ)}
    (hp : SignedAgreementCircuit h 1 γ)
    (hq : SignedAgreementCircuit h (-1) δ) : γ.Disjoint δ :=
  disjoint_signedAgreementPath_one_neg_one hp.path hq.path

/-- Height is constant along an actual agreement chain.  This is stronger
than constancy of the period-two selected spin. -/
theorem height_eq_head_of_mem_signedAgreementPath {h : ℤ × ℤ → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {κ : ℤ} {γ : List (ℤ × ℤ)}
    (hp : SignedAgreementPath h κ γ) (hne : γ ≠ [])
    {u : ℤ × ℤ} (hu : u ∈ γ) : h u = h (γ.head hne) := by
  have carries : ∀ ⦃x y : ℤ × ℤ⦄, AgreementDiagonal h x y →
      h x = h (γ.head hne) → h y = h (γ.head hne) := by
    intro x y hxy hx
    have heq := (evenSpin_eq_iff_height_eq h0 hh hxy.1 hxy.2.1).mp hxy.2.2
    exact heq.trans hx
  exact hp.2.induction (fun z => h z = h (γ.head hne)) γ carries
    (fun _ => rfl) u hu

theorem height_eq_of_mem_signedAgreementPath {h : ℤ × ℤ → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {κ : ℤ} {γ : List (ℤ × ℤ)}
    (hp : SignedAgreementPath h κ γ) (hne : γ ≠ [])
    {u v : ℤ × ℤ} (hu : u ∈ γ) (hv : v ∈ γ) : h u = h v := by
  rw [height_eq_head_of_mem_signedAgreementPath h0 hh hp hne hu,
    height_eq_head_of_mem_signedAgreementPath h0 hh hp hne hv]

/-- The natural-number parameter `n = floor(t/8)` in the four rectangles. -/
noncomputable def crossingN (t : ℝ) : ℕ := ⌊t / 8⌋₊

lemma cast_crossingN_le {t : ℝ} (ht : 0 ≤ t) :
    (crossingN t : ℝ) ≤ t / 8 := by
  exact Nat.floor_le (div_nonneg ht (by norm_num))

lemma two_t_le_twentyFour_crossingN {t : ℝ} (ht : 32 ≤ t) :
    2 * t ≤ 24 * (crossingN t : ℝ) := by
  have hf := Nat.lt_floor_add_one (t / 8)
  change t / 8 < (crossingN t : ℝ) + 1 at hf
  nlinarith

lemma twentyFour_crossingN_le_three_t {t : ℝ} (ht : 0 ≤ t) :
    24 * (crossingN t : ℝ) ≤ 3 * t := by
  have hf := cast_crossingN_le ht
  nlinarith

/-- A translated axis-parallel rectangle in the continuum plane. -/
def translatedRectangle (x : ℤ × ℤ) (a b c d : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (integerToPlane x + (a, c)) (integerToPlane x + (b, d))

/-- The east rectangle `[n,2n] × [-24n,24n]`. -/
def crossingRectangleE (x : ℤ × ℤ) (n : ℕ) : Set (ℝ × ℝ) :=
  translatedRectangle x n (2 * n) (-24 * n) (24 * n)

/-- The four rectangles in the paper, rotated successively by ninety degrees. -/
def crossingRectangle (x : ℤ × ℤ) (n : ℕ) : Fin 4 → Set (ℝ × ℝ)
  | 0 => crossingRectangleE x n
  | 1 => translatedRectangle x (-24 * n) (24 * n) n (2 * n)
  | 2 => translatedRectangle x (-2 * n) (-n) (-24 * n) (24 * n)
  | 3 => translatedRectangle x (-24 * n) (24 * n) (-2 * n) (-n)

lemma mem_translatedRectangle {x : ℤ × ℤ} {p : ℝ × ℝ} {a b c d : ℝ} :
    p ∈ translatedRectangle x a b c d ↔
      ((x.1 : ℝ) + a ≤ p.1 ∧ p.1 ≤ (x.1 : ℝ) + b) ∧
      ((x.2 : ℝ) + c ≤ p.2 ∧ p.2 ≤ (x.2 : ℝ) + d) := by
  simp only [translatedRectangle, Set.mem_Icc, Prod.le_def, Prod.fst_add,
    Prod.snd_add, integerToPlane]
  tauto

/-- Every point of every crossing rectangle has both coordinate displacements
bounded by `24n`. -/
lemma abs_coordinate_sub_le_of_mem_crossingRectangle {x : ℤ × ℤ}
    {p : ℝ × ℝ} {n : ℕ} {d : Fin 4}
    (hp : p ∈ crossingRectangle x n d) :
    |p.1 - (x.1 : ℝ)| ≤ 24 * (n : ℝ) ∧
      |p.2 - (x.2 : ℝ)| ≤ 24 * (n : ℝ) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  fin_cases d <;>
    simp only [crossingRectangle, crossingRectangleE, mem_translatedRectangle] at hp <;>
    rcases hp with ⟨⟨h1l, h1u⟩, h2l, h2u⟩ <;>
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith

theorem crossingRectangle_subset_closedBall {x : ℤ × ℤ} {n : ℕ} {d : Fin 4}
    {T : ℝ} (hT : 24 * (n : ℝ) ≤ T) :
    crossingRectangle x n d ⊆ Metric.closedBall (integerToPlane x) T := by
  intro p hp
  rw [Metric.mem_closedBall, Prod.dist_eq]
  simp only [integerToPlane, Real.dist_eq]
  obtain ⟨h1, h2⟩ := abs_coordinate_sub_le_of_mem_crossingRectangle hp
  exact max_le (h1.trans hT) (h2.trans hT)

/-- Exact containment `R_d(x,t) ⊂ Q_{3t}(x)`, with the closed-box convention
used for all metric bounds in this development. -/
theorem crossingRectangle_floor_subset_closedBall {x : ℤ × ℤ} {t : ℝ}
    (ht : 32 ≤ t) (d : Fin 4) :
    crossingRectangle x (crossingN t) d ⊆
      Metric.closedBall (integerToPlane x) (3 * t) :=
  crossingRectangle_subset_closedBall
    (twentyFour_crossingN_le_three_t (by linarith : 0 ≤ t))

/-- The strip width arithmetic used for the two arcs of an external circuit:
at `t ≥ 32`, the long rectangle side `[-24n,24n]` contains `[-2t,2t]`. -/
theorem abs_le_two_t_of_le_twentyFour_crossingN {t a : ℝ} (ht : 32 ≤ t)
    (ha : |a| ≤ 2 * t) : |a| ≤ 24 * (crossingN t : ℝ) :=
  ha.trans (two_t_le_twentyFour_crossingN ht)

end SquareIce
