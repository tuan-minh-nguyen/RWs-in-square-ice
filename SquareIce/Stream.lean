import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Deterministic stream identities on a square torus

This file formalizes the algebraic part of Section 3.4 (stream formulation)
of Tuan-Minh Nguyen's *Superdiffusive invariance principle for random walks
in square ice*. No probabilistic input is assumed.

Vertices and faces are both indexed by `(ZMod n) × (ZMod n)`. The face at
`z` has vertices `z`, `z+e₁`, `z+e₁+e₂`, `z+e₂`, counter-clockwise.
All equalities below are ordinary finite sums. The typeclass assumption
`NeZero n` excludes `ZMod 0 = ℤ`; degenerate positive moduli are allowed.
-/

namespace SquareIce.Stream

open scoped BigOperators Matrix

/-- The vertex (and also face) index set of the square `n × n` torus. -/
abbrev Torus (n : ℕ) := ZMod n × ZMod n

variable {n : ℕ} [NeZero n]

/-- First coordinate unit vector. -/
def e₁ : Torus n := (1, 0)

/-- Second coordinate unit vector. -/
def e₂ : Torus n := (0, 1)

/-- Oriented difference in direction `u`. -/
def δ (u : Torus n) (f : Torus n → ℝ) (z : Torus n) : ℝ :=
  f (z + u) - f z

/-- Translation of a summand does not change its sum over a finite group. -/
lemma sum_add_right (u : Torus n) (F : Torus n → ℝ) :
    ∑ z, F (z + u) = ∑ z, F z :=
  Equiv.sum_comp (Equiv.addRight u) F

/-- The two diagonal differences used in the plaquette Jacobian. -/
def Dplus (f : Torus n → ℝ) (z : Torus n) : ℝ :=
  f (z + e₁ + e₂) - f (z + 0)

/-- The difference between the north-west and south-east vertices. -/
def Dminus (f : Torus n → ℝ) (z : Torus n) : ℝ :=
  f (z + e₂) - f (z + e₁)

/-- The plaquette Jacobian, equation `(plaquette.Jacobian)` in the paper. -/
def jacobian (g f : Torus n → ℝ) (z : Torus n) : ℝ :=
  Dplus g z * Dminus f z - Dminus g z * Dplus f z

omit [NeZero n] in
@[simp] lemma jacobian_self (f : Torus n → ℝ) (z : Torus n) :
    jacobian f f z = 0 := by
  simp only [jacobian]
  ring

omit [NeZero n] in
lemma jacobian_swap (g f : Torus n → ℝ) (z : Torus n) :
    jacobian g f z = -jacobian f g z := by
  simp only [jacobian]
  ring

/-- The paper's vector `p = (1,1,0,0)`. -/
def p : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- The paper's vector `q = (0,1,1,0)`. -/
def q : Fin 4 → ℝ := ![0, 1, 1, 0]

/-- `K₀ = pqᵀ - qpᵀ`, entry by entry. -/
def K₀ : Matrix (Fin 4) (Fin 4) ℝ := fun i j => p i * q j - q i * p j

lemma K₀_transpose : K₀.transpose = -K₀ := by
  ext i j
  simp [K₀, Matrix.transpose_apply]
  ring

/-- The normalizing scalar `2^(-1/2)` in the face gradient. -/
noncomputable def faceScale : ℝ := (Real.sqrt 2)⁻¹

lemma faceScale_sq : faceScale * faceScale = (2 : ℝ)⁻¹ := by
  have hs : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [faceScale, ← mul_inv_rev, hs]

lemma two_mul_faceScale_sq : 2 * faceScale * faceScale = 1 := by
  rw [mul_assoc, faceScale_sq]
  norm_num

/-- The four counter-clockwise edge increments, before normalization. -/
def rawFaceGradient (f : Torus n → ℝ) (z : Torus n) : Fin 4 → ℝ :=
  ![δ e₁ f z, δ e₂ f (z + e₁), -δ e₁ f (z + e₂), -δ e₂ f z]

/-- The normalized face gradient in equation `(face.gradient)`. -/
noncomputable def faceGradient (f : Torus n → ℝ) (z : Torus n) : Fin 4 → ℝ :=
  faceScale • rawFaceGradient f z

/-- Midpoint test function times gradient on a positive bond. -/
def midpointBond (u : Torus n) (g f : Torus n → ℝ) (z : Torus n) : ℝ :=
  (g z + g (z + u)) * δ u f z

/-- The positive horizontal bond attached to a face. -/
def horizontalBond (g f : Torus n → ℝ) (z : Torus n) : ℝ :=
  midpointBond e₁ g f z

/-- The positive vertical bond attached to a face. -/
def verticalBond (g f : Torus n → ℝ) (z : Torus n) : ℝ :=
  midpointBond e₂ g f z

omit [NeZero n] in
/-- Reindexing the four bonds around a face gives its Jacobian. -/
lemma bond_jacobian (g f : Torus n → ℝ) (z : Torus n) :
    horizontalBond g f z - horizontalBond g f (z + e₂) +
      verticalBond g f (z + e₁) - verticalBond g f z = jacobian g f z := by
  simp only [horizontalBond, verticalBond, midpointBond, jacobian, Dplus, Dminus, δ]
  ring

/-- Arrows determined by a periodic height, in the convention `(height)`:
 horizontal is `h(z)-h(z-e₂)` and vertical is `h(z-e₁)-h(z)`. -/
def heightOmega (h : Torus n → ℝ) (z : Torus n) : Fin 2 → ℝ :=
  ![h z - h (z - e₂), h (z - e₁) - h z]

omit [NeZero n] in
/-- Height-derived arrows satisfy the ice rule by telescoping, even before
imposing that their values are `±1`. -/
lemma heightOmega_ice_rule (h : Torus n → ℝ) (x : Torus n) :
    (heightOmega h x 0 - heightOmega h (x - e₁) 0) +
      (heightOmega h x 1 - heightOmega h (x - e₂) 1) = 0 := by
  have hx : x - e₁ - e₂ = x - e₂ - e₁ := by abel
  simp only [heightOmega, Matrix.cons_val_zero, Matrix.cons_val_one, hx]
  ring

/-- Total outgoing jump rate at a vertex. -/
noncomputable def jumpRate (ω : Torus n → Fin 2 → ℝ) (x : Torus n) : ℝ :=
  (1 + ω x 0) / 2 + (1 - ω (x - e₁) 0) / 2 +
    (1 + ω x 1) / 2 + (1 - ω (x - e₂) 1) / 2

omit [NeZero n] in
/-- The height representation gives total jump rate two, as used in the
Poisson-bound part of the paper's Green--Kubo argument. -/
lemma jumpRate_heightOmega (h : Torus n → ℝ) (x : Torus n) :
    jumpRate (heightOmega h) x = 2 := by
  have hi := heightOmega_ice_rule h x
  simp only [jumpRate]
  linear_combination hi / 2

/-- Sum of arrow times midpoint test function times gradient on positive bonds. -/
def arrowCurl (ω : Torus n → Fin 2 → ℝ) (g f : Torus n → ℝ) : ℝ :=
  ∑ z, (ω z 0 * horizontalBond g f z + ω z 1 * verticalBond g f z)

/-- Height times Jacobian is the middle-point curl sum on positive bonds. -/
lemma height_curl_identity (h g f : Torus n → ℝ) :
    arrowCurl (heightOmega h) g f = ∑ z, h z * jacobian g f z := by
  have htop :
      (∑ z, h (z - e₂) * horizontalBond g f z) =
        ∑ z, h z * horizontalBond g f (z + e₂) := by
    symm
    calc
      (∑ z, h z * horizontalBond g f (z + e₂)) =
          ∑ z, h (z + e₂ - e₂) * horizontalBond g f (z + e₂) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [show z + e₂ - e₂ = z by abel]
      _ = ∑ z, h (z - e₂) * horizontalBond g f z :=
        sum_add_right e₂ (fun z => h (z - e₂) * horizontalBond g f z)
  have hright :
      (∑ z, h (z - e₁) * verticalBond g f z) =
        ∑ z, h z * verticalBond g f (z + e₁) := by
    symm
    calc
      (∑ z, h z * verticalBond g f (z + e₁)) =
          ∑ z, h (z + e₁ - e₁) * verticalBond g f (z + e₁) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [show z + e₁ - e₁ = z by abel]
      _ = ∑ z, h (z - e₁) * verticalBond g f z :=
        sum_add_right e₁ (fun z => h (z - e₁) * verticalBond g f z)
  simp only [arrowCurl, heightOmega, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [htop, hright]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [← mul_sub, ← mul_sub, ← mul_add, ← bond_jacobian]
  ring

/-- On a torus the total Jacobian vanishes. -/
lemma sum_jacobian (g f : Torus n → ℝ) : ∑ z, jacobian g f z = 0 := by
  have H := height_curl_identity (fun _ => (1 : ℝ)) g f
  simpa [arrowCurl, heightOmega] using H.symm

/-- Adding a constant to the stream does not change its paired Jacobian sum. -/
lemma jacobian_gauge_invariance (h g f : Torus n → ℝ) (c : ℝ) :
    ∑ z, (h z + c) * jacobian g f z = ∑ z, h z * jacobian g f z := by
  simp only [add_mul, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, sum_jacobian]
  ring

omit [NeZero n] in
/-- The unscaled face-gradient/Jacobian identity. -/
lemma rawFaceGradient_K₀ (g f : Torus n → ℝ) (z : Torus n) :
    rawFaceGradient g z ⬝ᵥ K₀.mulVec (rawFaceGradient f z) = jacobian g f z := by
  simp [rawFaceGradient, K₀, p, q, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, jacobian, Dplus, Dminus, δ] ; ring_nf

omit [NeZero n] in
/-- Equation `(face.Jacobian)`: the factor two compensates both normalizations. -/
lemma faceGradient_K₀ (g f : Torus n → ℝ) (z : Torus n) :
    2 * (faceGradient g z ⬝ᵥ K₀.mulVec (faceGradient f z)) = jacobian g f z := by
  simp only [faceGradient, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  calc
    2 * (faceScale * (faceScale *
        (rawFaceGradient g z ⬝ᵥ K₀.mulVec (rawFaceGradient f z)))) =
      (2 * faceScale * faceScale) *
        (rawFaceGradient g z ⬝ᵥ K₀.mulVec (rawFaceGradient f z)) := by ring
    _ = rawFaceGradient g z ⬝ᵥ K₀.mulVec (rawFaceGradient f z) := by
      rw [two_mul_faceScale_sq, one_mul]
    _ = jacobian g f z := rawFaceGradient_K₀ g f z

omit [NeZero n] in
/-- Pointwise face energy before the `1/2` normalization. -/
lemma rawFaceGradient_dot (g f : Torus n → ℝ) (z : Torus n) :
    rawFaceGradient g z ⬝ᵥ rawFaceGradient f z =
      δ e₁ g z * δ e₁ f z +
      δ e₂ g (z + e₁) * δ e₂ f (z + e₁) +
      δ e₁ g (z + e₂) * δ e₁ f (z + e₂) +
      δ e₂ g z * δ e₂ f z := by
  simp [rawFaceGradient, dotProduct, Fin.sum_univ_four]

omit [NeZero n] in
/-- Twice a normalized face dot product is the unscaled dot product. -/
lemma two_mul_faceGradient_dot (g f : Torus n → ℝ) (z : Torus n) :
    2 * (faceGradient g z ⬝ᵥ faceGradient f z) =
      rawFaceGradient g z ⬝ᵥ rawFaceGradient f z := by
  simp only [faceGradient, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  calc
    2 * (faceScale * (faceScale *
        (rawFaceGradient g z ⬝ᵥ rawFaceGradient f z))) =
      (2 * faceScale * faceScale) *
        (rawFaceGradient g z ⬝ᵥ rawFaceGradient f z) := by ring
    _ = rawFaceGradient g z ⬝ᵥ rawFaceGradient f z := by
      rw [two_mul_faceScale_sq, one_mul]

/-- The Dirichlet form on the two positive edge orientations. -/
def edgeEnergy (g f : Torus n → ℝ) : ℝ :=
  ∑ z, (δ e₁ g z * δ e₁ f z + δ e₂ g z * δ e₂ f z)

/-- Equation `(face.edge.energy)` on the torus. -/
lemma sum_faceGradient_dot (g f : Torus n → ℝ) :
    (∑ z, faceGradient g z ⬝ᵥ faceGradient f z) = edgeEnergy g f := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [Finset.mul_sum]
  simp_rw [two_mul_faceGradient_dot, rawFaceGradient_dot]
  simp only [Finset.sum_add_distrib]
  rw [sum_add_right e₁ (fun z => δ e₂ g z * δ e₂ f z),
    sum_add_right e₂ (fun z => δ e₁ g z * δ e₁ f z)]
  simp only [edgeEnergy, Finset.sum_add_distrib]
  ring

/-- The contribution of one lattice direction to the quenched generator. -/
noncomputable def componentGenerator (u : Torus n) (ω : Torus n → ℝ)
    (f : Torus n → ℝ) (x : Torus n) : ℝ :=
  (1 + ω x) / 2 * (f (x + u) - f x) +
    (1 - ω (x - u)) / 2 * (f (x - u) - f x)

/-- The quenched generator in equation `(quenched.generator)`, on the torus. -/
noncomputable def generator (ω : Torus n → Fin 2 → ℝ) (f : Torus n → ℝ) (x : Torus n) : ℝ :=
  componentGenerator e₁ (fun z => ω z 0) f x +
    componentGenerator e₂ (fun z => ω z 1) f x

/-- Weak form in a single lattice direction. -/
lemma component_weak_form (u : Torus n) (ω : Torus n → ℝ)
    (hω : ∀ x, ω x = 1 ∨ ω x = -1) (g f : Torus n → ℝ) :
    2 * (∑ x, g x * (-componentGenerator u ω f x)) =
      (∑ x, δ u g x * δ u f x) - ∑ x, ω x * midpointBond u g f x := by
  have hback :
      (∑ x, g x * (1 - ω (x - u)) * δ u f (x - u)) =
        ∑ x, g (x + u) * (1 - ω x) * δ u f x := by
    symm
    calc
      (∑ x, g (x + u) * (1 - ω x) * δ u f x) =
          ∑ x, g (x + u) * (1 - ω (x + u - u)) * δ u f (x + u - u) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [show x + u - u = x by abel]
      _ = ∑ x, g x * (1 - ω (x - u)) * δ u f (x - u) :=
        sum_add_right u (fun x => g x * (1 - ω (x - u)) * δ u f (x - u))
  calc
    2 * (∑ x, g x * (-componentGenerator u ω f x)) =
        ∑ x, 2 * (g x * (-componentGenerator u ω f x)) := by rw [Finset.mul_sum]
    _ = ∑ x, (-g x * (1 + ω x) * δ u f x +
          g x * (1 - ω (x - u)) * δ u f (x - u)) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [componentGenerator, δ]
      rw [show x - u + u = x by abel]
      ring
    _ = (∑ x, -g x * (1 + ω x) * δ u f x) +
          ∑ x, g x * (1 - ω (x - u)) * δ u f (x - u) :=
      Finset.sum_add_distrib
    _ = (∑ x, -g x * (1 + ω x) * δ u f x) +
          ∑ x, g (x + u) * (1 - ω x) * δ u f x := by rw [hback]
    _ = ∑ x, (-g x * (1 + ω x) * δ u f x +
          g (x + u) * (1 - ω x) * δ u f x) := Finset.sum_add_distrib.symm
    _ = ∑ x, (δ u g x * δ u f x - ω x * midpointBond u g f x) := by
      apply Finset.sum_congr rfl
      intro x _
      rcases hω x with hx | hx <;> simp [δ, midpointBond, hx] <;> ring
    _ = (∑ x, δ u g x * δ u f x) - ∑ x, ω x * midpointBond u g f x := by
      rw [Finset.sum_sub_distrib]

/-- Equation `(edge.weak.form)` for arbitrary `±1` arrows on the torus. -/
lemma generator_weak_form (ω : Torus n → Fin 2 → ℝ)
    (hω : ∀ z i, ω z i = 1 ∨ ω z i = -1) (g f : Torus n → ℝ) :
    2 * (∑ x, g x * (-generator ω f x)) = edgeEnergy g f - arrowCurl ω g f := by
  have h₁ := component_weak_form e₁ (fun z => ω z 0) (fun z => hω z 0) g f
  have h₂ := component_weak_form e₂ (fun z => ω z 1) (fun z => hω z 1) g f
  calc
    2 * (∑ x, g x * (-generator ω f x)) =
        (2 * ∑ x, g x * (-componentGenerator e₁ (fun z => ω z 0) f x)) +
        (2 * ∑ x, g x * (-componentGenerator e₂ (fun z => ω z 1) f x)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp only [generator]
      ring
    _ = ((∑ x, δ e₁ g x * δ e₁ f x) - ∑ x, ω x 0 * midpointBond e₁ g f x) +
        ((∑ x, δ e₂ g x * δ e₂ f x) - ∑ x, ω x 1 * midpointBond e₂ g f x) := by
      rw [h₁, h₂]
    _ = edgeEnergy g f - arrowCurl ω g f := by
      simp only [edgeEnergy, arrowCurl, horizontalBond, verticalBond,
        Finset.sum_add_distrib]
      ring

/-- Proposition `stream.identity`, with the periodic height determining arrows. -/
lemma stream_identity (h : Torus n → ℝ)
    (hω : ∀ z i, heightOmega h z i = 1 ∨ heightOmega h z i = -1)
    (g f : Torus n → ℝ) :
    2 * (∑ x, g x * (-generator (heightOmega h) f x)) =
      edgeEnergy g f - ∑ z, h z * jacobian g f z := by
  rw [generator_weak_form (heightOmega h) hω, height_curl_identity]

/-- Diagonalizing the weak form removes its Jacobian term. -/
lemma stream_identity_self (h : Torus n → ℝ)
    (hω : ∀ z i, heightOmega h z i = 1 ∨ heightOmega h z i = -1)
    (f : Torus n → ℝ) :
    2 * (∑ x, f x * (-generator (heightOmega h) f x)) = edgeEnergy f f := by
  rw [stream_identity h hω]
  simp

/-- The paper's skew matrix `K_h(z) = -2h(z)K₀`. -/
def localSkewMatrix (h : Torus n → ℝ) (z : Torus n) : Matrix (Fin 4) (Fin 4) ℝ :=
  (-2 * h z) • K₀

/-- The local non-symmetric stream matrix `I₄ + K_h`. -/
def localStreamMatrix (h : Torus n → ℝ) (z : Torus n) : Matrix (Fin 4) (Fin 4) ℝ :=
  1 + localSkewMatrix h z

omit [NeZero n] in
/-- Pointwise action of `I₄ + K_h` in the face coordinates. -/
lemma localStreamMatrix_action (h g f : Torus n → ℝ) (z : Torus n) :
    faceGradient g z ⬝ᵥ (localStreamMatrix h z).mulVec (faceGradient f z) =
      faceGradient g z ⬝ᵥ faceGradient f z - h z * jacobian g f z := by
  simp only [localStreamMatrix, localSkewMatrix, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  calc
    faceGradient g z ⬝ᵥ faceGradient f z +
        -2 * h z * (faceGradient g z ⬝ᵥ K₀.mulVec (faceGradient f z)) =
      faceGradient g z ⬝ᵥ faceGradient f z - h z *
        (2 * (faceGradient g z ⬝ᵥ K₀.mulVec (faceGradient f z))) := by ring
    _ = faceGradient g z ⬝ᵥ faceGradient f z - h z * jacobian g f z := by
      rw [faceGradient_K₀]

/-- Equation `(stream.local.form)` on the periodic torus. -/
lemma stream_local_form (h : Torus n → ℝ)
    (hω : ∀ z i, heightOmega h z i = 1 ∨ heightOmega h z i = -1)
    (g f : Torus n → ℝ) :
    2 * (∑ x, g x * (-generator (heightOmega h) f x)) =
      ∑ z, faceGradient g z ⬝ᵥ (localStreamMatrix h z).mulVec (faceGradient f z) := by
  calc
    2 * (∑ x, g x * (-generator (heightOmega h) f x)) =
        edgeEnergy g f - ∑ z, h z * jacobian g f z := stream_identity h hω g f
    _ = (∑ z, faceGradient g z ⬝ᵥ faceGradient f z) -
        ∑ z, h z * jacobian g f z := by rw [sum_faceGradient_dot]
    _ = ∑ z, (faceGradient g z ⬝ᵥ faceGradient f z - h z * jacobian g f z) := by
      rw [Finset.sum_sub_distrib]
    _ = ∑ z, faceGradient g z ⬝ᵥ
        (localStreamMatrix h z).mulVec (faceGradient f z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [localStreamMatrix_action]

/-- The quadratic stream form is the symmetric Dirichlet energy. -/
lemma stream_local_form_self (h : Torus n → ℝ)
    (hω : ∀ z i, heightOmega h z i = 1 ∨ heightOmega h z i = -1)
    (f : Torus n → ℝ) :
    2 * (∑ x, f x * (-generator (heightOmega h) f x)) =
      ∑ z, faceGradient f z ⬝ᵥ faceGradient f z := by
  rw [stream_identity_self h hω, sum_faceGradient_dot]

end SquareIce.Stream
