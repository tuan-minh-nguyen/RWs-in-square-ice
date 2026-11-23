import SquareIce.Analysis.SmoothPeriodicResolvent
import SquareIce.Analysis.MassiveSymbolYBounds

/-!
# Coordinate and invariant Mikhlin derivative bounds

Lean 4.33.1 project-local adaptation of the elementary bridge in
`roos-j/lean-spherical`, `LeanSpherical/Auto/MikhlinHormander.lean`, at
commit `f0dde64dcef87118c1d1dc9253e039da8f3f0482` (Apache-2.0).
The application to the massive periodic walk is new to this module.
No periodicity is assumed in the Euclidean conditions.
-/

open scoped BigOperators Topology ComplexConjugate ContDiff
open Set MeasureTheory

namespace DiscreteMikhlin.EuclideanBridge

noncomputable section

/-- Real Euclidean space of dimension `d`, with its `ℓ²` norm. -/
abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Derivative-size part of the invariant finite-order Mikhlin condition. -/
def InvariantBound {d : ℕ} (N : ℕ) (m : Euclidean d → ℂ) (C : ℝ) : Prop :=
  ∀ k ≤ N, ∀ ξ : Euclidean d, ξ ≠ 0 →
    ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k m ξ‖ ≤ C

/-- Invariant condition, retaining smoothness away from the origin. -/
def InvariantCondition {d : ℕ} (N : ℕ) (m : Euclidean d → ℂ) (C : ℝ) : Prop :=
  ContDiffOn ℝ N m ({0}ᶜ : Set (Euclidean d)) ∧ InvariantBound N m C

/-- Ordered-coordinate Fréchet derivatives, with a single uniform constant. -/
def CoordinateCondition {d : ℕ} (N : ℕ) (m : Euclidean d → ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧
  ContDiffOn ℝ N m ({0}ᶜ : Set (Euclidean d)) ∧
  ∀ k ≤ N, ∀ ξ : Euclidean d, ξ ≠ 0 → ∀ σ : Fin k → Fin d,
    ‖ξ‖ ^ k * ‖(iteratedFDeriv ℝ k m ξ)
      (fun i => EuclideanSpace.basisFun (Fin d) ℝ (σ i))‖ ≤ C

/-- A continuous `k`-linear map is controlled by its standard-coordinate
values, with the uniform (not asserted optimal) factor `d^k`. -/
theorem norm_multilinear_le_of_coordinate_bound
    {d k : ℕ} (T : Euclidean d [×k]→L[ℝ] ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hcoord : ∀ σ : Fin k → Fin d,
      ‖T (fun i => EuclideanSpace.basisFun (Fin d) ℝ (σ i))‖ ≤ B) :
    ‖T‖ ≤ (d : ℝ) ^ k * B := by
  classical
  let b : OrthonormalBasis (Fin d) ℝ (Euclidean d) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  have hexpand (v : Fin k → Euclidean d) :
      T v = ∑ σ : Fin k → Fin d,
        (∏ i, (b.repr (v i)) (σ i)) • T (fun i => b (σ i)) := by
    calc
      T v = T (fun i => ∑ j, (b.repr (v i)) j • b j) := by
        congr 1
        funext i
        exact (b.sum_repr (v i)).symm
      _ = ∑ σ : Fin k → Fin d,
          T (fun i => (b.repr (v i)) (σ i) • b (σ i)) := by
        rw [T.map_sum]
      _ = ∑ σ : Fin k → Fin d,
          (∏ i, (b.repr (v i)) (σ i)) • T (fun i => b (σ i)) := by
        apply Finset.sum_congr rfl
        intro σ hσ
        rw [T.map_smul_univ]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [hexpand v]
  calc
    ‖∑ σ : Fin k → Fin d,
        (∏ i, (b.repr (v i)) (σ i)) • T (fun i => b (σ i))‖ ≤
        ∑ σ : Fin k → Fin d,
          ‖(∏ i, (b.repr (v i)) (σ i)) • T (fun i => b (σ i))‖ :=
      norm_sum_le _ _
    _ = ∑ σ : Fin k → Fin d,
        (∏ i, ‖(b.repr (v i)) (σ i)‖) * ‖T (fun i => b (σ i))‖ := by
      apply Finset.sum_congr rfl
      intro σ hσ
      simp only [norm_smul, norm_prod]
    _ ≤ ∑ σ : Fin k → Fin d, (∏ i, ‖v i‖) * B := by
      refine Finset.sum_le_sum fun σ hσ => ?_
      have hprod : (∏ i, ‖(b.repr (v i)) (σ i)‖) ≤ ∏ i, ‖v i‖ :=
        Finset.prod_le_prod (fun i hi => norm_nonneg _)
          (fun i hi => (PiLp.norm_apply_le (b.repr (v i)) (σ i)).trans_eq
            (b.repr.norm_map _))
      calc
        (∏ i, ‖(b.repr (v i)) (σ i)‖) * ‖T (fun i => b (σ i))‖ ≤
            (∏ i, ‖(b.repr (v i)) (σ i)‖) * B :=
          mul_le_mul_of_nonneg_left (hcoord σ)
            (Finset.prod_nonneg fun i hi => norm_nonneg _)
        _ ≤ (∏ i, ‖v i‖) * B := mul_le_mul_of_nonneg_right hprod hB
    _ = ((d : ℝ) ^ k * B) * ∏ i, ‖v i‖ := by
      simp [Fintype.card_fin, Nat.cast_pow, mul_assoc, mul_comm, mul_left_comm]

/-- Orderwise coordinate-to-invariant conversion with factor exactly `d^k`. -/
theorem invariantBound_of_coordinateCondition_orderwise
    {d N k : ℕ} [NeZero d] {m : Euclidean d → ℂ} {C : ℝ}
    (h : CoordinateCondition N m C) (hk : k ≤ N) :
    ∀ ξ : Euclidean d, ξ ≠ 0 →
      ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k m ξ‖ ≤ (d : ℝ) ^ k * C := by
  rcases h with ⟨hC, hcont, hderiv⟩
  intro ξ hξ
  let T : Euclidean d [×k]→L[ℝ] ℂ :=
    (‖ξ‖ ^ k) • iteratedFDeriv ℝ k m ξ
  have hTcoord : ∀ σ : Fin k → Fin d,
      ‖T (fun i => EuclideanSpace.basisFun (Fin d) ℝ (σ i))‖ ≤ C := by
    intro σ
    simpa [T, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using
      hderiv k hk ξ hξ σ
  have hTnorm := norm_multilinear_le_of_coordinate_bound T hC hTcoord
  calc
    ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k m ξ‖ = ‖T‖ := by
      simp [T, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    _ ≤ (d : ℝ) ^ k * C := hTnorm

/-- Coordinate bounds imply invariant bounds with cumulative factor `d^N`. -/
theorem invariantCondition_of_coordinateCondition
    {d N : ℕ} [NeZero d] {m : Euclidean d → ℂ} {C : ℝ}
    (h : CoordinateCondition N m C) :
    InvariantCondition N m ((d : ℝ) ^ N * C) := by
  refine ⟨h.2.1, ?_⟩
  intro k hk ξ hξ
  have hdNat : 1 ≤ d := (Nat.one_le_iff_ne_zero).2 (NeZero.ne d)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hdNat
  exact (invariantBound_of_coordinateCondition_orderwise h hk ξ hξ).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd hk) h.1)

/-- The planar bridge, with arbitrary derivative order and explicit constant. -/
theorem planar_invariantCondition_of_coordinateCondition
    {N : ℕ} {m : Euclidean 2 → ℂ} {C : ℝ}
    (h : CoordinateCondition N m C) :
    InvariantCondition N m ((2 : ℝ) ^ N * C) :=
  invariantCondition_of_coordinateCondition h

/-- The original third-order planar specialization has constant `8*C`. -/
theorem planar_third_invariantCondition_of_coordinateCondition
    {m : Euclidean 2 → ℂ} {C : ℝ} (h : CoordinateCondition 3 m C) :
    InvariantCondition 3 m (8 * C) := by
  convert planar_invariantCondition_of_coordinateCondition h using 1
  norm_num

/-- Local invariant bounds, suitable for one fundamental period cell rather
than all of Euclidean space. -/
def InvariantConditionOn {d : ℕ} (N : ℕ) (s : Set (Euclidean d))
    (m : Euclidean d → ℂ) (C : ℝ) : Prop :=
  ContDiffOn ℝ N m (s \ {0}) ∧
  ∀ k ≤ N, ∀ ξ ∈ s, ξ ≠ 0 →
    ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k m ξ‖ ≤ C

/-- Local ordered-coordinate bounds on a prescribed frequency cell. -/
def CoordinateConditionOn {d : ℕ} (N : ℕ) (s : Set (Euclidean d))
    (m : Euclidean d → ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧
  ContDiffOn ℝ N m (s \ {0}) ∧
  ∀ k ≤ N, ∀ ξ ∈ s, ξ ≠ 0 → ∀ σ : Fin k → Fin d,
    ‖ξ‖ ^ k * ‖(iteratedFDeriv ℝ k m ξ)
      (fun i => EuclideanSpace.basisFun (Fin d) ℝ (σ i))‖ ≤ C

/-- Local orderwise bridge. -/
theorem invariantConditionOn_of_coordinateConditionOn_orderwise
    {d N k : ℕ} [NeZero d] {s : Set (Euclidean d)} {m : Euclidean d → ℂ} {C : ℝ}
    (h : CoordinateConditionOn N s m C) (hk : k ≤ N) :
    ∀ ξ ∈ s, ξ ≠ 0 →
      ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k m ξ‖ ≤ (d : ℝ) ^ k * C := by
  intro ξ hξs hξ
  let T : Euclidean d [×k]→L[ℝ] ℂ :=
    (‖ξ‖ ^ k) • iteratedFDeriv ℝ k m ξ
  have hTcoord : ∀ σ : Fin k → Fin d,
      ‖T (fun i => EuclideanSpace.basisFun (Fin d) ℝ (σ i))‖ ≤ C := by
    intro σ
    simpa [T, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using
      h.2.2 k hk ξ hξs hξ σ
  have hTnorm := norm_multilinear_le_of_coordinate_bound T h.1 hTcoord
  calc
    ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k m ξ‖ = ‖T‖ := by
      simp [T, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    _ ≤ (d : ℝ) ^ k * C := hTnorm

/-- Local cumulative bridge with the same `d^N` constant as the global one. -/
theorem invariantConditionOn_of_coordinateConditionOn
    {d N : ℕ} [NeZero d] {s : Set (Euclidean d)} {m : Euclidean d → ℂ} {C : ℝ}
    (h : CoordinateConditionOn N s m C) :
    InvariantConditionOn N s m ((d : ℝ) ^ N * C) := by
  refine ⟨h.2.1, ?_⟩
  intro k hk ξ hξs hξ
  have hdNat : 1 ≤ d := (Nat.one_le_iff_ne_zero).2 (NeZero.ne d)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hdNat
  exact (invariantConditionOn_of_coordinateConditionOn_orderwise h hk ξ hξs hξ).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd hk) h.1)

/-- Continuous linear identification of our Euclidean `Fin 2` plane with the
product on which the root's curried symbols are smooth. -/
def planeToProd : Euclidean 2 ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv

/-- Lift a root-style curried symbol to the Euclidean plane. -/
def ofCurried (m : ℝ → ℝ → ℂ) : Euclidean 2 → ℂ :=
  Function.uncurry m ∘ planeToProd

@[simp] theorem ofCurried_apply (m : ℝ → ℝ → ℂ) (ξ : Euclidean 2) :
    ofCurried m ξ = m (ξ 0) (ξ 1) := rfl

/-- Smoothness of a curried symbol transports to its Euclidean plane lift. -/
theorem contDiff_ofCurried {N : WithTop ℕ∞} {m : ℝ → ℝ → ℂ}
    (hm : ContDiff ℝ N (Function.uncurry m)) :
    ContDiff ℝ N (ofCurried m) := by
  exact hm.comp planeToProd.contDiff

/-- Periodic translation transports a Fréchet derivative without changing it. -/
theorem HasFDerivAt.translate_of_period {d : ℕ} {m : Euclidean d → ℂ}
    {f : Euclidean d →L[ℝ] ℂ} {ξ v : Euclidean d}
    (hm : ∀ x, m (x + v) = m x) (hf : HasFDerivAt m f ξ) :
    HasFDerivAt m f (ξ + v) := by
  have hsub : HasFDerivAt (fun x : Euclidean d => x - v)
      (ContinuousLinearMap.id ℝ (Euclidean d)) (ξ + v) := by
    simpa using (hasFDerivAt_id (ξ + v)).sub_const v
  have hf' : HasFDerivAt m f (ξ + v - v) := by simpa using hf
  have hc := hf'.comp (ξ + v) hsub
  have heq : (m ∘ fun x : Euclidean d => x - v) = m := by
    funext x
    change m (x - v) = m x
    rw [← hm (x - v)]
    congr 1
    abel
  rw [heq] at hc
  simpa using hc

/-- Global first-order invariant decay is incompatible with any nonzero
period direction carrying a nonzero derivative. -/
theorem not_invariantBound_one_of_periodic_direction
    {d : ℕ} {m : Euclidean d → ℂ} {f : Euclidean d →L[ℝ] ℂ}
    {ξ v : Euclidean d} {C : ℝ}
    (hm : ∀ x, m (x + v) = m x) (hf : HasFDerivAt m f ξ)
    (hf0 : f ≠ 0) (hv : v ≠ 0) :
    ¬ InvariantBound 1 m C := by
  intro hbound
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hC : 0 ≤ C := by
    have h := hbound 1 le_rfl v hv
    exact le_trans (by positivity) h
  have hderiv (n : ℕ) : HasFDerivAt m f (ξ + (n : ℝ) • v) := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
        have ht := HasFDerivAt.translate_of_period hm ih
        simpa [Nat.cast_succ, add_smul, one_smul, add_assoc] using ht
  obtain ⟨n, hn⟩ := exists_nat_gt ((C / ‖f‖ + ‖ξ‖) / ‖v‖)
  let η := ξ + (n : ℝ) • v
  have hn' : C / ‖f‖ + ‖ξ‖ < (n : ℝ) * ‖v‖ := by
    exact (div_lt_iff₀ hvnorm).mp hn
  have hreverse : (n : ℝ) * ‖v‖ - ‖ξ‖ ≤ ‖η‖ := by
    have h := norm_sub_le η ξ
    have heq : η - ξ = (n : ℝ) • v := by dsimp [η]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at h
    dsimp [η] at h ⊢
    linarith
  have hηnorm : 0 < ‖η‖ := by
    have hnonneg : 0 ≤ C / ‖f‖ := div_nonneg hC hfnorm.le
    linarith
  have hη : η ≠ 0 := norm_pos_iff.mp hηnorm
  have hb := hbound 1 le_rfl η hη
  rw [norm_iteratedFDeriv_one, (hderiv n).fderiv, pow_one] at hb
  have hlt : C / ‖f‖ < ‖η‖ := by linarith
  have := (div_lt_iff₀ hfnorm).mp hlt
  exact (not_lt_of_ge hb) this

/-- The same obstruction for the coordinate formulation of positive order. -/
theorem not_coordinateCondition_of_periodic_direction
    {d N : ℕ} [NeZero d] {m : Euclidean d → ℂ} {f : Euclidean d →L[ℝ] ℂ}
    {ξ v : Euclidean d} {C : ℝ} (hN : 1 ≤ N)
    (hm : ∀ x, m (x + v) = m x) (hf : HasFDerivAt m f ξ)
    (hf0 : f ≠ 0) (hv : v ≠ 0) :
    ¬ CoordinateCondition N m C := by
  intro h
  apply not_invariantBound_one_of_periodic_direction
    (C := (d : ℝ) ^ N * C) hm hf hf0 hv
  intro k hk
  exact (invariantCondition_of_coordinateCondition h).2 k (hk.trans hN)

open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier

/-- Positivity makes the massive-walk denominator at least its mass. -/
theorem mass_le_massiveWalkPeriodicDenominator {μ : ℝ} (x y : ℝ) :
    μ ≤ massiveWalkPeriodicDenominator μ x y := by
  have hx := Real.cos_le_one (2 * Real.pi * x)
  have hy := Real.cos_le_one (2 * Real.pi * y)
  unfold massiveWalkPeriodicDenominator
  linarith

/-- Exact norm formula for the genuine periodic massive-walk symbol. -/
theorem norm_massiveWalkPeriodicSymbol {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖massiveWalkPeriodicSymbol μ x y‖ = (massiveWalkPeriodicDenominator μ x y)⁻¹ := by
  have hD := massiveWalkPeriodicDenominator_pos hμ x y
  simp [massiveWalkPeriodicSymbol, norm_inv, abs_of_pos hD]

/-- The unscaled resolvent symbol has the mass-dependent supremum bound `1/μ`. -/
theorem norm_massiveWalkPeriodicSymbol_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖massiveWalkPeriodicSymbol μ x y‖ ≤ μ⁻¹ := by
  rw [norm_massiveWalkPeriodicSymbol hμ]
  exact (inv_le_inv₀ (massiveWalkPeriodicDenominator_pos hμ x y) hμ).mpr
    (mass_le_massiveWalkPeriodicDenominator x y)

/-- Mass normalization used to display the exact uniformity at order zero. -/
def massScaledWalkSymbol (μ : ℝ) : ℝ → ℝ → ℂ :=
  fun x y => (μ : ℂ) * massiveWalkPeriodicSymbol μ x y

/-- The mass-scaled resolvent symbol is uniformly bounded by one. -/
theorem norm_massScaledWalkSymbol_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖massScaledWalkSymbol μ x y‖ ≤ 1 := by
  have hD := massiveWalkPeriodicDenominator_pos hμ x y
  have hle := mass_le_massiveWalkPeriodicDenominator (μ := μ) x y
  have hdiv : μ / massiveWalkPeriodicDenominator μ x y ≤ 1 :=
    (div_le_one hD).mpr hle
  simpa [massScaledWalkSymbol, norm_mul, norm_massiveWalkPeriodicSymbol hμ,
    abs_of_pos hμ, div_eq_mul_inv] using hdiv

/-- Smoothness of the mass-scaled paper symbol. -/
theorem contDiff_massScaledWalkSymbol {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (massScaledWalkSymbol μ)) := by
  exact contDiff_const.mul (contDiff_massiveWalkPeriodicSymbol hμ)

/-- Concrete order-zero coordinate condition for the unscaled paper symbol.
Its constant is exactly the proved `μ⁻¹` estimate, not mass-uniform. -/
theorem coordinateCondition_zero_massiveWalk {μ : ℝ} (hμ : 0 < μ) :
    CoordinateCondition 0 (ofCurried (massiveWalkPeriodicSymbol μ)) μ⁻¹ := by
  refine ⟨inv_nonneg.mpr hμ.le,
    (contDiff_ofCurried ((contDiff_massiveWalkPeriodicSymbol hμ).of_le (by simp))).contDiffOn, ?_⟩
  intro k hk ξ hξ σ
  have : k = 0 := Nat.le_zero.mp hk
  subst k
  simpa using norm_massiveWalkPeriodicSymbol_le hμ (ξ 0) (ξ 1)

/-- Concrete order-zero coordinate condition for the mass-scaled paper symbol.
The constant is independent of `μ > 0`. -/
theorem coordinateCondition_zero_massScaledWalk {μ : ℝ} (hμ : 0 < μ) :
    CoordinateCondition 0 (ofCurried (massScaledWalkSymbol μ)) 1 := by
  refine ⟨zero_le_one,
    (contDiff_ofCurried ((contDiff_massScaledWalkSymbol hμ).of_le (by simp))).contDiffOn, ?_⟩
  intro k hk ξ hξ σ
  have : k = 0 := Nat.le_zero.mp hk
  subst k
  simpa using norm_massScaledWalkSymbol_le hμ (ξ 0) (ξ 1)

/-- The Euclidean `Fin 2` norm is exactly the paper file's frequency radius. -/
theorem plane_norm_eq_frequencyRadius (ξ : Euclidean 2) :
    ‖ξ‖ = SquareIce.MassiveMultiplier.frequencyRadius (ξ 0) (ξ 1) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, SquareIce.MassiveMultiplier.frequencyRadius,
    Real.norm_eq_abs, sq_abs]

/-- Smoothness of the actual complex first massive paper symbol on the product. -/
theorem contDiff_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (fun x y => firstMassiveSymbol μ x y)) := by
  unfold firstMassiveSymbol
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
    massiveNumerator p.1 p.2 / (massiveDenominator μ p.1 p.2 : ℂ))
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => SquareIce.Transverse.unitExp p.1) := by
    unfold SquareIce.Transverse.unitExp
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  have hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => SquareIce.Transverse.unitExp p.2) := by
    unfold SquareIce.Transverse.unitExp
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
  have hnum : ContDiff ℝ ∞ (fun p : ℝ × ℝ => massiveNumerator p.1 p.2) := by
    unfold massiveNumerator gradientComponent SquareIce.Transverse.A1
    exact (hu.sub contDiff_const).mul ((hv.sub contDiff_const).mul (hu.add contDiff_const))
  have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      (massiveDenominator μ p.1 p.2 : ℂ)) := by
    have hr : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        massiveDenominator μ p.1 p.2) := by
      unfold massiveDenominator massiveLambda
      fun_prop
    exact Complex.ofRealCLM.contDiff.comp hr
  have h0 : ∀ p : ℝ × ℝ, (massiveDenominator μ p.1 p.2 : ℂ) ≠ 0 := by
    intro p
    exact complex_massiveDenominator_ne_zero hμ p.1 p.2
  simpa [div_eq_mul_inv] using hnum.mul (hden.inv h0)

@[simp] theorem planeToProd_basis_zero :
    planeToProd (EuclideanSpace.basisFun (Fin 2) ℝ 0) = (1, 0) := by
  change (((EuclideanSpace.basisFun (Fin 2) ℝ 0 : Euclidean 2) 0),
    (EuclideanSpace.basisFun (Fin 2) ℝ 0 : Euclidean 2) 1) = (1, 0)
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]

@[simp] theorem planeToProd_basis_one :
    planeToProd (EuclideanSpace.basisFun (Fin 2) ℝ 1) = (0, 1) := by
  change (((EuclideanSpace.basisFun (Fin 2) ℝ 1 : Euclidean 2) 0),
    (EuclideanSpace.basisFun (Fin 2) ℝ 1 : Euclidean 2) 1) = (0, 1)
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]

/-- First order-`x` coordinate derivative after lifting to the Euclidean plane. -/
theorem iteratedFDeriv_one_ofCurried_basis_zero (m : ℝ → ℝ → ℂ)
    (hm : Differentiable ℝ (Function.uncurry m)) (ξ : Euclidean 2) :
    (iteratedFDeriv ℝ 1 (ofCurried m) ξ)
      (fun _ => EuclideanSpace.basisFun (Fin 2) ℝ 0) = partialX m (ξ 0) (ξ 1) := by
  rw [iteratedFDeriv_one_apply]
  have hc := (hm (planeToProd ξ)).hasFDerivAt.comp ξ planeToProd.hasFDerivAt
  have hfd : fderiv ℝ (ofCurried m) ξ =
      (fderiv ℝ (Function.uncurry m) (planeToProd ξ)).comp
        planeToProd.toContinuousLinearMap := hc.fderiv
  rw [hfd]
  change fderiv ℝ (Function.uncurry m) (ξ 0, ξ 1)
    (planeToProd (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = _
  rw [planeToProd_basis_zero]
  rfl

/-- First order-`y` coordinate derivative after lifting to the Euclidean plane. -/
theorem iteratedFDeriv_one_ofCurried_basis_one (m : ℝ → ℝ → ℂ)
    (hm : Differentiable ℝ (Function.uncurry m)) (ξ : Euclidean 2) :
    (iteratedFDeriv ℝ 1 (ofCurried m) ξ)
      (fun _ => EuclideanSpace.basisFun (Fin 2) ℝ 1) = partialY m (ξ 0) (ξ 1) := by
  rw [iteratedFDeriv_one_apply]
  have hc := (hm (planeToProd ξ)).hasFDerivAt.comp ξ planeToProd.hasFDerivAt
  have hfd : fderiv ℝ (ofCurried m) ξ =
      (fderiv ℝ (Function.uncurry m) (planeToProd ξ)).comp
        planeToProd.toContinuousLinearMap := hc.fderiv
  rw [hfd]
  change fderiv ℝ (Function.uncurry m) (ξ 0, ξ 1)
    (planeToProd (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = _
  rw [planeToProd_basis_one]
  rfl

/-- Root derivative formulas identify the product `x` partial of the paper symbol. -/
theorem partialX_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ) :
    partialX (fun x y => firstMassiveSymbol μ x y) =
      fun x y => firstMassiveSymbolD1 μ x y := by
  funext x y
  rw [partialX_eq_deriv ((contDiff_firstMassiveSymbol hμ).differentiable (by simp))]
  exact (hasDerivAt_firstMassiveSymbol hμ x y).deriv

/-- Root derivative formulas identify the product `y` partial of the paper symbol. -/
theorem partialY_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ) :
    partialY (fun x y => firstMassiveSymbol μ x y) =
      fun x y => firstMassiveSymbolY1 μ x y := by
  funext x y
  rw [partialY_eq_deriv ((contDiff_firstMassiveSymbol hμ).differentiable (by simp))]
  exact (hasDerivAt_firstMassiveSymbol_y hμ x y).deriv

/-- Zeroth-order mass-uniform constant already proved in the root. -/
def firstMassiveC0 : ℝ := (4 / Real.pi ^ 2)⁻¹

/-- Common order-one coordinate constant through order one. -/
def firstMassiveC1 : ℝ :=
  max firstMassiveC0 (2 * firstMassiveC0 + 2 * firstMassiveC0 ^ 2)

/-- Raw paper-frequency fundamental cell, with no period-one rescaling. -/
def fundamentalSquare : Set (Euclidean 2) :=
  {ξ | |ξ 0| ≤ Real.pi ∧ |ξ 1| ≤ Real.pi}

lemma plane_coordinates_ne_zero {ξ : Euclidean 2} (hξ : ξ ≠ 0) : (ξ 0, ξ 1) ≠ 0 := by
  intro h
  apply hξ
  apply planeToProd.injective
  change (ξ 0, ξ 1) = (0, 0)
  exact h

/-- Actual first massive paper symbol: all ordered-coordinate derivatives
through order one on the fundamental square, uniformly in positive mass. -/
theorem coordinateConditionOn_one_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ) :
    CoordinateConditionOn 1 fundamentalSquare
      (ofCurried (fun x y => firstMassiveSymbol μ x y)) firstMassiveC1 := by
  have hdiff := (contDiff_firstMassiveSymbol hμ).differentiable (by simp)
  have hC0 : 0 ≤ firstMassiveC0 := by
    unfold firstMassiveC0
    positivity
  have hC1 : 0 ≤ firstMassiveC1 := hC0.trans (le_max_left _ _)
  refine ⟨hC1,
    (contDiff_ofCurried ((contDiff_firstMassiveSymbol hμ).of_le (by simp))).contDiffOn,
    ?_⟩
  intro k hk ξ hξ hξ0 σ
  change |ξ 0| ≤ Real.pi ∧ |ξ 1| ≤ Real.pi at hξ
  have hxy := plane_coordinates_ne_zero hξ0
  have hr : 0 < frequencyRadius (ξ 0) (ξ 1) := frequencyRadius_pos hxy
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · have h0 := norm_firstMassiveSymbol_le hμ hξ.1 hξ.2 hxy
    have h0' : ‖firstMassiveSymbol μ (ξ 0) (ξ 1)‖ ≤ firstMassiveC1 :=
      h0.trans (le_max_left _ _)
    simpa using h0'
  · have hσ : σ = (fun _ => 0) ∨ σ = (fun _ => 1) := by
      have h : σ 0 = 0 ∨ σ 0 = 1 := by omega
      rcases h with h | h
      · left
        funext i
        have hi : i = 0 := Fin.eq_zero i
        subst i
        exact h
      · right
        funext i
        have hi : i = 0 := Fin.eq_zero i
        subst i
        exact h
    rcases hσ with rfl | rfl
    · rw [iteratedFDeriv_one_ofCurried_basis_zero _ hdiff,
        partialX_firstMassiveSymbol hμ, plane_norm_eq_frequencyRadius]
      have h := norm_firstMassiveSymbolD1_le hμ hξ.1 hξ.2 hxy
      have hmul : frequencyRadius (ξ 0) (ξ 1) *
          ‖firstMassiveSymbolD1 μ (ξ 0) (ξ 1)‖ ≤
          2 * firstMassiveC0 + 2 * firstMassiveC0 ^ 2 := by
        have h' := (le_div_iff₀ hr).mp h
        simpa [firstMassiveC0, mul_comm] using h'
      simpa [firstMassiveC1, pow_one] using
        hmul.trans (le_max_right firstMassiveC0 (2 * firstMassiveC0 + 2 * firstMassiveC0 ^ 2))
    · rw [iteratedFDeriv_one_ofCurried_basis_one _ hdiff,
        partialY_firstMassiveSymbol hμ, plane_norm_eq_frequencyRadius]
      have h := norm_firstMassiveSymbolY1_le hμ hξ.1 hξ.2 hxy
      have hmul : frequencyRadius (ξ 0) (ξ 1) *
          ‖firstMassiveSymbolY1 μ (ξ 0) (ξ 1)‖ ≤
          2 * firstMassiveC0 + 2 * firstMassiveC0 ^ 2 := by
        have h' := (le_div_iff₀ hr).mp h
        simpa [firstMassiveC0, mul_comm] using h'
      simpa [firstMassiveC1, pow_one] using
        hmul.trans (le_max_right firstMassiveC0 (2 * firstMassiveC0 + 2 * firstMassiveC0 ^ 2))

/-- The local bridge yields the full invariant first-order bound with factor
exactly `2^1 = 2`, including regularity on the punctured fundamental cell. -/
theorem invariantConditionOn_one_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ) :
    InvariantConditionOn 1 fundamentalSquare
      (ofCurried (fun x y => firstMassiveSymbol μ x y)) (2 * firstMassiveC1) := by
  convert invariantConditionOn_of_coordinateConditionOn
    (coordinateConditionOn_one_firstMassiveSymbol hμ) using 1
  norm_num

/-- The bridge returns the same constant at order zero (`2^0 = 1`). -/
theorem invariantCondition_zero_massScaledWalk {μ : ℝ} (hμ : 0 < μ) :
    InvariantCondition 0 (ofCurried (massScaledWalkSymbol μ)) 1 := by
  convert planar_invariantCondition_of_coordinateCondition
    (coordinateCondition_zero_massScaledWalk hμ) using 1
  norm_num

end

end DiscreteMikhlin.EuclideanBridge
