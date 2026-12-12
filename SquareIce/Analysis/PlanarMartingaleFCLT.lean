import SquareIce.Probability.WhittCompactBracketWindow
import SquareIce.Probability.Whitt.Planar.Clock
import SquareIce.Probability.Whitt.Planar.Path
import SquareIce.Probability.Whitt.PlanarBrownian

/-! # Planar martingale functional central limit theorem

We prove the planar square-integrable case of Whitt, *Proofs of the
martingale FCLT*, Theorem 2.1(ii), with continuous predictable covariations.
For the maximal jump condition we take the squared Euclidean norm and
positive integer horizons. These dominate the squared component jumps
on every compact interval. All conclusions concern the Skorokhod topology
on bounded time intervals.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped NNReal Topology
open SquareIce.InfiniteVolume
open SquareIce.FullPlaneWalk QuenchedJ1
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

namespace SquareIce.FiniteCell.ShortInterval

/-- The statement concerns arbitrary martingales on a probability
space. We state the covariation hypotheses for the same filtration as
the martingales. -/
def WhittPlanarFCLT (M : StandardPlanarBrownianModel) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ → Filtration ℝ≥0 mΩ) (X : ℕ → ℝ → Ω → WithLp 2 (ℝ × ℝ))
    (B : ℕ → Axis → Axis → ℝ≥0 → Ω → ℝ),
    (∀ n z, X n 0 z = 0) →
    (∀ n z, JumpClock.IsCadlagPath (fun t => X n t z)) →
    (∀ n i, Martingale (fun (t : ℝ≥0) z => WhittCoordinateJump.planarCoordinate i (X n t z)) (N n) μ) →
    (∀ n i (t : ℝ≥0), MemLp (fun z => WhittCoordinateJump.planarCoordinate i (X n t z)) 2 μ) →
    (∀ n i j,
      (∀ t, Integrable (B n i j t) μ) ∧
      IsStronglyPredictable (N n) (B n i j) ∧
      (∀ z, LocallyBoundedVariationOn (fun t => B n i j t z) univ) ∧
      (∀ z, Continuous (fun t => B n i j t z)) ∧
      (∀ z, B n i j 0 z = 0) ∧
      Martingale (fun (t : ℝ≥0) z =>
        WhittCoordinateJump.planarCoordinate i (X n t z) * WhittCoordinateJump.planarCoordinate j (X n t z) - B n i j t z) (N n) μ) →
    (∀ n i j T, Integrable (fun z => realPathMaxJump (fun t => B n i j t z) T) μ) →
    (∀ (i j : Axis) (T : ℝ≥0), 0 < T → Tendsto (fun n =>
      ∫ z, realPathMaxJump (fun t => B n i j t z) T ∂μ) atTop (𝓝 0)) →
    (∀ i j (t : ℝ≥0), 0 < t → TendstoInDistribution
      (fun n z => B n i j t z) atTop (fun _ : Unit => if i = j then (t : ℝ) else 0)
      (fun _ => μ) (Measure.dirac ())) →
    (∀ m : ℕ, 0 < m →
      let J (n : ℕ) (z : Ω) := sSup ((fun t : ℝ =>
        ‖X n t z - Function.leftLim (fun u => X n u z) t‖ ^ 2) '' Ioc 0 (m:ℝ))
      (∀ n, Integrable (J n) μ) ∧ Tendsto (fun n => ∫ z, J n z ∂μ) atTop (𝓝 0)) →
    ∀ (H : ℝ≥0) (Y : ℕ → Ω → CadlagInterval H (WithLp 2 (ℝ × ℝ))),
      (∀ n z t, Y n z t = X n t.1 z) → (∀ n, StronglyMeasurable (Y n)) →
      TendstoInDistribution Y atTop (M.path H) (fun _ => μ) M.P

open SquareIce.Whitt.Planar

private lemma projection_continuous (i : Axis) :
    Continuous (WhittCoordinateJump.planarCoordinate i) := by
  fin_cases i
  · exact WithLp.continuous_fst 2 ℝ ℝ
  · exact WithLp.continuous_snd 2 ℝ ℝ

private lemma projection_dist_le (i : Axis) (x y : WithLp 2 (ℝ × ℝ)) :
    |WhittCoordinateJump.planarCoordinate i x - WhittCoordinateJump.planarCoordinate i y|
      ≤ ‖x - y‖ := by
  fin_cases i
  · simpa [WhittCoordinateJump.planarCoordinate, Real.norm_eq_abs] using WithLp.norm_fst_le ℝ (x - y)
  · simpa [WhittCoordinateJump.planarCoordinate, Real.norm_eq_abs] using WithLp.norm_snd_le ℝ (x - y)

/-- Whitt, Theorem 2.1(ii), in the planar case used in Theorem 1.1.
We take a strictly positive integer horizon containing the observation
interval, so the proof also covers the singleton interval at time zero. -/
theorem whittPlanarFCLT (W : StandardPlanarBrownianModel) : WhittPlanarFCLT W := by
  intro Ω mΩ μ hμ N X B hzero hpath hM h2 hB _ _ hconv hjump H Y he hY
  let k := ⌈H⌉₊ + 1
  have hk : 0 < k := Nat.succ_pos _
  let T : ℝ≥0 := k
  have hT : 0 < T := Nat.cast_pos.mpr hk
  have hle : H ≤ T := (Nat.le_ceil H).trans (Nat.cast_le.mpr (Nat.le_succ _))
  let U (i : Axis) (n : ℕ) (t : ℝ≥0) (ω : Ω) :=
    WhittCoordinateJump.planarCoordinate i (X n t ω)
  let V (i j : Axis) (n : ℕ) := B n i j
  obtain ⟨hA, hD, hS⟩ := brackets_of_products (F := N) (P := μ) hT U V hM h2
    (fun n i j => (hB n i j).2.2.2.2.2)
    (fun n i j => (hB n i j).2.2.2.1)
    (fun n i j => (hB n i j).2.2.1)
    (fun n i j => (hB n i j).2.2.2.2.1)
    (fun i j t ht => tendstoInMeasure_of_tendstoInDistribution_const_real _ _ (hconv i j t ht))
  let J (n : ℕ) (ω : Ω) := sSup ((fun t : ℝ =>
    ‖X n t ω - Function.leftLim (fun u => X n u ω) t‖ ^ 2) '' Ioc 0 (T : ℝ))
  have hJ : (∀ n, Integrable (J n) μ) ∧ Tendsto (fun n => ∫ ω, J n ω ∂μ) atTop (𝓝 0) := by
    simpa only [J, T, NNReal.coe_natCast] using hjump k hk
  have ht : 0 < (T : ℝ) := hT
  let q := (√(T : ℝ))⁻¹ ^ 2
  have hJn (n : ℕ) (ω : Ω) : 0 ≤ J n ω :=
    (sq_nonneg _).trans (jump_le_sup (hpath n ω).1 (hpath n ω).2 ⟨ht, le_rfl⟩)
  refine tendsto_paths (P := μ) W T hT H hle (fun i => scaled T (U i)) (scaledFiltration T N)
    (fun i => martingale_scaled T (fun n => hM n i))
    (fun i => memLp_scaled T (fun n => h2 n i))
    hA hD hS ?_ (J := fun n ω => q * J n ω) (fun n => (hJ.1 n).const_mul q)
    (fun n ω => mul_nonneg (sq_nonneg _) (hJn n ω)) ?_ ?_ Y hY ?_
  · intro i n ω
    simp [scaled, U, hzero, WhittCoordinateJump.planarCoordinate]
  · simp only [integral_const_mul]
    simpa using hJ.2.const_mul q
  · intro i n ω
    exact rescale_cadlag hT (hpath n ω).1 (hpath n ω).2 (projection_continuous i)
      (projection_dist_le i)
  · intro n ω t
    let s : ℝ≥0 := ⟨(restoreTime T hT H hle t).1, (restoreTime T hT H hle t).2.1⟩
    have ht' : ((T * s : ℝ≥0) : ℝ) = t.1 := by
      rw [NNReal.coe_mul]
      exact mul_div_cancel₀ _ ht.ne'
    rw [he]
    have hs : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    change X n t.1 ω = WithLp.toLp 2
      (√(T : ℝ) * scaled T (U 0) n s ω, √(T : ℝ) * scaled T (U 1) n s ω)
    simp only [scaled, U, ht', WhittCoordinateJump.planarCoordinate, ↓reduceIte,
      one_ne_zero, mul_inv_cancel_left₀ hs]
    rfl

end SquareIce.FiniteCell.ShortInterval
