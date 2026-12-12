import SquareIce.Probability.Whitt.Planar.Polygon
import SquareIce.Probability.QuenchedJ1BoundedLaw

/-! # Brownian scaling for the planar martingale limit

We divide space by the square root of the time horizon and parametrize
paths by the unit interval. For the original Skorokhod space on any shorter
interval we reverse both changes of scale on the continuous paths.
-/

open MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.Whitt.Planar

noncomputable section

/-- The planar process on the unit interval, with the product norm. -/
def unitBrownian (T : ℝ≥0) (M : StandardPlanarBrownianModel) (ω : M.Ω) :
    C(Set.Icc (0 : ℝ) 1, ℝ × ℝ) where
  toFun t := ((√(T : ℝ))⁻¹ * M.B 0 (T * ⟨t.val, t.property.1⟩) ω,
    (√(T : ℝ))⁻¹ * M.B 1 (T * ⟨t.val, t.property.1⟩) ω)
  continuous_toFun := by
    let u (t : Set.Icc (0 : ℝ) 1) : ℝ≥0 := ⟨t.val, t.property.1⟩
    have hu : Continuous u := continuous_subtype_val.subtype_mk _
    have ht : Continuous (fun t => T * u t) := continuous_const.mul hu
    exact (continuous_const.mul ((M.isStandard.cont ω 0).comp ht)).prodMk
      (continuous_const.mul ((M.isStandard.cont ω 1).comp ht))

theorem aemeasurable_unitBrownian (T : ℝ≥0) (M : StandardPlanarBrownianModel) :
    AEMeasurable (unitBrownian T M) M.P := by
  let f (x : PlanarBrownianIndex → ℝ) (t : Set.Icc (0 : ℝ) 1) :=
    ((√(T : ℝ))⁻¹ * x (0, T * ⟨t.val, t.property.1⟩),
     (√(T : ℝ))⁻¹ * x (1, T * ⟨t.val, t.property.1⟩))
  have hf : Measurable f := measurable_pi_iff.mpr fun t =>
    (measurable_const.mul (measurable_pi_apply _)).prodMk
      (measurable_const.mul (measurable_pi_apply _))
  have hs : AEMeasurable (fun ω =>
      (⟨f (M.jointTrajectory ω), (unitBrownian T M ω).continuous⟩ :
        {g : Set.Icc (0 : ℝ) 1 → ℝ × ℝ // Continuous g})) M.P := by
    apply AEMeasurable.subtype_mk
    exact hf.comp_aemeasurable M.aemeasurable_jointTrajectory
  exact (continuousMapToFunEquiv (Set.Icc (0 : ℝ) 1) (ℝ × ℝ)).symm.measurable.comp_aemeasurable hs

/-- The two components at the finite set of times used for joint convergence. -/
def eval_unitBrownian (T : ℝ≥0) (M : StandardPlanarBrownianModel)
    (I : Finset (Set.Icc (0 : ℝ) 1)) (i : Fin 2 × I) (ω : M.Ω) :=
  if i.1 = 0 then (unitBrownian T M ω i.2).1 else (unitBrownian T M ω i.2).2

private lemma eval_unitBrownian_eq (T : ℝ≥0) (M : StandardPlanarBrownianModel)
    (I : Finset (Set.Icc (0 : ℝ) 1)) (i : Fin 2 × I) :
    eval_unitBrownian T M I i = fun ω =>
      (√(T : ℝ))⁻¹ * M.B i.1 (T * ⟨i.2.val.val, i.2.val.property.1⟩) ω := by
  rcases i with ⟨i, t⟩
  fin_cases i <;> rfl

theorem gaussian_unitBrownian (T : ℝ≥0) (M : StandardPlanarBrownianModel)
    (I : Finset (Set.Icc (0 : ℝ) 1)) :
    IsGaussianProcess (eval_unitBrownian T M I) M.P := by
  let f (i : Fin 2 × I) : PlanarBrownianIndex :=
    (i.1, T * ⟨i.2.val.val, i.2.val.property.1⟩)
  have h := (M.isStandard.gaussian.comp_right f).smul (fun _ => (√(T : ℝ))⁻¹)
  rw [funext (eval_unitBrownian_eq T M I)]
  exact h

theorem mean_unitBrownian (T : ℝ≥0) (M : StandardPlanarBrownianModel)
    (I : Finset (Set.Icc (0 : ℝ) 1)) (i : Fin 2 × I) :
    M.P[eval_unitBrownian T M I i] = 0 := by
  rw [eval_unitBrownian_eq, integral_const_mul, M.isStandard.mean, mul_zero]

theorem covariance_unitBrownian (T : ℝ≥0) (hT : 0 < T) (M : StandardPlanarBrownianModel)
    (I : Finset (Set.Icc (0 : ℝ) 1)) (i j : Fin 2 × I) :
    cov[eval_unitBrownian T M I i, eval_unitBrownian T M I j; M.P] =
      if i.1 = j.1 then min (i.2 : ℝ) (j.2 : ℝ) else 0 := by
  rw [eval_unitBrownian_eq, eval_unitBrownian_eq, covariance_const_mul_left,
    covariance_const_mul_right, M.isStandard.covariance]
  split
  · have h : 0 < (T : ℝ) := hT
    change (√(T : ℝ))⁻¹ * ((√(T : ℝ))⁻¹ *
      min ((T : ℝ) * (i.2 : ℝ)) ((T : ℝ) * (j.2 : ℝ))) = _
    rw [← mul_min_of_nonneg _ _ h.le, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt h.le,
      ← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]
  · simp

/-- We evaluate the normalized path at time t/T for 0 ≤ t ≤ H ≤ T. -/
def restoreTime (T : ℝ≥0) (hT : 0 < T) (H : ℝ≥0) (hle : H ≤ T) (t : Horizon H) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨t.val / (T : ℝ), div_nonneg t.property.1 T.property,
    (div_le_one (show 0 < (T : ℝ) from hT)).mpr (t.property.2.trans hle)⟩

theorem continuous_restoreTime (T : ℝ≥0) (hT : 0 < T) (H : ℝ≥0) (hle : H ≤ T) :
    Continuous (restoreTime T hT H hle) :=
  (continuous_subtype_val.div_const (T : ℝ)).subtype_mk _

private def restoreContinuous (T : ℝ≥0) (hT : 0 < T) (H : ℝ≥0) (hle : H ≤ T)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ × ℝ)) : ContinuousHorizonPath H (WithLp 2 (ℝ × ℝ)) where
  toFun t := WithLp.toLp 2
    (√(T : ℝ) * (f (restoreTime T hT H hle t)).1,
     √(T : ℝ) * (f (restoreTime T hT H hle t)).2)
  continuous_toFun := by
    have hf := f.continuous.comp (continuous_restoreTime T hT H hle)
    exact (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
      ((continuous_const.mul hf.fst).prodMk (continuous_const.mul hf.snd))

/-- We return to the Euclidean plane and the Skorokhod topology on [0,H]. -/
def restorePath (T : ℝ≥0) (hT : 0 < T) (H : ℝ≥0) (hle : H ≤ T)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ × ℝ)) : CadlagInterval H (WithLp 2 (ℝ × ℝ)) :=
  (restoreContinuous T hT H hle f).toCadlag

theorem restorePath_apply (T : ℝ≥0) (hT : 0 < T) (H : ℝ≥0) (hle : H ≤ T)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ × ℝ)) (t : Horizon H) :
    restorePath T hT H hle f t = WithLp.toLp 2
      (√(T : ℝ) * (f (restoreTime T hT H hle t)).1,
       √(T : ℝ) * (f (restoreTime T hT H hle t)).2) := rfl

theorem continuous_restorePath (T : ℝ≥0) (hT : 0 < T) (H : ℝ≥0) (hle : H ≤ T) :
    Continuous (restorePath T hT H hle) := by
  have hc : Continuous (restoreContinuous T hT H hle) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have he : Continuous (fun x : C(Set.Icc (0 : ℝ) 1, ℝ × ℝ) × Horizon H =>
        x.1 (restoreTime T hT H hle x.2)) :=
      continuous_fst.eval ((continuous_restoreTime T hT H hle).comp continuous_snd)
    exact (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
      ((continuous_const.mul he.fst).prodMk (continuous_const.mul he.snd))
  exact continuous_toCadlag.comp hc

theorem restorePath_unitBrownian (T : ℝ≥0) (hT : 0 < T) (H : ℝ≥0) (hle : H ≤ T)
    (M : StandardPlanarBrownianModel) :
    restorePath T hT H hle ∘ unitBrownian T M = M.path H := by
  funext ω
  apply Subtype.ext
  funext t
  have h : 0 < (T : ℝ) := hT
  have ht : T * ⟨(restoreTime T hT H hle t).val, (restoreTime T hT H hle t).property.1⟩ =
      Real.toNNReal t.val := by
    apply NNReal.eq
    change (T : ℝ) * (t.val / (T : ℝ)) = ((Real.toNNReal t.val : ℝ≥0) : ℝ)
    rw [Real.coe_toNNReal _ t.property.1]
    exact mul_div_cancel₀ _ h.ne'
  change restorePath T hT H hle (unitBrownian T M ω) t =
    brownianPath H M.B M.isStandard.cont ω t
  rw [restorePath_apply, brownianPath_apply]
  simp only [unitBrownian, ContinuousMap.coe_mk, ht, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_mul]

end
end SquareIce.Whitt.Planar
