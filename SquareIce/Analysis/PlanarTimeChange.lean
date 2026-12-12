import SquareIce.Probability.QuenchedJ1Statement

/-! # Extending a bounded Skorokhod time change

We retain the prescribed time change on the closed interval and fix
each later time. We also compare the two interval metrics.
-/

set_option autoImplicit false

open scoped NNReal

namespace SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

variable {U : ℝ≥0}

private def extendOnInterval (e : TimeChange U) (t : ℝ≥0) : ℝ≥0 :=
  if h : t ≤ U then
    let u := e ⟨t, t.coe_nonneg, NNReal.coe_le_coe.mpr h⟩
    ⟨u.1, u.2.1⟩
  else t

private theorem extendOnInterval_le (e : TimeChange U) {t : ℝ≥0} (h : t ≤ U) :
    extendOnInterval e t =
      let u := e ⟨t, t.coe_nonneg, NNReal.coe_le_coe.mpr h⟩
      (⟨u.1, u.2.1⟩ : ℝ≥0) := by
  unfold extendOnInterval
  exact dif_pos h

private theorem extendOnInterval_gt (e : TimeChange U) {t : ℝ≥0} (h : U < t) :
    extendOnInterval e t = t := by
  unfold extendOnInterval
  exact dif_neg h.not_ge

private theorem extendOnInterval_inverse (e : TimeChange U) :
    Function.LeftInverse (extendOnInterval e.symm) (extendOnInterval e) := by
  intro t
  by_cases h : t ≤ U
  · let u : Horizon U := ⟨t, t.coe_nonneg, NNReal.coe_le_coe.mpr h⟩
    have hu : (⟨(e u).1, (e u).2.1⟩ : ℝ≥0) ≤ U := NNReal.coe_le_coe.mp (e u).2.2
    rw [extendOnInterval_le e h, extendOnInterval_le e.symm hu]
    apply NNReal.eq
    exact congrArg (fun v : Horizon U => v.1) (e.symm_apply_apply u)
  · rw [extendOnInterval_gt e (lt_of_not_ge h), extendOnInterval_gt e.symm (lt_of_not_ge h)]

private theorem strictMono_extendOnInterval (e : TimeChange U) :
    StrictMono (extendOnInterval e) := by
  intro s t hst
  by_cases ht : t ≤ U
  · have hs := hst.le.trans ht
    rw [extendOnInterval_le e hs, extendOnInterval_le e ht]
    exact NNReal.coe_lt_coe.mp (e.strictMono
      (show (⟨s, s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩ : Horizon U) <
        ⟨t, t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩ from NNReal.coe_lt_coe.mpr hst))
  · rw [extendOnInterval_gt e (lt_of_not_ge ht)]
    by_cases hs : s ≤ U
    · rw [extendOnInterval_le e hs]
      exact lt_of_le_of_lt (NNReal.coe_le_coe.mp
        (e ⟨s, s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩).2.2) (lt_of_not_ge ht)
    · rw [extendOnInterval_gt e (lt_of_not_ge hs)]
      exact hst

/-- The extension of a time change of $[0,U]$ by the identity on $(U,∞)$. -/
def extendTimeChange (e : TimeChange U) : ℝ≥0 ≃o ℝ≥0 where
  toFun := extendOnInterval e
  invFun := extendOnInterval e.symm
  left_inv := extendOnInterval_inverse e
  right_inv := extendOnInterval_inverse e.symm
  map_rel_iff' := (strictMono_extendOnInterval e).le_iff_le

theorem extendTimeChange_apply (e : TimeChange U) (t : Horizon U) :
    extendTimeChange e (Real.toNNReal t.1) = Real.toNNReal (e t).1 := by
  have ht (s : Horizon U) : Real.toNNReal s.1 = ⟨s.1, s.2.1⟩ :=
    NNReal.eq (Real.coe_toNNReal _ s.2.1)
  rw [ht t, ht (e t)]
  exact extendOnInterval_le e (show (⟨t.1, t.2.1⟩ : ℝ≥0) ≤ U from NNReal.coe_le_coe.mp t.2.2)

theorem extendTimeChange_of_lt (e : TimeChange U) {t : ℝ≥0} (ht : U < t) :
    extendTimeChange e t = t := by
  exact extendOnInterval_gt e ht

theorem edist_toNNReal_horizon (s t : Horizon U) :
    edist (Real.toNNReal s.1) (Real.toNNReal t.1) = edist s t := by
  change edist (↑(Real.toNNReal s.1) : ℝ) (↑(Real.toNNReal t.1) : ℝ) = edist s.1 t.1
  rw [Real.coe_toNNReal _ s.2.1, Real.coe_toNNReal _ t.2.1]

end
end SquareIce.FullPlaneWalk.QuenchedJ1
