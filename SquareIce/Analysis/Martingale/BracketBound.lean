import SquareIce.Analysis.Martingale.CommonBracket

/-! # The error in the integrated bracket on the common extension -/

set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable (U : ℕ → Rect) (n : ℕ) (R : ℝ) (P : Datum2)

lemma commonBracketDensity_nonneg (a : CommonEnvironment U) :
    0 ≤ commonBracketDensity U n R P a :=
  Finset.sum_nonneg fun i _ => add_nonneg
    (mul_nonneg (currentForwardRate_nonneg a.1.1 0 i) (sq_nonneg _))
    (mul_nonneg (currentBackwardRate_nonneg a.1.1 0 i) (sq_nonneg _))

lemma commonDensity_nonneg {s : ℝ} (hs : 0 < s) (e : Bool) (a : CommonEnvironment U) :
    0 ≤ commonDensity U n R P s e a := by
  have h := planar_densities_nonneg R (U n) P hs (commonProjection U n a) 0
  cases e
  · exact h.1
  · exact h.2

lemma commonBracketError_le {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (a : CommonEnvironment U) :
    |commonBracketError U n R P a| ≤ η * commonDensity U n R P s false a +
      (s / η) * commonDensity U n R P s true a := by
  let d := commonDensity U n R P s false a
  let g := commonDensity U n R P s true a
  have hd : 0 ≤ d := commonDensity_nonneg U n R P hs false a
  have hg : 0 ≤ g := commonDensity_nonneg U n R P hs true a
  refine (common_qbrack U n R P hs a).2.trans (Real.sqrt_le_iff.mpr ⟨?_, ?_⟩)
  · exact add_nonneg (mul_nonneg hη.le hd) (mul_nonneg (div_nonneg hs.le hη.le) hg)
  · change s * g * d / 2 ≤ (η * d + s / η * g) ^ 2
    have he : η * d * (s / η * g) = s * g * d := by field_simp
    nlinarith only [he, sq_nonneg (η * d), sq_nonneg (s / η * g),
      mul_nonneg (mul_nonneg hs.le hg) hd]

lemma monotone_commonOccupation {F : CommonEnvironment U → ℝ} (hF : ∀ a, 0 ≤ F a)
    (a : CommonEnvironment U) (z : QuenchedSpace) :
    Monotone (fun t => commonOccupation U F a 0 t z) := by
  intro u v huv
  let Y (k : ℕ) := F (commonTranslate U (walkState 0 z.2 k) a)
  exact setIntegral_mono_set ((realizedJumpClock z.1).integrableOn_Ioc_subordinate Y)
    (ae_of_all _ fun _ => hF _) (Eventually.of_forall fun _ h => ⟨h.1, h.2.trans huv⟩)

/-- We integrate the bracket identity at a fixed time on each trajectory. -/
theorem commonOccupation_bracket_le {s η : ℝ} (hs : 0 < s) (hη : 0 < η)
    (a : CommonEnvironment U) (u : ℝ) (z : QuenchedSpace) :
    let I (F : CommonEnvironment U → ℝ) := commonOccupation U F a 0 u z
    let d := commonDensity U n R P s false
    let g := commonDensity U n R P s true
    let v := commonDivergence U (commonBracketCurrent U n R P)
    |I (commonBracketDensity U n R P) - (I d / 2 - I v / 2)| ≤ η * I d + s / η * I g := by
  intro I d g v
  let b := commonBracketDensity U n R P
  let e := commonBracketError U n R P
  let Y (t : ℝ) := commonTranslate U (walkState 0 z.2 ((realizedJumpClock z.1).count t)) a
  let ν := volume.restrict (Ioc 0 u)
  have hi (F : CommonEnvironment U → ℝ) : Integrable (fun t => F (Y t)) ν :=
    (realizedJumpClock z.1).integrableOn_Ioc_subordinate
      (fun k => F (commonTranslate U (walkState 0 z.2 k) a))
  have he : I b = I d / 2 - I v / 2 + I e := by
    change (∫ t, b (Y t) ∂ν) = _
    have hb (t) : b (Y t) = d (Y t) / 2 - v (Y t) / 2 + e (Y t) :=
      (common_qbrack U n R P hs _).1
    simp_rw [hb]
    have hsub : Integrable (fun t => d (Y t) / 2 - v (Y t) / 2) ν :=
      ((hi d).div_const 2).sub ((hi v).div_const 2)
    rw [integral_add hsub (hi e),
      integral_sub ((hi d).div_const 2) ((hi v).div_const 2), integral_div, integral_div]
    rfl
  change |I b - _| ≤ _
  rw [he, add_sub_cancel_left]
  calc
    _ ≤ ∫ t, |e (Y t)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ t, η * d (Y t) + s / η * g (Y t) ∂ν :=
      integral_mono (hi e).abs (((hi d).const_mul η).add ((hi g).const_mul (s / η)))
        fun _ => commonBracketError_le U n R P hs hη _
    _ = _ := by
      rw [integral_add ((hi d).const_mul η) ((hi g).const_mul (s / η)),
        integral_const_mul, integral_const_mul]
      rfl

end
end SquareIce.FiniteCell.ShortInterval
