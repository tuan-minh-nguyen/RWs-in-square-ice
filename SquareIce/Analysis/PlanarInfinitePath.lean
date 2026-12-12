import SquareIce.Probability.QuenchedJ1Statement

/-! # The walk and Brownian motion on the nonnegative time axis

We take a single path on $[0,∞)$ and require its restriction to each
compact time interval $[0,U]$ to be càdlàg. We identify the restrictions
of the accelerated walk and Brownian motion with the bounded paths in
the statement of Theorem 1.1.
-/

set_option autoImplicit false

open Filter Set
open scoped NNReal Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- A planar path with right continuity and left limits on each bounded horizon. -/
structure InfinitePath where
  val : ℝ≥0 → WithLp 2 (ℝ × ℝ)
  cadlag : ∀ U : ℝ≥0,
    (∀ t : Horizon U, ContinuousWithinAt (fun s : Horizon U => val (Real.toNNReal s.1)) (Ioi t) t) ∧
    (∀ t : Horizon U, ∃ l, Tendsto (fun s : Horizon U => val (Real.toNNReal s.1)) (𝓝[<] t) (𝓝 l))

/-- The same path observed through time $U$. -/
def InfinitePath.restrict (U : ℝ≥0) (x : InfinitePath) :
    CadlagInterval U (WithLp 2 (ℝ × ℝ)) :=
  ⟨fun s => x.val (Real.toNNReal s.1), x.cadlag U⟩

private lemma scaled_restriction (U T : ℝ≥0) (a : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    (fun t : Horizon U => if T = 0 then 0 else
      normalizedRealPath T a start z (Real.toNNReal t.1)) =
      (scaledSquareIcePath U T a start z).val := by
  funext t
  rw [Real.coe_toNNReal _ t.2.1]
  by_cases hT : T = 0
  · rw [if_pos hT, hT]
    exact (scaledSquareIcePath_apply_zero U a start z t).symm
  · rw [if_neg hT]
    exact (scaledSquareIcePath_apply_of_ne_zero hT a start z t).symm

/-- The accelerated walk on the original clock and sequence of choices.
At $T=0$ we retain the zero path convention of the bounded paths. -/
def scaledInfinitePath (T : ℝ≥0) (a : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) : InfinitePath where
  val t := if T = 0 then 0 else normalizedRealPath T a start z t
  cadlag U := by
    rw [scaled_restriction U T a start z]
    exact (scaledSquareIcePath U T a start z).property

@[simp] theorem restrict_scaledInfinitePath (U T : ℝ≥0) (a : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    InfinitePath.restrict U (scaledInfinitePath T a start z) = scaledSquareIcePath U T a start z :=
  Subtype.ext (scaled_restriction U T a start z)

/-- Both Brownian coordinates are taken on the same sample path for all times. -/
def StandardPlanarBrownianModel.infinitePath (M : StandardPlanarBrownianModel)
    (ω : M.Ω) : InfinitePath where
  val t := WithLp.toLp 2 (M.B 0 t ω, M.B 1 t ω)
  cadlag U := (M.path U ω).property

@[simp] theorem restrict_infinitePath (U : ℝ≥0) (M : StandardPlanarBrownianModel) (ω : M.Ω) :
    InfinitePath.restrict U (M.infinitePath ω) = M.path U ω := rfl

end
end SquareIce.FullPlaneWalk.QuenchedJ1
