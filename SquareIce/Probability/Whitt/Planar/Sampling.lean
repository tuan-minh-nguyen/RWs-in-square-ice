import SquareIce.Probability.Whitt.Planar.Bracket
import SquareIce.Probability.Whitt.Planar.JointSums
import SquareIce.Probability.Whitt.Planar.Polygon
import SquareIce.Probability.Whitt.Scalar.Approximation

/-! # Joint convergence on a common deterministic grid

We choose the mesh small enough for the conditional Lindeberg conditions of
both components and the three predictable variances. We allow further
refinements when approximating the original càdlàg processes.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped NNReal Topology

namespace SquareIce.Whitt.Planar

open Scalar

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']

/-- A common sequence of grids suffices for joint path convergence.
The three rates correspond to the two components and their sum. -/
theorem exists_grid_tendsto (M N : ℕ → ℝ≥0 → Ω → ℝ) (F : ℕ → Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hM : ∀ n, Martingale (M n) (F n) P) (h2M : ∀ n s, MemLp (M n s) 2 P)
    (hN : ∀ n, Martingale (N n) (F n) P) (h2N : ∀ n s, MemLp (N n s) 2 P)
    {B C D : ℕ → ℝ≥0 → Ω → ℝ}
    (hBM : Bracket P F M B 1) (hBN : Bracket P F N C 1) (hBS : Bracket P F (M + N) D 2)
    (hLM : ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ n, R n ≤ r n) →
      let A := MartDiffArray.ofGrid M F P hM h2M (fun n => regularGrid 1 (r n))
        (fun n => regularGrid_mono 1 (r n)) r
      ∀ ε, 0 < ε → TendstoInMeasure P (fun n => A.lindeberg n ε) atTop 0)
    (hLN : ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ n, R n ≤ r n) →
      let A := MartDiffArray.ofGrid N F P hN h2N (fun n => regularGrid 1 (r n))
        (fun n => regularGrid_mono 1 (r n)) r
      ∀ ε, 0 < ε → TendstoInMeasure P (fun n => A.lindeberg n ε) atTop 0)
    {Y : Ω' → C(Set.Icc (0 : ℝ) 1, ℝ × ℝ)} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (hY : AEMeasurable Y Q)
    (hG : ∀ I : Finset (Set.Icc (0 : ℝ) 1), IsGaussianProcess
      (fun (i : Fin 2 × I) ω => if i.1 = 0 then (Y ω i.2).1 else (Y ω i.2).2) Q)
    (hmean : ∀ (I : Finset (Set.Icc (0 : ℝ) 1)) (i : Fin 2 × I),
      Q[fun ω => if i.1 = 0 then (Y ω i.2).1 else (Y ω i.2).2] = 0)
    (hcov : ∀ (I : Finset (Set.Icc (0 : ℝ) 1)) (i j : Fin 2 × I),
      cov[fun ω => if i.1 = 0 then (Y ω i.2).1 else (Y ω i.2).2,
          fun ω => if j.1 = 0 then (Y ω j.2).1 else (Y ω j.2).2; Q] =
        if i.1 = j.1 then min (i.2 : ℝ) (j.2 : ℝ) else 0) :
    ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ n, R n ≤ r n) →
      TendstoInDistribution (fun n ω => (gridPolygon (M n) (r n) ω).prodMk
        (gridPolygon (N n) (r n) ω)) atTop Y (fun _ => P) Q := by
  obtain ⟨V, hV⟩ := exists_regularGrid_condVar M F P hM h2M hBM.compensated hBM.continuous
    hBM.mono hBM.zero (by simpa only [one_mul] using hBM.limit)
  obtain ⟨W, hW⟩ := exists_regularGrid_condVar N F P hN h2N hBN.compensated hBN.continuous
    hBN.mono hBN.zero (by simpa only [one_mul] using hBN.limit)
  have hS (n) : Martingale ((M + N) n) (F n) P := (hM n).add (hN n)
  have h2S (n s) : MemLp ((M + N) n s) 2 P := (h2M n s).add (h2N n s)
  obtain ⟨U, hU⟩ := exists_regularGrid_condVar_linear (M + N) F P hS h2S hBS.compensated
    hBS.continuous hBS.mono hBS.zero zero_lt_two hBS.limit
  obtain ⟨L, hL⟩ := hLM
  obtain ⟨K, hK⟩ := hLN
  refine ⟨fun n => V n + W n + U n + L n + K n + n, fun r hr => ?_⟩
  dsimp only at hr
  have ht : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_add_left n _).trans (hr n)) tendsto_id
  let t n := regularGrid 1 (r n)
  have hm (n) : Monotone (t n) := regularGrid_mono 1 (r n)
  let A := MartDiffArray.ofGrid M F P hM h2M t hm r
  let E := MartDiffArray.ofGrid N F P hN h2N t hm r
  have hA := hV r (fun n => by specialize hr n; omega) ht
  have hE := hW r (fun n => by specialize hr n; omega) ht
  have hLA := hL r (fun n => by specialize hr n; omega)
  have hLE := hK r (fun n => by specialize hr n; omega)
  refine tendstoInDistribution_planarPolygon A E ht rfl hA hE hLA hLE hY ?_
  intro I
  refine tendstoInDistribution_planarPartialSums A E (fun i : I => i.val) rfl rfl
    hA hE ?_ hLA hLE (hG I) (hmean I) (hcov I)
  have hU' := hU r (fun n => by specialize hr n; omega) ht
  intro x hx
  refine (hU' x hx).congr_left fun n => ae_of_all _ fun ω => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : (M + N) n (t n (j + 1)) - (M + N) n (t n j) = A.d n j + E.d n j := by
    change M n _ + N n _ - (M n _ + N n _) =
      M n (t n (j + 1)) - M n (t n j) + (N n (t n (j + 1)) - N n (t n j))
    abel
  change (P[fun z => (((M + N) n (t n (j + 1)) - (M + N) n (t n j)) z) ^ 2 | A.𝓕 n j]) ω = _
  rw [hd]
  rfl

end SquareIce.Whitt.Planar
