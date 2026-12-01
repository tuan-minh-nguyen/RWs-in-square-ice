import SquareIce.Analysis.O3CellMixingAverage

open scoped BigOperators
open MeasureTheory
namespace SquareIce.CellAveraging
noncomputable section

/- Literal downstream statements, copied from the source signatures. -/
example {N : ℕ} (k : Fin N × Fin N) (d : ℕ) :
    (nearbyCells k d).card≤(2*d+1)^2 := by
  exact card_nearbyCells_le k d

example
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (X : Fin N × Fin N → Ω → ℝ)
    (hprod : ∀ k l, Integrable (fun ω => X k ω*X l ω) μ) :
    (∫ ω, (((N:ℝ)^2)⁻¹*∑ k : Fin N × Fin N,X k ω)^2 ∂μ) =
      (((N:ℝ)^2)⁻¹)^2*
        ∑ k : Fin N × Fin N,∑ l : Fin N × Fin N,
          ∫ ω, X k ω*X l ω ∂μ := by
  exact integral_gridAverage_sq_eq μ X hprod

example
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (hN : 0<N) (X : Fin N × Fin N → Ω → ℝ)
    (hprod : ∀ k l, Integrable (fun ω => X k ω*X l ω) μ)
    (d : ℕ) {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hnear : ∀ k l, l ∈ nearbyCells k d → (∫ ω,X k ω*X l ω ∂μ)≤A)
    (hfar : ∀ k l, l ∉ nearbyCells k d → (∫ ω,X k ω*X l ω ∂μ)≤B) :
    (∫ ω, (((N:ℝ)^2)⁻¹*∑ k : Fin N × Fin N,X k ω)^2 ∂μ)≤
      A*((2*(d:ℝ)+1)/(N:ℝ))^2+B := by
  exact integral_gridAverage_sq_le_of_covariance μ hN X hprod d hA hB hnear hfar

example {N T d p : ℝ}
    (hN : 1≤N) (hT : 1≤T) (hTN : T≤N) (hp : 0≤p)
    (hd : Real.sqrt (N*T)≤d) (hd' : d≤Real.sqrt (N*T)+1) :
    ((2*d+1)/N)^2+(T/d)^p≤
      26*(T/N)^(min 1 (p/2)) := by
  exact near_far_scale_bound hN hT hTN hp hd hd'

end
end SquareIce.CellAveraging
