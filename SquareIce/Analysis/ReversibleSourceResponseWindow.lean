/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

A reversible-minimizer source window for the full-minimizer response defect.
-/
import SquareIce.Analysis.ReversibleResponseLowerWindow
import SquareIce.Analysis.ActualDualSkewEnergy

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- The skew field at the reversible minimizer controls the defect at the
full minimizer.  The only additional input is a relative bound on the skew
operator by the literal symmetric form, at the same mass.  This is a square-root
form with no division by the defect. -/
theorem sqrt_mass_mul_norm_skew_reversibleMinimizer_le
    {lambda C : ℝ} (hlambda : 0 < lambda) (hC : 0 ≤ C)
    (hA : ∀ v : E, ‖P.A v‖ ^ 2 ≤ C * P.hEnergy lambda v) (V : E) :
    Real.sqrt lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ ≤
      (lambda + ‖P.S‖ + Real.sqrt C * Real.sqrt lambda) *
        Real.sqrt (P.responseMinimizerDefect hlambda V) := by
  let x : E := (P.minusEquiv hlambda).symm V
  let y : E := (P.hEquiv hlambda).symm V
  let d : E := x - y
  let g : ℝ := P.responseMinimizerDefect hlambda V
  let B : ℝ := lambda + ‖P.S‖
  have hB : 0 < B := add_pos_of_pos_of_nonneg hlambda (norm_nonneg _)
  have hg : 0 ≤ g := P.responseMinimizerDefect_nonneg hlambda V
  have hfloor := P.mass_mul_norm_skew_fullMinimizer_sq_div_add_opNorm_sq_le_defect
    hlambda V
  change lambda * ‖P.A x‖ ^ 2 / B ^ 2 ≤ g at hfloor
  have hfloor' : lambda * ‖P.A x‖ ^ 2 ≤ g * B ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hB)).mp hfloor
  have hAd : ‖P.A d‖ ^ 2 ≤ C * g := by
    change ‖P.A d‖ ^ 2 ≤ C * P.hEnergy lambda d
    exact hA d
  have hy : y = x - d := by
    dsimp [d]
    abel
  have htriangle : ‖P.A y‖ ≤ ‖P.A x‖ + ‖P.A d‖ := by
    rw [hy, map_sub]
    exact norm_sub_le _ _
  have hq : Real.sqrt lambda ^ 2 = lambda := Real.sq_sqrt hlambda.le
  have hr : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg
  have hc : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC
  have hsq : (Real.sqrt lambda * ‖P.A x‖) ^ 2 ≤
      (B * Real.sqrt g) ^ 2 := by
    calc
      (Real.sqrt lambda * ‖P.A x‖) ^ 2 = lambda * ‖P.A x‖ ^ 2 := by
        rw [mul_pow, hq]
      _ ≤ g * B ^ 2 := hfloor'
      _ = (B * Real.sqrt g) ^ 2 := by
        rw [mul_pow, hr]
        ring
  have hx : Real.sqrt lambda * ‖P.A x‖ ≤ B * Real.sqrt g :=
    (sq_le_sq₀
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_nonneg hB.le (Real.sqrt_nonneg _))).mp hsq
  have hdsq : ‖P.A d‖ ^ 2 ≤ (Real.sqrt C * Real.sqrt g) ^ 2 := by
    calc
      ‖P.A d‖ ^ 2 ≤ C * g := hAd
      _ = (Real.sqrt C * Real.sqrt g) ^ 2 := by rw [mul_pow, hc, hr]
  have hd : ‖P.A d‖ ≤ Real.sqrt C * Real.sqrt g :=
    (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hdsq
  change Real.sqrt lambda * ‖P.A y‖ ≤
    (B + Real.sqrt C * Real.sqrt lambda) * Real.sqrt g
  calc
    Real.sqrt lambda * ‖P.A y‖ ≤
        Real.sqrt lambda * (‖P.A x‖ + ‖P.A d‖) :=
      mul_le_mul_of_nonneg_left htriangle (Real.sqrt_nonneg _)
    _ = Real.sqrt lambda * ‖P.A x‖ + Real.sqrt lambda * ‖P.A d‖ := by ring
    _ ≤ B * Real.sqrt g +
        Real.sqrt lambda * (Real.sqrt C * Real.sqrt g) :=
      add_le_add hx (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _))
    _ = (B + Real.sqrt C * Real.sqrt lambda) * Real.sqrt g := by ring

/-- Divided polynomial form of the reversible-minimizer source window.  The
result is `lambda * |A y|²` on the left, not the withdrawn `R*lambda²`
comparison and not a logarithmic response premise. -/
theorem mass_mul_norm_skew_reversibleMinimizer_sq_div_le_defect
    {lambda C : ℝ} (hlambda : 0 < lambda) (hC : 0 ≤ C)
    (hA : ∀ v : E, ‖P.A v‖ ^ 2 ≤ C * P.hEnergy lambda v) (V : E) :
    lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 /
        (lambda + ‖P.S‖ + Real.sqrt C * Real.sqrt lambda) ^ 2 ≤
      P.responseMinimizerDefect hlambda V := by
  let g : ℝ := P.responseMinimizerDefect hlambda V
  let K : ℝ := lambda + ‖P.S‖ + Real.sqrt C * Real.sqrt lambda
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hg : 0 ≤ g := P.responseMinimizerDefect_nonneg hlambda V
  have hmain := P.sqrt_mass_mul_norm_skew_reversibleMinimizer_le
    hlambda hC hA V
  change Real.sqrt lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ ≤
    K * Real.sqrt g at hmain
  change lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 / K ^ 2 ≤ g
  apply (div_le_iff₀ (sq_pos_of_pos hK)).2
  have hsq := (sq_le_sq₀
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg hK.le (Real.sqrt_nonneg _))).2 hmain
  calc
    lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 =
        (Real.sqrt lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlambda.le]
    _ ≤ (K * Real.sqrt g) ^ 2 := hsq
    _ = g * K ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hg]
      ring

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel

noncomputable section

/-- The four-arrow ice-rule estimate is a relative form bound at every
nonnegative mass for the literal dissipative/skew pair. -/
theorem norm_sq_skewPart_le_four_dissipativeSkewPair_hEnergy
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 ≤ lambda) (v : D.H) :
    ‖D.dissipativeSkewPair.A v‖ ^ 2 ≤
      4 * D.dissipativeSkewPair.hEnergy lambda v := by
  have hice := norm_sq_skewPart_le_four_dirichletEnergy D v
  rw [D.dissipativeSkewPair_hEnergy]
  change ‖D.skewPart v‖ ^ 2 ≤ _
  have hmass : 0 ≤ lambda * ‖v‖ ^ 2 := mul_nonneg hlambda (sq_nonneg _)
  nlinarith

/-- The actual square-ice defect is bounded below by the skew field at the
reversible minimizer.  The constant four is the already proved ice-rule
constant; no spectral-window or full-minimizer nondegeneracy premise is added. -/
theorem mass_mul_norm_skew_reversibleMinimizer_sq_div_le_defect
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    lambda * ‖D.skewPart ((D.dissipativeSkewPair.hEquiv hlambda).symm V)‖ ^ 2 /
        (lambda + ‖D.dissipativeSkewPair.S‖ + 2 * Real.sqrt lambda) ^ 2 ≤
      D.dissipativeSkewPair.responseMinimizerDefect hlambda V := by
  have h := D.dissipativeSkewPair.mass_mul_norm_skew_reversibleMinimizer_sq_div_le_defect
    (C := 4) hlambda (by norm_num)
    (norm_sq_skewPart_le_four_dissipativeSkewPair_hEnergy D hlambda.le) V
  norm_num at h ⊢
  exact h

end

end SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

namespace SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel

/-- Nonvanishing at the reversible minimizer is a sufficient, genuinely
source-side nondegeneracy condition for strict positivity of the exact defect. -/
theorem responseMinimizerDefect_pos_of_skew_reversibleMinimizer_ne_zero
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H)
    (hskew : D.skewPart ((D.dissipativeSkewPair.hEquiv hlambda).symm V) ≠ 0) :
    0 < D.dissipativeSkewPair.responseMinimizerDefect hlambda V := by
  have hB : 0 < lambda + ‖D.dissipativeSkewPair.S‖ + 2 * Real.sqrt lambda := by
    positivity
  have hfloor := mass_mul_norm_skew_reversibleMinimizer_sq_div_le_defect D hlambda V
  exact (div_pos
    (mul_pos hlambda (sq_pos_of_pos (norm_pos_iff.mpr hskew)))
    (sq_pos_of_pos hB)).trans_le hfloor

end SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.FullPlaneWalk
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

noncomputable section

variable (D : StationaryModel)

/-- Physical response-amplitude window computed at the reversible minimizer.
The existing factor-two response normalization and the `lambda²` numerator are
unchanged; only the proved ice-rule correction `2*sqrt lambda` is added to the
old symmetric denominator. -/
theorem sq_mass_mul_skew_reversibleMinimizer_norm_sq_div_le_responseAmplitude
    {lambda : ℝ} (hlambda : 0 < lambda) {V : D.H} (hV : V ≠ 0) :
    lambda ^ 2 * ‖D.skewPart ((D.dissipativeSkewPair.hEquiv hlambda).symm V)‖ ^ 2 /
        ((lambda + ‖D.dissipativeSkewPair.S‖ + 2 * Real.sqrt lambda) ^ 2 * ‖V‖ ^ 2) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
        D.massiveResponse hlambda V - 1 := by
  let P := D.dissipativeSkewPair
  let B : ℝ := lambda + ‖P.S‖ + 2 * Real.sqrt lambda
  let g : ℝ := P.responseMinimizerDefect hlambda V
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hnorm : 0 < ‖V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV)
  have hfloor := ActualDualSkew.mass_mul_norm_skew_reversibleMinimizer_sq_div_le_defect
    D hlambda V
  have hamplitude := D.mass_mul_defect_div_norm_sq_le_dualEnergy_responseAmplitude
    hlambda hV
  change lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 / B ^ 2 ≤ g at hfloor
  change lambda * g / ‖V‖ ^ 2 ≤
    2 * P.hMinusEnergy hlambda V / D.massiveResponse hlambda V - 1 at hamplitude
  change lambda ^ 2 * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 /
      (B ^ 2 * ‖V‖ ^ 2) ≤
    2 * P.hMinusEnergy hlambda V / D.massiveResponse hlambda V - 1
  calc
    lambda ^ 2 * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 /
        (B ^ 2 * ‖V‖ ^ 2) =
      lambda * (lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 / B ^ 2) /
        ‖V‖ ^ 2 := by
          field_simp [hB.ne', hnorm.ne']
    _ ≤ lambda * g / ‖V‖ ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfloor hlambda.le) (sq_nonneg _)
    _ ≤ 2 * P.hMinusEnergy hlambda V / D.massiveResponse hlambda V - 1 := hamplitude

/-- On the whole unit mass interval, the source-window denominator has one
explicit scale-uniform bound `|S| + 3`.  This remains a coefficient relation,
not an assertion that the reversible source itself has a logarithmic window. -/
theorem sq_mass_mul_skew_reversibleMinimizer_norm_sq_div_uniform_le_responseAmplitude
    {lambda : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    {V : D.H} (hV : V ≠ 0) :
    lambda ^ 2 * ‖D.skewPart ((D.dissipativeSkewPair.hEquiv hlambda).symm V)‖ ^ 2 /
        ((‖D.dissipativeSkewPair.S‖ + 3) ^ 2 * ‖V‖ ^ 2) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
        D.massiveResponse hlambda V - 1 := by
  let P := D.dissipativeSkewPair
  let B : ℝ := lambda + ‖P.S‖ + 2 * Real.sqrt lambda
  let K : ℝ := ‖P.S‖ + 3
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hnorm : 0 < ‖V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV)
  have hsqrt : Real.sqrt lambda ≤ 1 := by
    have h := Real.sqrt_le_sqrt hlambda1
    simpa using h
  have hBK : B ≤ K := by
    dsimp [B, K]
    linarith
  have hden : B ^ 2 * ‖V‖ ^ 2 ≤ K ^ 2 * ‖V‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ((sq_le_sq₀ hB.le hK.le).2 hBK) (sq_nonneg _)
  have hdenpos : 0 < B ^ 2 * ‖V‖ ^ 2 := mul_pos (sq_pos_of_pos hB) hnorm
  have hexact := D.sq_mass_mul_skew_reversibleMinimizer_norm_sq_div_le_responseAmplitude
    hlambda hV
  change lambda ^ 2 * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 /
      (B ^ 2 * ‖V‖ ^ 2) ≤
    2 * P.hMinusEnergy hlambda V / D.massiveResponse hlambda V - 1 at hexact
  change lambda ^ 2 * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 /
      (K ^ 2 * ‖V‖ ^ 2) ≤
    2 * P.hMinusEnergy hlambda V / D.massiveResponse hlambda V - 1
  exact (div_le_div_of_nonneg_left (by positivity) hdenpos hden).trans hexact

/-- The reversible source fields also enter a genuine weighted mass-ladder
summability inequality.  Its left side contains no full-minimizer skew field
and no assumed response amplitude; the right side is the exact dual-energy
increment from the existing defect ladder. -/
theorem sum_massStep_mul_sq_mass_mul_skew_reversibleMinimizer_le
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hmstep : ∀ n, m (n + 1) < m n)
    {V : D.H} (hV : V ≠ 0) (N : ℕ) :
    let P := D.dissipativeSkewPair
    (∑ n ∈ Finset.range N,
      (m n - m (n + 1)) * P.hMinusEnergy (hm n) V *
        (m n ^ 2 * ‖D.skewPart ((P.hEquiv (hm n)).symm V)‖ ^ 2 /
          ((m n + ‖P.S‖ + 2 * Real.sqrt (m n)) ^ 2 * ‖V‖ ^ 2))) ≤
      4 * (P.dualEnergyAtMass V (m N) - P.dualEnergyAtMass V (m 0)) := by
  let P := D.dissipativeSkewPair
  have hnorm : 0 < ‖V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV)
  have hterm (n : ℕ) :
      m n ^ 2 * ‖D.skewPart ((P.hEquiv (hm n)).symm V)‖ ^ 2 /
          ((m n + ‖P.S‖ + 2 * Real.sqrt (m n)) ^ 2 * ‖V‖ ^ 2) ≤
        m n * P.responseMinimizerDefect (hm n) V / ‖V‖ ^ 2 := by
    let B : ℝ := m n + ‖P.S‖ + 2 * Real.sqrt (m n)
    have hB : 0 < B := by
      have hmn := hm n
      dsimp [B]
      positivity
    have hfloor := ActualDualSkew.mass_mul_norm_skew_reversibleMinimizer_sq_div_le_defect
      D (hm n) V
    change m n * ‖P.A ((P.hEquiv (hm n)).symm V)‖ ^ 2 / B ^ 2 ≤
      P.responseMinimizerDefect (hm n) V at hfloor
    change m n ^ 2 * ‖P.A ((P.hEquiv (hm n)).symm V)‖ ^ 2 /
        (B ^ 2 * ‖V‖ ^ 2) ≤
      m n * P.responseMinimizerDefect (hm n) V / ‖V‖ ^ 2
    calc
      m n ^ 2 * ‖P.A ((P.hEquiv (hm n)).symm V)‖ ^ 2 /
          (B ^ 2 * ‖V‖ ^ 2) =
        m n * (m n * ‖P.A ((P.hEquiv (hm n)).symm V)‖ ^ 2 / B ^ 2) /
          ‖V‖ ^ 2 := by
            field_simp [hB.ne', hnorm.ne']
      _ ≤ m n * P.responseMinimizerDefect (hm n) V / ‖V‖ ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfloor (hm n).le) (sq_nonneg _)
  have hladder := D.sum_massStep_mul_mass_mul_defect_le_four_dualEnergy_sub
    m hm hmstep hV N
  dsimp only at hladder ⊢
  calc
    (∑ n ∈ Finset.range N,
      (m n - m (n + 1)) * P.hMinusEnergy (hm n) V *
        (m n ^ 2 * ‖D.skewPart ((P.hEquiv (hm n)).symm V)‖ ^ 2 /
          ((m n + ‖P.S‖ + 2 * Real.sqrt (m n)) ^ 2 * ‖V‖ ^ 2))) ≤
      ∑ n ∈ Finset.range N,
        (m n - m (n + 1)) * P.hMinusEnergy (hm n) V *
          (m n * P.responseMinimizerDefect (hm n) V / ‖V‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro n hn
        exact mul_le_mul_of_nonneg_left (hterm n)
          (mul_nonneg (sub_pos.mpr (hmstep n)).le (P.hMinusEnergy_nonneg (hm n) V))
    _ ≤ 4 * (P.dualEnergyAtMass V (m N) - P.dualEnergyAtMass V (m 0)) := hladder

end

end SquareIce.InfiniteVolume.StationaryModel
