import SquareIce.Analysis.CellResponse
import SquareIce.Analysis.SmallMassResponseInterpolation

/-!
# Fixed-mass cell/residual comparison for the actual massive response

This module supplies the scalar and operator-algebra part of `(celres)`.  It
compares an arbitrary trial vector in the *actual* stationary full-plane
Hilbert space with a scalar cell response.  The trial vector, its residual
bound, and its energy comparison are hypotheses: no tiled stationary trial,
Poincare estimate, stream-tail estimate, or triadic cell asymptotic is claimed.

The normalization is explicit.  `StationaryModel.massiveResponse` is twice
the quadratic resolvent energy, while `FiniteCell.coarseOperator` has no
factor-two convention.  The free Cauchy--Young parameter is retained in one
theorem and optimized in another.  A final trace lemma is stated in the exact
form consumed by `SmallMassResponseInterpolation`.
-/

open scoped BigOperators Topology InnerProductSpace ComplexConjugate
open Filter Set ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce.Analysis

noncomputable section

variable (D : StationaryModel)

/-- Twice the existing residual estimate, with the actual massive response
and its factor-two normalization. -/
theorem abs_two_hEnergy_sub_massiveResponse_le
    {lambda epsilon : ℝ} (hlambda : 0 < lambda) (hepsilon : 0 < epsilon)
    (V u : D.H) :
    |2 * D.dissipativeSkewPair.hEnergy lambda u -
        D.massiveResponse hlambda V| ≤
      epsilon * (2 * D.dissipativeSkewPair.hEnergy lambda u) +
        (1 + epsilon⁻¹) *
          (2 * D.dissipativeSkewPair.hMinusEnergy hlambda
            (D.dissipativeSkewPair.minus lambda u - V)) := by
  have h := D.dissipativeSkewPair.abs_hEnergy_sub_response_le
    hlambda hepsilon V u
  have hmul := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 by norm_num)
  have hresponse : D.massiveResponse hlambda V =
      2 * D.dissipativeSkewPair.resolventQuadratic hlambda V := by
    rw [D.massiveResponse_eq_two_schurResponse,
      D.dissipativeSkewPair.resolventQuadratic_eq_schurResponse]
  rw [hresponse]
  calc
    |2 * D.dissipativeSkewPair.hEnergy lambda u -
        2 * D.dissipativeSkewPair.resolventQuadratic hlambda V| =
        2 * |D.dissipativeSkewPair.hEnergy lambda u -
          D.dissipativeSkewPair.resolventQuadratic hlambda V| := by
      calc
        _ = |2 * (D.dissipativeSkewPair.hEnergy lambda u -
            D.dissipativeSkewPair.resolventQuadratic hlambda V)| := by
          congr 1
          ring
        _ = _ := by rw [abs_mul]; norm_num
    _ ≤ 2 * (epsilon * D.dissipativeSkewPair.hEnergy lambda u +
        (1 + epsilon⁻¹) * D.dissipativeSkewPair.hMinusEnergy hlambda
          (D.dissipativeSkewPair.minus lambda u - V)) := hmul
    _ = _ := by ring

/-- **Fixed-mass cell/residual comparison.**  Here `a` is the scalar cell
response, `e` its energy-comparison error, `M` an upper bound for twice the
trial energy, and `delta` an upper bound for twice the exact dual residual.
All quantities refer to the actual resolvent equation `minus lambda u - V`. -/
theorem abs_massiveResponse_sub_cellResponse_le
    {lambda epsilon : ℝ} (hlambda : 0 < lambda) (hepsilon : 0 < epsilon)
    (V u : D.H) (a e M delta : ℝ)
    (hcell : |2 * D.dissipativeSkewPair.hEnergy lambda u - a| ≤ e)
    (hM : 2 * D.dissipativeSkewPair.hEnergy lambda u ≤ M)
    (hdelta : 2 * D.dissipativeSkewPair.hMinusEnergy hlambda
      (D.dissipativeSkewPair.minus lambda u - V) ≤ delta) :
    |D.massiveResponse hlambda V - a| ≤
      e + epsilon * M + (1 + epsilon⁻¹) * delta := by
  have hres := D.abs_two_hEnergy_sub_massiveResponse_le hlambda hepsilon V u
  have heinv : 0 ≤ 1 + epsilon⁻¹ := by positivity
  calc
    |D.massiveResponse hlambda V - a| =
        |(2 * D.dissipativeSkewPair.hEnergy lambda u - a) -
          (2 * D.dissipativeSkewPair.hEnergy lambda u -
            D.massiveResponse hlambda V)| := by
      congr 1
      ring
    _ ≤ |2 * D.dissipativeSkewPair.hEnergy lambda u - a| +
        |2 * D.dissipativeSkewPair.hEnergy lambda u -
          D.massiveResponse hlambda V| := abs_sub _ _
    _ ≤ e + (epsilon * (2 * D.dissipativeSkewPair.hEnergy lambda u) +
        (1 + epsilon⁻¹) *
          (2 * D.dissipativeSkewPair.hMinusEnergy hlambda
            (D.dissipativeSkewPair.minus lambda u - V))) :=
      add_le_add hcell hres
    _ ≤ e + (epsilon * M + (1 + epsilon⁻¹) * delta) := by
      exact add_le_add (le_refl e)
        (add_le_add (mul_le_mul_of_nonneg_left hM hepsilon.le)
          (mul_le_mul_of_nonneg_left hdelta heinv))
    _ = _ := by ring

/-- Optimized residual comparison.  With `epsilon = sqrt (M * delta) / M`,
the two Cauchy--Young terms become `2 * sqrt (M * delta)`.  Positivity of
`delta` is explicit; the zero-residual case should use the unoptimized theorem
with an arbitrarily small positive parameter instead of dividing by zero. -/
theorem abs_massiveResponse_sub_cellResponse_le_sqrt
    {lambda : ℝ} (hlambda : 0 < lambda) (V u : D.H)
    {a e M delta : ℝ} (hMpos : 0 < M) (hdeltapos : 0 < delta)
    (hcell : |2 * D.dissipativeSkewPair.hEnergy lambda u - a| ≤ e)
    (hM : 2 * D.dissipativeSkewPair.hEnergy lambda u ≤ M)
    (hdelta : 2 * D.dissipativeSkewPair.hMinusEnergy hlambda
      (D.dissipativeSkewPair.minus lambda u - V) ≤ delta) :
    |D.massiveResponse hlambda V - a| ≤
      e + 2 * Real.sqrt (M * delta) + delta := by
  let t : ℝ := Real.sqrt (M * delta)
  have ht : 0 < t := Real.sqrt_pos.mpr (mul_pos hMpos hdeltapos)
  have ht_sq : t ^ 2 = M * delta := Real.sq_sqrt (mul_nonneg hMpos.le hdeltapos.le)
  let epsilon : ℝ := t / M
  have hepsilon : 0 < epsilon := div_pos ht hMpos
  have hepsilonM : epsilon * M = t := by
    dsimp [epsilon]
    field_simp
  have hepsilon_inv : epsilon⁻¹ * delta = t := by
    dsimp [epsilon]
    rw [inv_div]
    calc
      M / t * delta = (M * delta) / t := by ring
      _ = t := by rw [← ht_sq]; field_simp
  have hlast : (1 + epsilon⁻¹) * delta = delta + t := by
    rw [add_mul, one_mul, hepsilon_inv]
  have h := D.abs_massiveResponse_sub_cellResponse_le hlambda hepsilon V u
    a e M delta hcell hM hdelta
  rw [hepsilonM, hlast] at h
  calc
    |D.massiveResponse hlambda V - a| ≤ e + t + (delta + t) := h
    _ = e + 2 * Real.sqrt (M * delta) + delta := by
      dsimp [t]
      ring

end
end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FiniteCell.Response.Grid

open SquareIce.CellGrid
open SquareIce.FiniteCell
open SquareIce.FiniteCell.Grid
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel

noncomputable section

variable (U : CellGrid.Rect)

/-- Literal weighted-rectangle form of the optimized fixed-mass comparison.
The scalar `a` is replaced by the quadratic coarse response at datum `Q`.
The hypothesis `hcell` is still an analytic input: this theorem does not
construct a full-plane trial from the grid minimizer. -/
theorem abs_massiveResponse_sub_gridCoarseEnergy_le_sqrt
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (V u : D.H) (g : Rect.Face U → ℝ) (nu : ℝ) (hnu : 0 < nu)
    (Q : Datum2) {e M delta : ℝ} (hMpos : 0 < M) (hdeltapos : 0 < delta)
    (hcell : |2 * D.dissipativeSkewPair.hEnergy lambda u -
        inner ℝ Q (coarseOperator nu hnu (Rect.streamOperator U g)
          (datumConstant U) (Rect.potZero U) (Rect.solZero U) Q)| ≤ e)
    (hM : 2 * D.dissipativeSkewPair.hEnergy lambda u ≤ M)
    (hdelta : 2 * D.dissipativeSkewPair.hMinusEnergy hlambda
      (D.dissipativeSkewPair.minus lambda u - V) ≤ delta) :
    |D.massiveResponse hlambda V -
        inner ℝ Q (coarseOperator nu hnu (Rect.streamOperator U g)
          (datumConstant U) (Rect.potZero U) (Rect.solZero U) Q)| ≤
      e + 2 * Real.sqrt (M * delta) + delta := by
  exact D.abs_massiveResponse_sub_cellResponse_le_sqrt hlambda V u
    hMpos hdeltapos hcell hM hdelta

end
end SquareIce.FiniteCell.Response.Grid


namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel

noncomputable section

/-- Trace/logarithm comparison at one fixed mass.  If both actual axis
responses are within relative error `eta < 1` of one common cell scale `s`,
and `s` is logarithmically bracketed, then the exact response trace is
logarithmically bracketed.  The additive `2` in the trace is dropped on the
lower side and absorbed using `1 ≤ s` on the upper side. -/
theorem massiveResponseTrace_log_sandwich_of_commonCellScale
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    {s eta c C L : ℝ}
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hs1 : 1 ≤ s)
    (hs_lower : c * L ≤ s) (hs_upper : s ≤ C * L)
    (hresponse : ∀ i : Axis,
      |D.massiveResponse hlambda (D.phi i) - s| ≤ eta * s) :
    (2 * (1 - eta) * c) * L ≤ massiveResponseTrace D hlambda ∧
      massiveResponseTrace D hlambda ≤ (4 + 2 * eta) * C * L := by
  have h0 := abs_le.mp (hresponse 0)
  have h1 := abs_le.mp (hresponse 1)
  have hlow_coeff : 0 ≤ 2 * (1 - eta) := by positivity
  have hupp_coeff : 0 ≤ 4 + 2 * eta := by positivity
  have hlow_scale := mul_le_mul_of_nonneg_left hs_lower hlow_coeff
  have hupp_scale := mul_le_mul_of_nonneg_left hs_upper hupp_coeff
  rw [massiveResponseTrace, Fin.sum_univ_two]
  constructor
  · calc
      (2 * (1 - eta) * c) * L = 2 * (1 - eta) * (c * L) := by ring
      _ ≤ 2 * (1 - eta) * s := hlow_scale
      _ ≤ 2 + (D.massiveResponse hlambda (D.phi 0) +
          D.massiveResponse hlambda (D.phi 1)) := by
        nlinarith [h0.1, h1.1]
  · calc
      2 + (D.massiveResponse hlambda (D.phi 0) +
          D.massiveResponse hlambda (D.phi 1)) ≤ (4 + 2 * eta) * s := by
        nlinarith [h0.2, h1.2, hs1]
      _ ≤ (4 + 2 * eta) * (C * L) := hupp_scale
      _ = (4 + 2 * eta) * C * L := by ring

/-- **Common-cell-scale sequence gate for `hdisc`.**  This theorem is
intentionally conditional on the actual per-axis response comparisons in
`hresponse`.  Once those comparisons and logarithmic scale bounds are proved
by triadic cells, it discharges the discrete hypothesis of the existing
interpolation theorem with explicit constants.  It does not itself prove a
cell asymptotic or assume independent shells. -/
theorem smallMassMassiveResponseLogBounds_of_commonCellScale_sequence
    (D : StationaryModel) (m : ℕ → ℝ) (N : ℕ) {eta c C rho : ℝ}
    (hc : 0 < c) (hC : 0 < C) (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hm : ∀ n, 0 < m n)
    (hratio : ∀ n, rho * m n ≤ m (n + 1))
    (hzero : Tendsto m atTop (𝓝 0)) (s : ℕ → ℝ)
    (hs1 : ∀ n, N ≤ n → 1 ≤ s n)
    (hs_lower : ∀ n, N ≤ n →
      c * Real.sqrt (Real.log (m n)⁻¹) ≤ s n)
    (hs_upper : ∀ n, N ≤ n →
      s n ≤ C * Real.sqrt (Real.log (m n)⁻¹))
    (hresponse : ∀ n, N ≤ n → ∀ i : Axis,
      |D.massiveResponse (hm n) (D.phi i) - s n| ≤ eta * s n) :
    ∃ K lambda0 : ℝ, 1 < K ∧ 0 < lambda0 ∧
      SmallMassMassiveResponseLogBounds D K lambda0 := by
  have hclow : 0 < 2 * (1 - eta) * c := by positivity
  have hcupp : 0 < (4 + 2 * eta) * C := by positivity
  apply smallMassMassiveResponseLogBounds_of_sequence D m N hclow hcupp
    hrho hrho1 hm hratio hzero
  intro n hn
  exact massiveResponseTrace_log_sandwich_of_commonCellScale D (hm n)
    heta0 heta1 (hs1 n hn) (hs_lower n hn) (hs_upper n hn)
    (hresponse n hn)

#print axioms massiveResponseTrace_log_sandwich_of_commonCellScale
#print axioms smallMassMassiveResponseLogBounds_of_commonCellScale_sequence

end
end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel

noncomputable section

/-- Residual-level version of the common-cell-scale gate.  For each ladder
mass and axis, `u n i` is an arbitrary trial for the actual observable
`D.phi i`.  Its energy is compared directly with `s n`; its exact residual is
`minus (m n) (u n i) - D.phi i`.  The remaining cell analyst must provide
these bounds and show that the displayed residual error is at most
`eta * s n`.  No independence, isotropy, or existence of the trial is hidden
in the conclusion. -/
theorem smallMassMassiveResponseLogBounds_of_trialResidual_sequence
    (D : StationaryModel) (m : ℕ → ℝ) (N : ℕ) {eta c C rho : ℝ}
    (hc : 0 < c) (hC : 0 < C) (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hm : ∀ n, 0 < m n)
    (hratio : ∀ n, rho * m n ≤ m (n + 1))
    (hzero : Tendsto m atTop (𝓝 0)) (s : ℕ → ℝ)
    (u : ℕ → Axis → D.H) (e M delta : ℕ → Axis → ℝ)
    (hs1 : ∀ n, N ≤ n → 1 ≤ s n)
    (hs_lower : ∀ n, N ≤ n →
      c * Real.sqrt (Real.log (m n)⁻¹) ≤ s n)
    (hs_upper : ∀ n, N ≤ n →
      s n ≤ C * Real.sqrt (Real.log (m n)⁻¹))
    (hMpos : ∀ n, N ≤ n → ∀ i, 0 < M n i)
    (hdeltapos : ∀ n, N ≤ n → ∀ i, 0 < delta n i)
    (hcell : ∀ n, N ≤ n → ∀ i,
      |2 * D.dissipativeSkewPair.hEnergy (m n) (u n i) - s n| ≤ e n i)
    (hM : ∀ n, N ≤ n → ∀ i,
      2 * D.dissipativeSkewPair.hEnergy (m n) (u n i) ≤ M n i)
    (hdelta : ∀ n, N ≤ n → ∀ i,
      2 * D.dissipativeSkewPair.hMinusEnergy (hm n)
        (D.dissipativeSkewPair.minus (m n) (u n i) - D.phi i) ≤ delta n i)
    (herror : ∀ n, N ≤ n → ∀ i,
      e n i + 2 * Real.sqrt (M n i * delta n i) + delta n i ≤ eta * s n) :
    ∃ K lambda0 : ℝ, 1 < K ∧ 0 < lambda0 ∧
      SmallMassMassiveResponseLogBounds D K lambda0 := by
  apply smallMassMassiveResponseLogBounds_of_commonCellScale_sequence
    D m N hc hC heta0 heta1 hrho hrho1 hm hratio hzero s
    hs1 hs_lower hs_upper
  intro n hn i
  have h := D.abs_massiveResponse_sub_cellResponse_le_sqrt (hm n)
    (D.phi i) (u n i) (hMpos n hn i) (hdeltapos n hn i)
    (hcell n hn i) (hM n hn i) (hdelta n hn i)
  exact h.trans (herror n hn i)

#print axioms smallMassMassiveResponseLogBounds_of_trialResidual_sequence

end
end SquareIce.FullPlaneWalk
