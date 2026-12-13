import SquareIce.Analysis.SpectralEstimates.StationaryComparison
import SquareIce.Analysis.Comparison.CelwideTrialGeometry

/-!
# Scalar-comparison trial fields on the actual rectangular grid

This module realizes stationary `Lp` observables as full-lattice fields and
constructs the cutoff trial pair from `celtrial`. We retain the moment
bounds for the two potentials and their differences on the full lattice.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory

namespace SquareIce.Analysis.O3CelwideScalarTrial

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector

noncomputable section

/-- The canonical pointwise full-lattice realization of an augmented `Lp`
observable.  No independence or choice of a spatially stationary representative
is hidden here: evaluation is literally precomposition with `augTranslate`. -/
def spatial {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) : Ω → ℂ :=
  fun ω => u (augTranslate z ω)

/-- The real observable used by the real rectangular cell. -/
def spatialReal {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) : Ω → ℝ :=
  fun ω => (spatial D u z ω).re

lemma memLp_spatial {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) : MemLp (spatial D u z) p (law D) := by
  exact (Lp.memLp u).comp_measurePreserving (measurePreserving_augTranslate D z)

lemma eLpNorm_spatial {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) :
    eLpNorm (spatial D u z) p (law D) = eLpNorm (u : Ω → ℂ) p (law D) := by
  exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u)
    (measurePreserving_augTranslate D z)

lemma memLp_spatialReal {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) : MemLp (spatialReal D u z) p (law D) := by
  exact (memLp_spatial D u z).re

lemma eLpNorm_spatialReal_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) :
    eLpNorm (spatialReal D u z) p (law D) ≤ ‖u‖ₑ := by
  calc
    _ ≤ eLpNorm (spatial D u z) p (law D) :=
      eLpNorm_mono_enorm (fun ω => by
        simpa only [spatialReal, spatial, enorm_le_iff_norm_le, Real.norm_eq_abs] using
          Complex.abs_re_le_norm (u (augTranslate z ω)))
    _ = eLpNorm (u : Ω → ℂ) p (law D) := eLpNorm_spatial D u z
    _ = ‖u‖ₑ := (Lp.enorm_def u).symm

/-- `Lp` realization of a translated spatial observable. -/
def spatialLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) : Lp ℂ p (law D) :=
  (memLp_spatial D u z).toLp (spatial D u z)

lemma spatialLp_eq_translateLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) :
    spatialLp D u z = translateLp D p z u := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (memLp_spatial D u z),
    coeFn_translateLp D p z u] with ω h₁ h₂
  exact h₁.trans h₂.symm

@[simp] lemma norm_spatialLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) : ‖spatialLp D u z‖ = ‖u‖ := by
  rw [spatialLp_eq_translateLp, norm_translateLp]

/-- A spatial difference realizes the stationary difference in the same
moment space. -/
lemma spatialLp_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z k : Lattice) :
    spatialLp D u (z + k) - spatialLp D u z =
      spatialLp D (differenceLp D p k u) z := by
  simp only [spatialLp_eq_translateLp, differenceLp_apply, map_sub]
  rw [← translateLp_add, add_comm k z]

lemma spatialLp_forwardDifference {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z : Lattice) (i : Fin 2) :
    spatialLp D u (z + step i) - spatialLp D u z =
      spatialLp D (differenceLp D p (step i) u) z :=
  spatialLp_sub D u z (step i)

theorem ae_spatialReal_differenceLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (u : Lp ℂ p (law D)) (z k : Lattice) :
    (fun ω => spatialReal D u (z + k) ω - spatialReal D u z ω) =ᵐ[law D]
      spatialReal D (differenceLp D p k u) z := by
  have h := Lp.coeFn_sub (spatialLp D u (z + k)) (spatialLp D u z)
  rw [spatialLp_sub] at h
  filter_upwards [h, (memLp_spatial D u (z + k)).coeFn_toLp,
    (memLp_spatial D u z).coeFn_toLp,
    (memLp_spatial D (differenceLp D p k u) z).coeFn_toLp] with ω hw h₁ h₂ h₃
  change spatialLp D u (z + k) ω = _ at h₁
  change spatialLp D u z ω = _ at h₂
  change spatialLp D (differenceLp D p k u) z ω = _ at h₃
  simp only [Pi.sub_apply] at hw
  rw [h₁, h₂, h₃] at hw
  exact (congrArg Complex.re hw).symm

/-- Real full-lattice potentials obtained from the actual manuscript sources
`v(q)` and `w(p)`, not from a finite or periodic surrogate. -/
def comparisonVSpatial (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : ℝ) (ψ : Lp ℂ p (law D)) (q : Fin 2 → ℝ) (z : Lattice) : Ω → ℝ :=
  spatialReal D (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)) z

def comparisonWSpatial (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : ℝ) (ψ : Lp ℂ p (law D)) (v : Fin 2 → ℝ) (z : Lattice) : Ω → ℝ :=
  spatialReal D (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ)) z

/-- The arbitrary-translation form of `celproj` for the primal potential. -/
theorem norm_spatial_comparisonV_le {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (q : Fin 2 → ℝ) (z : Lattice) :
    ‖spatialLp D (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)) z‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) := by
  rw [norm_spatialLp]
  exact norm_comparisonV_le D p hμ ψ (q 0 : ℂ) (q 1 : ℂ)

/-- The arbitrary-translation form of `celproj` for the dual potential. -/
theorem norm_spatial_comparisonW_le {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (v : Fin 2 → ℝ) (z : Lattice) :
    ‖spatialLp D (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ)) z‖ ≤
      8 * Real.sqrt (Real.pi / μ) * ‖ψ‖ * (‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ)‖) := by
  rw [norm_spatialLp]
  exact norm_comparisonW_le D p hμ ψ (v 0 : ℂ) (v 1 : ℂ)

/-- The actual spatial-gradient budget for `v(q)`. -/
theorem norm_spatial_gradient_comparisonV_le {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (q : Fin 2 → ℝ) (z : Lattice) (i : Fin 2) :
    ‖spatialLp D (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)) (z + step i) -
      spatialLp D (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)) z‖ ≤
      ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p *
        ‖ψ‖ * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) := by
  rw [spatialLp_forwardDifference, norm_spatialLp]
  exact norm_difference_comparisonV_le D p hp hμ ψ (q 0 : ℂ) (q 1 : ℂ) i

/-- The actual spatial-gradient budget for `w(p)`, in the discrete-curl row
corresponding to `i`; the other curl row has the same bound with `i` swapped. -/
theorem norm_spatial_backwardDifference_comparisonW_le {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (v : Fin 2 → ℝ) (z : Lattice) (i : Fin 2) :
    ‖spatialLp D (differenceLp D p (-step i)
      (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ))) z‖ ≤
      (4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p) *
        ‖ψ‖ * (‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ)‖) := by
  rw [norm_spatialLp]
  exact norm_difference_comparisonW_le D p hp hμ ψ (v 0 : ℂ) (v 1 : ℂ) i

/-- The full second-difference budget used by `celproj` for `v(q)`. -/
theorem norm_spatial_secondDifference_comparisonV_le {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (q : Fin 2 → ℝ) (z z' : Lattice) (i : Fin 2) :
    ‖spatialLp D (differenceLp D p z' (differenceLp D p (step i)
        (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)))) z‖ ≤
      ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p *
        ‖differenceLp D p z' ψ‖ * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) := by
  rw [norm_spatialLp]
  exact (norm_secondDifference_comparison_le D p hp hμ ψ
    (q 0 : ℂ) (q 1 : ℂ) i z').1

/-- The full second-difference budget used by `celproj` for `w(p)`. -/
theorem norm_spatial_secondDifference_comparisonW_le {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (v : Fin 2 → ℝ) (z z' : Lattice) (i : Fin 2) :
    ‖spatialLp D (differenceLp D p z' (differenceLp D p (-step i)
        (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ)))) z‖ ≤
      (4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p) *
        ‖differenceLp D p z' ψ‖ * (‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ)‖) := by
  rw [norm_spatialLp]
  exact (norm_secondDifference_comparison_le D p hp hμ ψ
    (v 0 : ℂ) (v 1 : ℂ) i z').2

/-- Actual downstream admissibility of the real parts of the full-lattice
stream/curl resolvent trial fields, evaluated environment by environment. -/
theorem actual_resolvent_trialPair_admissible {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : StationaryModel) (U : Rect) (a : ℕ) (μ s : ℝ)
    (ψ : Lp ℂ p (law D)) (q v : Fin 2 → ℝ) (ω : Ω) :
    trialF U s q (restrictVertex U (latticePlateauCutoff U a))
        (fun x => comparisonVSpatial D p μ ψ q (x.1.val, x.2.val) ω) -
        constantField U (fun i => s ^ (-1 / 2 : ℝ) * q i) ∈ potZero U ∧
      trialJ U s v (restrictVertex U (latticePlateauCutoff U a))
        (fun x => comparisonWSpatial D p μ ψ v (x.1.val, x.2.val) ω) -
        constantField U (fun i => s ^ (1 / 2 : ℝ) * v i) ∈ solZero U := by
  exact trialPair_admissible U s q v (latticePlateauCutoff_far U a)
    (latticePlateauCutoff_boundary U a) _ _

end

end SquareIce.Analysis.O3CelwideScalarTrial
