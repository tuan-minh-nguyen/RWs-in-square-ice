import SquareIce.Analysis.B2A2MassZeroGlobalStrong

set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# Sequence-independent global mass-zero B2A2 rows

The strong spectral construction works for every positive mass sequence tending
 to zero.  Interleaving two such sequences identifies their limits.  A fixed
reference sequence therefore defines one canonical bounded operator on the
whole nonperiodic augmented Hilbert space, independently of the approximating
mass sequence.  Convergence is strong (vectorwise in physical `L²`), not an
operator-norm assertion.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace Filter
open Classical

namespace SquareIce.MassiveMultiplier.MassZeroGlobalStrong

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier.StreamGradientAssembly

noncomputable section

/-- Alternate two real sequences along even and odd natural indices. -/
def alternateMass (μ ν : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then μ (n / 2) else ν (n / 2)

@[simp] lemma alternateMass_two_mul (μ ν : ℕ → ℝ) (n : ℕ) :
    alternateMass μ ν (2 * n) = μ n := by
  simp [alternateMass]

@[simp] lemma alternateMass_two_mul_add_one (μ ν : ℕ → ℝ) (n : ℕ) :
    alternateMass μ ν (2 * n + 1) = ν n := by
  rw [alternateMass, if_neg (by omega)]
  congr 1
  omega

lemma alternateMass_pos {μ ν : ℕ → ℝ}
    (hμ : ∀ n, 0 < μ n) (hν : ∀ n, 0 < ν n) (n : ℕ) :
    0 < alternateMass μ ν n := by
  unfold alternateMass
  split_ifs
  · exact hμ _
  · exact hν _

/-- Interleaving preserves convergence to a common limit. -/
lemma tendsto_alternateMass {μ ν : ℕ → ℝ}
    (hμ : Tendsto μ atTop (𝓝 0)) (hν : Tendsto ν atTop (𝓝 0)) :
    Tendsto (alternateMass μ ν) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hμ hν ⊢
  intro ε hε
  obtain ⟨Nμ, hNμ⟩ := hμ ε hε
  obtain ⟨Nν, hNν⟩ := hν ε hε
  refine ⟨2 * max Nμ Nν + 1, fun n hn => ?_⟩
  by_cases hne : n % 2 = 0
  · rw [alternateMass, if_pos hne]
    apply hNμ
    omega
  · rw [alternateMass, if_neg hne]
    apply hNν
    omega

private lemma tendsto_two_mul_atTop :
    Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩

private lemma tendsto_two_mul_add_one_atTop :
    Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩

/-- The southwest strong limit is independent of the positive mass sequence
at every vector. -/
theorem massZeroSouthwestGlobal_apply_eq (D : StationaryModel)
    (μ ν : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hνpos : ∀ n, 0 < ν n)
    (hμ : Tendsto μ atTop (𝓝 0)) (hν : Tendsto ν atTop (𝓝 0))
    (V : phaseH D) :
    massZeroSouthwestGlobal D μ hμpos hμ V =
      massZeroSouthwestGlobal D ν hνpos hν V := by
  let κ := alternateMass μ ν
  have hκpos : ∀ n, 0 < κ n := alternateMass_pos hμpos hνpos
  have hκ : Tendsto κ atTop (𝓝 0) := tendsto_alternateMass hμ hν
  have hmix := tendsto_massZeroSouthwestGlobal_apply D κ hκpos hκ V
  have heven : Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1) V)
      atTop (𝓝 (massZeroSouthwestGlobal D κ hκpos hκ V)) := by
    have hsub := hmix.comp tendsto_two_mul_atTop
    have hfun : (fun n => convolutionOperator D 2
        (streamGradientKernelTwo (κ (2 * n)) 1) V) =
        (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1) V) := by
      funext n
      rw [show κ (2 * n) = μ n from alternateMass_two_mul μ ν n]
    simp only [Function.comp_def] at hsub
    rw [hfun] at hsub
    exact hsub
  have hodd : Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (ν n) 1) V)
      atTop (𝓝 (massZeroSouthwestGlobal D κ hκpos hκ V)) := by
    have hsub := hmix.comp tendsto_two_mul_add_one_atTop
    have hfun : (fun n => convolutionOperator D 2
        (streamGradientKernelTwo (κ (2 * n + 1)) 1) V) =
        (fun n => convolutionOperator D 2 (streamGradientKernelTwo (ν n) 1) V) := by
      funext n
      rw [show κ (2 * n + 1) = ν n from alternateMass_two_mul_add_one μ ν n]
    simp only [Function.comp_def] at hsub
    rw [hfun] at hsub
    exact hsub
  exact (tendsto_nhds_unique
    (tendsto_massZeroSouthwestGlobal_apply D μ hμpos hμ V) heven).trans
    (tendsto_nhds_unique
      (tendsto_massZeroSouthwestGlobal_apply D ν hνpos hν V) hodd).symm

/-- The north strong limit is independent of the positive mass sequence at
 every vector. -/
theorem massZeroNorthGlobal_apply_eq (D : StationaryModel)
    (μ ν : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hνpos : ∀ n, 0 < ν n)
    (hμ : Tendsto μ atTop (𝓝 0)) (hν : Tendsto ν atTop (𝓝 0))
    (V : phaseH D) :
    massZeroNorthGlobal D μ hμpos hμ V =
      massZeroNorthGlobal D ν hνpos hν V := by
  let κ := alternateMass μ ν
  have hκpos : ∀ n, 0 < κ n := alternateMass_pos hμpos hνpos
  have hκ : Tendsto κ atTop (𝓝 0) := tendsto_alternateMass hμ hν
  have hmix := tendsto_massZeroNorthGlobal_apply D κ hκpos hκ V
  have heven : Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (ν n) 3) V)
      atTop (𝓝 (massZeroNorthGlobal D κ hκpos hκ V)) := by
    have hsub := hmix.comp tendsto_two_mul_add_one_atTop
    have hfun : (fun n => convolutionOperator D 2
        (streamGradientKernelTwo (κ (2 * n + 1)) 3) V) =
        (fun n => convolutionOperator D 2 (streamGradientKernelTwo (ν n) 3) V) := by
      funext n
      rw [show κ (2 * n + 1) = ν n from alternateMass_two_mul_add_one μ ν n]
    simp only [Function.comp_def] at hsub
    rw [hfun] at hsub
    exact hsub
  have hodd : Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3) V)
      atTop (𝓝 (massZeroNorthGlobal D κ hκpos hκ V)) := by
    have hsub := hmix.comp tendsto_two_mul_atTop
    have hfun : (fun n => convolutionOperator D 2
        (streamGradientKernelTwo (κ (2 * n)) 3) V) =
        (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3) V) := by
      funext n
      rw [show κ (2 * n) = μ n from alternateMass_two_mul μ ν n]
    simp only [Function.comp_def] at hsub
    rw [hfun] at hsub
    exact hsub
  exact (tendsto_nhds_unique
    (tendsto_massZeroNorthGlobal_apply D μ hμpos hμ V) hodd).trans
    (tendsto_nhds_unique
      (tendsto_massZeroNorthGlobal_apply D ν hνpos hν V) heven).symm

/-- Operator-level independence for the southwest row. -/
theorem massZeroSouthwestGlobal_eq (D : StationaryModel)
    (μ ν : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hνpos : ∀ n, 0 < ν n)
    (hμ : Tendsto μ atTop (𝓝 0)) (hν : Tendsto ν atTop (𝓝 0)) :
    massZeroSouthwestGlobal D μ hμpos hμ =
      massZeroSouthwestGlobal D ν hνpos hν := by
  apply ContinuousLinearMap.ext
  intro V
  exact massZeroSouthwestGlobal_apply_eq D μ ν hμpos hνpos hμ hν V

/-- Operator-level independence for the north row. -/
theorem massZeroNorthGlobal_eq (D : StationaryModel)
    (μ ν : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hνpos : ∀ n, 0 < ν n)
    (hμ : Tendsto μ atTop (𝓝 0)) (hν : Tendsto ν atTop (𝓝 0)) :
    massZeroNorthGlobal D μ hμpos hμ =
      massZeroNorthGlobal D ν hνpos hν := by
  apply ContinuousLinearMap.ext
  intro V
  exact massZeroNorthGlobal_apply_eq D μ ν hμpos hνpos hμ hν V

/-- One fixed reference positive mass sequence. -/
def referenceMass (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹

lemma referenceMass_pos (n : ℕ) : 0 < referenceMass n := by
  rw [referenceMass, inv_pos]
  positivity

lemma tendsto_referenceMass : Tendsto referenceMass atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- The canonical global southwest mass-zero operator, independent of any
mass approximation. -/
def massZeroSouthwestCanonical (D : StationaryModel) : phaseH D →L[ℂ] phaseH D :=
  massZeroSouthwestGlobal D referenceMass referenceMass_pos tendsto_referenceMass

/-- The canonical global north mass-zero operator on the same carrier. -/
def massZeroNorthCanonical (D : StationaryModel) : phaseH D →L[ℂ] phaseH D :=
  massZeroNorthGlobal D referenceMass referenceMass_pos tendsto_referenceMass

theorem massZeroSouthwestGlobal_eq_canonical (D : StationaryModel)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    massZeroSouthwestGlobal D μ hμpos hμ = massZeroSouthwestCanonical D :=
  massZeroSouthwestGlobal_eq D μ referenceMass hμpos referenceMass_pos hμ
    tendsto_referenceMass

theorem massZeroNorthGlobal_eq_canonical (D : StationaryModel)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    massZeroNorthGlobal D μ hμpos hμ = massZeroNorthCanonical D :=
  massZeroNorthGlobal_eq D μ referenceMass hμpos referenceMass_pos hμ
    tendsto_referenceMass

/-- Every admissible mass sequence converges strongly to the same canonical
southwest operator. -/
theorem tendsto_massZeroSouthwestCanonical_apply (D : StationaryModel)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (V : phaseH D) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 1) V)
      atTop (𝓝 (massZeroSouthwestCanonical D V)) := by
  rw [← massZeroSouthwestGlobal_eq_canonical D μ hμpos hμ]
  exact tendsto_massZeroSouthwestGlobal_apply D μ hμpos hμ V

/-- Every admissible mass sequence converges strongly to the same canonical
north operator. -/
theorem tendsto_massZeroNorthCanonical_apply (D : StationaryModel)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (V : phaseH D) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 3) V)
      atTop (𝓝 (massZeroNorthCanonical D V)) := by
  rw [← massZeroNorthGlobal_eq_canonical D μ hμpos hμ]
  exact tendsto_massZeroNorthGlobal_apply D μ hμpos hμ V

/-- Exact physical operator-norm bound of the canonical southwest row. -/
theorem norm_massZeroSouthwestCanonical_le (D : StationaryModel) :
    ‖massZeroSouthwestCanonical D‖ ≤ SquareIce.Stream.faceScale :=
  norm_massZeroSouthwestGlobal_le D referenceMass referenceMass_pos
    tendsto_referenceMass

/-- Exact physical operator-norm bound of the canonical north row. -/
theorem norm_massZeroNorthCanonical_le (D : StationaryModel) :
    ‖massZeroNorthCanonical D‖ ≤ SquareIce.Stream.faceScale :=
  norm_massZeroNorthGlobal_le D referenceMass referenceMass_pos
    tendsto_referenceMass

/-- The canonical southwest row retains the exact augmented translation,
including its checkerboard-phase update. -/
theorem massZeroSouthwestCanonical_translate (D : StationaryModel)
    (z : Lattice) (V : phaseH D) :
    massZeroSouthwestCanonical D (translateLp D 2 z V) =
      translateLp D 2 z (massZeroSouthwestCanonical D V) :=
  massZeroSouthwestGlobal_translate D referenceMass referenceMass_pos
    tendsto_referenceMass z V

/-- The canonical north row retains the same augmented translation. -/
theorem massZeroNorthCanonical_translate (D : StationaryModel)
    (z : Lattice) (V : phaseH D) :
    massZeroNorthCanonical D (translateLp D 2 z V) =
      translateLp D 2 z (massZeroNorthCanonical D V) :=
  massZeroNorthGlobal_translate D referenceMass referenceMass_pos
    tendsto_referenceMass z V

end

end SquareIce.MassiveMultiplier.MassZeroGlobalStrong
