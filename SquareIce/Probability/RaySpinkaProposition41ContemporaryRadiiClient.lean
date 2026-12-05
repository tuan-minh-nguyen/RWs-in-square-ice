import SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii

set_option warningAsError true

/-!
# Actual selected-circuit clients for contemporary Proposition-4.1 radii

The root and first genuine child of the existing multiscale-cone obstruction
have complete Manhattan boundaries.  Their rightmost east radii are therefore
`4*k+4` and `4*k+2`.  This file computes those radii on the actual selected
certificates and instantiates the general close-pair budget at aspect `a = 3`.
No source probability estimate is inferred from the deterministic example.
-/

namespace SquareIce.RaySpinka.Proposition41ContemporaryRadii.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.Proposition41AnnulusGeometry
open SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client
open SquareIce.RaySpinka.Proposition41NativeAnnulus
open SquareIce.RaySpinka.Proposition41ContemporaryRadii
open LoopGeometry

noncomputable section

local instance contemporaryClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The actual radius-`4*k+4` root has its full boundary as circuit. -/
theorem sourceScaleObstructionRoot_rightmost (k : ℕ) :
    RightmostEastCrossing (sourceScaleObstructionRoot k).certificate.circuit
      (4 * k + 4) := by
  apply rightmostEastCrossing_of_mem_iff_repeatedCircuit
  intro z
  rfl

/-- The first genuine selected child carries the computed rightmost radius,
not merely an annulus intersection or an enclosed-domain radius. -/
theorem exists_sourceScaleObstruction_first_rightmost (k : ℕ) (hk : 0 < k) :
    ∃ (γ : LoopGeometry 0)
      (hElig : EssentialChildGeometry γ (sourceScaleObstructionRoot k)),
      genuineEssentialTrace 1 (sourceScaleObstructionRoot k) =
        [EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k) hElig] ∧
      RightmostEastCrossing γ.circuit (4 * k + 2) := by
  obtain ⟨γ, hElig, htrace, hdom, hcircuit⟩ :=
    exists_sourceScaleObstruction_first_loop k hk
  have hfull : ∀ z, z ∈ γ.circuit ↔ z ∈ repeatedCircuit (4 * k + 2) :=
    fun z => mem_circuit_iff_mem_repeatedCircuit_of_enclosed_eq_diamond
      (z := z) hdom hcircuit
  exact ⟨γ, hElig, htrace, rightmostEastCrossing_of_mem_iff_repeatedCircuit hfull⟩

/-- The nesting-to-radius theorem is genuinely exercised by the actual root
and selected child. -/
theorem sourceScaleObstruction_first_radius_le_root (k : ℕ) (hk : 0 < k) :
    ∃ (γ : LoopGeometry 0)
      (hElig : EssentialChildGeometry γ (sourceScaleObstructionRoot k)),
      genuineEssentialTrace 1 (sourceScaleObstructionRoot k) =
        [EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k) hElig] ∧
      RightmostEastCrossing γ.circuit (4 * k + 2) ∧
      4 * k + 2 ≤ 4 * k + 4 := by
  obtain ⟨γ, hElig, htrace, hright⟩ :=
    exists_sourceScaleObstruction_first_rightmost k hk
  let child := EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k) hElig
  have hanti := rightmostEastCrossing_anti_of_enclosed_subset
    (parent := sourceScaleObstructionRoot k) (child := child)
    hElig.1 (sourceScaleObstructionRoot_rightmost k) hright
  exact ⟨γ, hElig, htrace, hright, hanti⟩

/-- The same actual selected crossing is recovered from the new band theorem,
with its rightmost maximality retained separately above. -/
theorem sourceScaleObstruction_first_band_intersection (k : ℕ) (hk : 200 ≤ k) :
    ∃ (γ : LoopGeometry 0)
      (hElig : EssentialChildGeometry γ (sourceScaleObstructionRoot k)),
      LoopIntersectsAnnulus (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k))
        (EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k) hElig) := by
  obtain ⟨γ, hElig, _htrace, hright⟩ :=
    exists_sourceScaleObstruction_first_rightmost k (by omega)
  refine ⟨γ, hElig, ?_⟩
  apply loopIntersectsAnnulus_of_rightmostEastCrossing_of_band (ℓ := 4 * k + 2)
  · omega
  · norm_num only [Nat.pow_succ, Nat.pow_zero, one_mul]
    omega
  · exact hright

/-- At `r = 1`, the actual root/child pair is close, hence its Boolean
non-close count computes to zero rather than being bounded vacuously. -/
theorem sourceScaleObstruction_nonCloseCount_one (k : ℕ) :
    nonCloseCount 1 [((4 * k + 4 : ℕ) : ℝ), ((4 * k + 2 : ℕ) : ℝ)] = 0 := by
  simp only [nonCloseCount, IsNotClosePair, closenessSlack]
  norm_num
  nlinarith

/-- The general close-pair budget, instantiated on the two literal actual
radii at the source aspect `a = 3`. -/
theorem sourceScaleObstruction_closePair_budget (k r : ℕ) (hk : 200 ≤ k) :
    (nonCloseCount r [((4 * k + 4 : ℕ) : ℝ), ((4 * k + 2 : ℕ) : ℝ)] : ℝ) ≤
      (2 : ℝ) ^ r * ((3 : ℝ) * Real.log 2) := by
  apply nonCloseCount_le_two_pow_mul_log_of_band (r := r) (a := 3) (k := k)
      (L := [((4 * k + 4 : ℕ) : ℝ), ((4 * k + 2 : ℕ) : ℝ)]) (by simp)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> push_cast <;> positivity
  · norm_num [List.isChain_cons_cons]
  · omega
  · simp only [List.getLast_cons_cons, List.getLast_singleton']
    push_cast
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  · simp only [List.head_cons, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    push_cast
    norm_num
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith

end
end SquareIce.RaySpinka.Proposition41ContemporaryRadii.Client
