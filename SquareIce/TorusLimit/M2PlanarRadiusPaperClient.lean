import SquareIce.TorusLimit.PlanarComponentRadius

/-!
# Source-prefactor circuit-tail clients for the planar component radius

The source quadratic arm tail has a prefactor `2`. The older integer-radius
interfaces in `PlanarComponentRadius` accept a circuit-only input without that
prefactor. These clients retain the source prefactor on the existing Lean
no-circuit event and the integer-floor loss, hence use `2 * 64 ^ β`. They do
not assert the source probabilistic estimate or identify that event with the
paper's `K` event; both remain outside this theorem.
-/

open scoped ENNReal
open Set MeasureTheory Filter Topology

namespace SquareIce.TorusLimit

open InfiniteVolume

/-- The planar radius estimate from the existing Lean integer-radius circuit
bound, retaining the source tail's factor `2`. -/
theorem measure_filledPlanarComponent_radius_gt_le_two_mul_power
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {π : Measure Environment}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (seed : Lattice) {β : ℝ} (hβ : 0 < β)
    (htail : ∀ R : ℕ, 8 ≤ R →
      μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) seed 4 R)} ≤
        ENNReal.ofReal (2 * (4 / (R : ℝ)) ^ β))
    {L : ℝ} (hL : 64 ≤ L) :
    π {ω | PlanarComponentRadiusGt (normalizedHeight ω) seed L} ≤
      ENNReal.ofReal (2 * (64 : ℝ) ^ β * L ^ (-β)) := by
  let R := ⌊L / 8⌋₊
  have hR : 8 ≤ R := Nat.le_floor (by norm_num; linarith)
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hLpos : 0 < L := by linarith
  have hfloor : L / 8 < (R : ℝ) + 1 := Nat.lt_floor_add_one _
  have hratio : 4 / (R : ℝ) ≤ 64 / L := by
    apply (div_le_iff₀ hRpos).2
    rw [div_mul_eq_mul_div, le_div_iff₀ hLpos]
    linarith
  calc
    _ ≤ μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) seed 4 R)} :=
      measure_filledPlanarComponent_radius_gt_le_circuit_defect
        harrows hπ height hheight seed hL
    _ ≤ ENNReal.ofReal (2 * (4 / (R : ℝ)) ^ β) := htail R hR
    _ ≤ ENNReal.ofReal (2 * (64 / L) ^ β) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hratio hβ.le) (by norm_num))
    _ = _ := by
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity),
        Real.rpow_neg_eq_inv_rpow, mul_assoc]

/-- One probability-one event has bounded planar components everywhere off
`embeddedAgreementEdges`, using the source-tail prefactor `2` on the existing
Lean circuit event. The intersection is over the countable subtype of odd faces. -/
theorem ae_allPlanarComponents_bounded_of_two_mul_circuit_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {π : Measure Environment}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    {β : ℝ} (hβ : 0 < β)
    (htail : ∀ v : Lattice, OddFace v → ∀ R : ℕ, 8 ≤ R →
      μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) v 4 R)} ≤
        ENNReal.ofReal (2 * (4 / (R : ℝ)) ^ β)) :
    ∀ᵐ ω ∂π, ∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
      Bornology.IsBounded (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p) := by
  have hreal : Tendsto (fun L : ℝ => 2 * (64 : ℝ) ^ β * L ^ (-β)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hβ).const_mul (2 * (64 : ℝ) ^ β)
  have hlim : Tendsto (fun L : ℝ => ENNReal.ofReal (2 * (64 : ℝ) ^ β * L ^ (-β)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hreal
  have hfinite (v : {v : Lattice // OddFace v}) : ∀ᵐ ω ∂π,
      Bornology.IsBounded (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
        (Pick.toReal v.1)) := by
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (64 : ℝ)] with L hL
    have hsubset : {ω | ¬ Bornology.IsBounded
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ (Pick.toReal v.1))} ⊆
        {ω | PlanarComponentRadiusGt (normalizedHeight ω) v.1 L} := fun _ h => Or.inl h
    exact (measure_mono hsubset).trans
      (measure_filledPlanarComponent_radius_gt_le_two_mul_power harrows hπ height hheight
        v.1 hβ (htail v.1 v.2) hL)
  filter_upwards [ae_all_iff.mpr hfinite] with ω hω
  exact fun _ hp => isBounded_planarComponent_of_allOddFaces (fun v hv => hω ⟨v, hv⟩) hp

end SquareIce.TorusLimit
