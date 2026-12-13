import SquareIce.Analysis.Occupation.OccupationEvent

/-! # Simultaneous occupation estimates in the three directions -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

open MeasureTheory Filter Set
open scoped ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- We index the two coordinate vectors and their sum by `Fin 3`. -/
def occupationDirection (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1] i

theorem norm_occupationDirection_le (i : Fin 3) : ‖occupationDirection i‖ ≤ 2 := by
  have h (j : Fin 2) : ‖(EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp
  fin_cases i
  · exact (h 0).trans_le (by norm_num)
  · exact (h 1).trans_le (by norm_num)
  · change ‖EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single (ι := Fin 2) 1 1‖ ≤ _
    exact (norm_add_le _ _).trans (by rw [h, h]; norm_num)

private theorem summable_six_events {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (S : ℕ → Fin 3 → Bool → Set α)
    {g : ℕ → ℝ} (hg : Summable g)
    (hs : ∀ᶠ n in atTop, ∀ i e, μ.real (S n i e) ≤ g n) :
    Summable (fun n => μ.real (⋃ i, ⋃ e, S n i e)) ∧
    (∀ᵐ a ∂μ, ∀ᶠ n in atTop, ∀ i e, a ∉ S n i e) := by
  let B := fun n => ⋃ i, ⋃ e, S n i e
  have h : Summable (fun n => μ.real (B n)) := by
    apply Summable.of_norm_bounded_eventually_nat (hg.mul_left 6)
    filter_upwards [hs] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 3, ∑ _ : Bool, g n := Finset.sum_le_sum fun i _ =>
        (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun e _ => hn i e)
      _ = _ := by simp; ring
  refine ⟨h, ?_⟩
  have ht : ∑' n, μ (B n) ≠ ∞ := by
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem ht] with a ha
  exact ha.mono fun n hn i e h' => hn (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨e, h'⟩⟩)

/-- The union of the six exceptional events has summable probabilities.
On the common extension, almost surely, both occupation estimates hold
eventually in all three directions. -/
theorem PlanarOccupationEstimate.simultaneous {D : StationaryModel} {x : ℕ} {C₀ a γ A δ m : ℝ}
    (h : PlanarOccupationEstimate D x C₀ a γ) (hA : 100 < γ * (A - x))
    (hδ : 0 < δ) (ha : δ < a) (hδ' : δ < 1 / 8) (hm : 0 < m)
    (hs : Summable (fun n : ℕ => occupationScale D A n ^ (-12 : ℝ))) :
    let U := occupationCells D A
    let μ := commonQuenchedLaw D U 0
    Summable (fun n => μ.real (⋃ i, ⋃ e, occupationEvent D x C₀ A δ m n (occupationDirection i) e)) ∧
    ∃ G : ℝ, 0 < G ∧ ∀ᵐ q ∂μ, ∀ᶠ n in atTop, ∀ (i : Fin 3) (e : Bool),
      let p := occupationDirection i
      let s := occupationScale D A n
      let T := (2 : ℝ) ^ n
      let F := commonDensity U n (occupationCutoff D x C₀ A n) (pair p (s • p)) s e
      q ∉ occupationEvent D x C₀ A δ m n p e ∧
        commonOccupation U F q.1 0 (T*m) q.2 ≤ G*T*(if e then s ^ (-δ) else s) := by
  intro U μ
  obtain ⟨B, G, _, hG, hN⟩ := h hA hδ ha hδ' hm
  let S := fun n i e => occupationEvent D x C₀ A δ m n (occupationDirection i) e
  obtain ⟨hsum, he⟩ := summable_six_events μ S (hs.mul_left B)
    (hN.mono fun n hn i e => (hn _ (norm_occupationDirection_le i) e).1)
  refine ⟨hsum, G, hG, ?_⟩
  filter_upwards [he] with q hq
  filter_upwards [hN, hq] with n hn hqn
  exact fun i e => ⟨hqn i e, (hn _ (norm_occupationDirection_le i) e).2 q (hqn i e)⟩

end
end SquareIce.FiniteCell.ShortInterval
