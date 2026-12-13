import SquareIce.Analysis.Occupation.OccupationEvent
import SquareIce.Analysis.Occupation.OccupationBound

/-! # Proposition 6.13 on the common probability space -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Filter MeasureTheory Set
open scoped ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open Occupation

theorem planar_occupation_estimate {D : StationaryModel} (hmix : RaySpinka.ConditionalLocalMixing D)
    {β C C₀ a K γ : ℝ} {x : ℕ} (hC : 1 ≤ C)
    (hparam : PlanarOccupationParameters D β x C C₀ a K)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hαγ : γ < hmix.choose) :
    PlanarOccupationEstimate D x C₀ a γ := by
  intro A δ m hA hδ hδa hδ' hm
  obtain ⟨M, hM, hprob⟩ := exists_local_occupation_bound D hmix hγ hαγ
  obtain ⟨B, hB, h⟩ := hparam hγ hγ₁ hA hδ hδa hδ' hm
  have hC' : 0 < C := zero_lt_one.trans_le hC
  refine ⟨3 * fixedCost m C M B, 1 + 10*m*C + m*C*B, by unfold fixedCost; positivity,
    by positivity, ?_⟩
  filter_upwards [h] with n hn
  let U := occupationCells D A
  let r := occupationSide D A n
  let s := occupationScale D A n
  let T := (2 : ℝ) ^ n
  let J := ⌈s ^ (2 : ℕ)⌉₊
  let N := ⌈s ^ (24 : ℕ)⌉₊
  obtain ⟨hT, hr, hs, hε, hεB, hrT, hJ, hJ', hN, hN', hmesh, R, hleast,
    hR, hrR, _, _, _, _, hloc, hL, ht, hmix', hd⟩ := hn
  have hcut : occupationCutoff D x C₀ A n = R := hleast.csInf_eq
  have ho := occupationSide_odd D A n
  have hr₀ := occupationSide_pos D A n
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  let L := 7 * ⌈R⌉₊
  let t := ⌈(2 * ((14 * ⌈R⌉₊ : ℕ) : ℝ)) * s ^ (62 / γ)⌉₊
  have h2 : 2 * L = 14 * ⌈R⌉₊ := by unfold L; omega
  have hL' : 1 ≤ L := by omega
  have hw : 2 * r ≤ L := by
    have hrr : (r : ℝ) ≤ ⌈R⌉₊ := by
      change (r : ℝ) ≤ R / 16 at hrR
      linarith [Nat.le_ceil R]
    have : r ≤ ⌈R⌉₊ := by exact_mod_cast hrr
    unfold L
    omega
  have ht' : 2 * (2 * L) ≤ t := h2.symm ▸ ht
  have hmix'' : (((2 * L : ℕ) : ℝ) / t) ^ γ ≤ s ^ (-62 : ℝ) := by
    rw [h2]
    exact hmix'
  intro p hp e
  have hlocal := hloc p hp
  obtain ⟨_, hf, hf', b, V, B', hmb, hb, hmv, hv, hl, he, hb2, hv2⟩ :=
    occupationDensity_estimates D hr₀ ho hs hC hε hp hlocal e
  dsimp only [occupationEvent]
  rw [hcut]
  refine ⟨(common_occupation_le D U n ho ho R (pair p (s • p)) s e m T
    (T * s ^ (-δ))).trans ?_, ?_⟩
  · exact hprob (U := doubleCell (U n)) (r := r) (J := J) (N := N)
      hm hC' hB hδ' hs hT₀ hrT hd hmix'' hN' hJ hJ' hL' hw hw ht' hN
      _ b V B' hf hmb hb hmv hv hl he hb2 hv2 (hmesh hf')
  · exact fun q => common_occupation_good D U n hr₀ ho rfl hs hC hε hB hεB hδ hT₀ hm hp hlocal q e


end
end SquareIce.FiniteCell.ShortInterval
