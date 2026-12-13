import SquareIce.Components.Radius.RealRadiusCutoff
import SquareIce.Analysis.Contraction.FixedCutoffUniform

/-!
# Cell data of a bounded radius cutoff

We verify finite range on each finite cell and identify the laws of the
restricted cell data using the stationary checkerboard-phase action.
-/

open MeasureTheory Set Classical
open scoped BigOperators InnerProductSpace

namespace SquareIce.ComponentBandBridge.RealRadiusCutoff

open SquareIce.Components SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Grid

noncomputable section

private theorem componentMultiplicity_le_of_radius {ω : Environment}
    (i : OddFaceIndex) (hC : FiniteComponentAt i.1 ω)
    {M : ℕ} (hr : dualRadius (normalizedHeight ω) i.1 hC ≤ (M : ℝ) + 1) :
    componentMultiplicity (normalizedHeight ω) i.1 ≤ (2 * M + 1) ^ 2 := by
  let h := normalizedHeight ω
  have hi := complementComponent_subset_dualFill i.2 hC (seed_mem_complementComponent h i.1)
  rw [componentMultiplicity, Set.ncard_eq_toFinset_card _ hC, ← card_centeredFaceBox i.1 M]
  apply Finset.card_le_card
  intro z hz
  have hzfill := complementComponent_subset_dualFill i.2 hC (hC.mem_toFinset.mp hz)
  have hd := dist_le_dualRadius_sub_one hC hzfill hi
  rw [dist_integerToPlane, lInfinityDist] at hd
  have hcoord₁ : |(i.1.1 - z.1 : ℤ)| ≤ (M : ℤ) := by
    have hdist := (le_max_left _ _).trans hd
    have : (|(i.1.1 - z.1 : ℤ)| : ℝ) ≤ (M : ℝ) := by linarith only [hr, hdist]
    exact_mod_cast this
  have hcoord₂ : |(i.1.2 - z.2 : ℤ)| ≤ (M : ℤ) := by
    have hdist := (le_max_right _ _).trans hd
    have : (|(i.1.2 - z.2 : ℤ)| : ℝ) ≤ (M : ℝ) := by linarith only [hr, hdist]
    exact_mod_cast this
  rw [mem_centeredFaceBox]
  rw [abs_le] at hcoord₁ hcoord₂
  omega

private theorem finite_range_cutoffSummand {I : Set ℝ} {M : ℕ}
    (hI : I ⊆ Iic ((M : ℝ) + 1)) (i : OddFaceIndex) (x : Lattice) :
    (range fun ω => if ActiveAt I i x ω then normalizedSummand i x ω else 0).Finite := by
  let K := (M : ℤ) + 1
  let S := (fun z : ℤ × ℕ => (z.2 : ℝ)⁻¹ * (z.1 : ℝ)) ''
    (Icc (-K) K ×ˢ Icc 1 ((2 * M + 1) ^ 2))
  have hS : S.Finite := ((finite_Icc _ _).prod (finite_Icc _ _)).image _
  apply (hS.insert 0).subset
  rintro _ ⟨ω, rfl⟩
  dsimp only
  by_cases h : ActiveAt I i x ω
  · rw [if_pos h, mem_insert_iff]
    right
    obtain ⟨hC, _, hr⟩ := h
    let z : ℤ := oddSpin (normalizedHeight ω) i.1 *
      componentPotentialOrZero (normalizedHeight ω) i.1 x
    let m := componentMultiplicity (normalizedHeight ω) i.1
    refine ⟨(z, m), mem_prod.mpr ⟨?_, ?_⟩, ?_⟩
    · have hz : |z| ≤ K := by
        have hs : |oddSpin (normalizedHeight ω) i.1| = 1 := by
          rcases oddSpin_eq_or (normalizedHeight ω) i.1 with h | h <;> simp [h]
        have hb := (abs_componentPotential_le_dualRadius (normalizedHeight ω) i.1 hC x).trans (hI hr)
        dsimp only [z, K]
        rw [abs_mul, hs, one_mul, componentPotentialOrZero_of_finite hC]
        exact_mod_cast hb
      exact mem_Icc.mpr (abs_le.mp hz)
    · exact mem_Icc.mpr ⟨componentMultiplicity_pos hC, componentMultiplicity_le_of_radius i hC (hI hr)⟩
    · simp only [normalizedSummand, m, z, Int.cast_mul, AEActualBandData.saturatedSummand]
  · rw [if_neg h]
    exact mem_insert 0 S

theorem finite_range_value {I : Set ℝ} {M : ℕ}
    (hI : I ⊆ Iic ((M : ℝ) + 1)) (x : Lattice) :
    (range (value I M x)).Finite := by
  let s := candidates M x
  let f : OddFaceIndex → Environment → ℝ := fun i ω =>
    if ActiveAt I i x ω then normalizedSummand i x ω else 0
  let t : s → Set ℝ := fun i => range (f i.1)
  have ht := Set.Finite.pi (t := t) (fun i => finite_range_cutoffSummand hI i.1 x)
  apply (ht.image (fun v : s → ℝ => ∑ i, v i)).subset
  rintro _ ⟨ω, rfl⟩
  refine ⟨fun i => f i.1 ω, fun i _ => ⟨ω, rfl⟩, ?_⟩
  exact Finset.sum_coe_sort s (fun i => f i ω)

theorem finite_range_phaseField (I : Set ℝ) (M : ℕ)
    (hI : I ⊆ Iic ((M : ℝ) + 1)) (x : Lattice) :
    (range (fun a : Ω => (phaseField I M hI).toFun a.2 a.1 x)).Finite := by
  let t : Phase → Set ℝ := fun σ => range (value I M (x - phaseAnchor σ))
  apply (Set.finite_iUnion (f := t) (fun σ => finite_range_value hI (x - phaseAnchor σ))).subset
  rintro _ ⟨a, rfl⟩
  exact mem_iUnion.mpr ⟨a.2, translate (phaseAnchor a.2) a.1, rfl⟩

/-- The face values of the radius cutoff on the rectangle with lower-left
corner `z`. -/
def cellData (I : Set ℝ) (M : ℕ) (hI : I ⊆ Iic ((M : ℝ) + 1))
    (U : Rect) (z : Lattice) : FiniteRangeMap Ω (Face U → ℝ) where
  toFun a f := (phaseField I M hI).toFun a.2 a.1 (z + ((f.1.val : ℤ), (f.2.val : ℤ)))
  measurable_toFun := by
    apply measurable_pi_lambda
    intro f
    apply measurable_from_prod_countable_left
    intro σ
    exact (phaseField I M hI).measurable_toFun σ _
  finite_range := by
    let t : Face U → Set ℝ := fun f => range (fun a : Ω =>
      (phaseField I M hI).toFun a.2 a.1 (z + ((f.1.val : ℤ), (f.2.val : ℤ))))
    apply (Set.Finite.pi (t := t) (fun f => finite_range_phaseField I M hI _)).subset
    rintro _ ⟨a, rfl⟩
    exact fun f _ => ⟨a, rfl⟩

theorem restrictTile_cellData_eq (I : Set ℝ) (M : ℕ) (hI : I ⊆ Iic ((M : ℝ) + 1))
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r) (q : Fin N × Fin N) (a : Ω) :
    restrictTileFace N r hN hr q ((cellData I M hI (largeSquare N r hN hr) 0).toFun a) =
      (cellData I M hI (smallSquare r hr) 0).toFun
        (augTranslate (((q.1.val : ℤ) * r), ((q.2.val : ℤ) * r)) a) := by
  funext f
  let w : Lattice := (((q.1.val : ℤ) * r), ((q.2.val : ℤ) * r))
  simp only [restrictTileFace, cellData, augTranslate, zero_add]
  change (phaseField I M hI).toFun a.2 a.1
      ((((q.1.val * r + f.1.val : ℕ) : ℤ), ((q.2.val * r + f.2.val : ℕ) : ℤ))) =
    (phaseField I M hI).toFun (phaseIncrement w + a.2) (translate w a.1)
      ((f.1.val : ℤ), (f.2.val : ℤ))
  rw [add_comm (phaseIncrement w), (phaseField I M hI).covariant]
  congr 1
  simp only [w, Nat.cast_add, Nat.cast_mul, Prod.mk_add_mk]
  exact congrArg₂ Prod.mk (add_comm _ _) (add_comm _ _)

/-- Every tile has the same expected dual energy as a square of its size
at the origin, with the exact stationary phase law. -/
theorem integral_tile_dualCellEnergy_eq (D : StationaryModel)
    (I : Set ℝ) (M : ℕ) (hI : I ⊆ Iic ((M : ℝ) + 1))
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r) (q : Fin N × Fin N)
    (ν : ℝ) (hν : 0 < ν) (P : SquareIce.FiniteCell.Datum2) :
    (∫ a, dualCellEnergy (smallSquare r hr)
      (restrictTileFace N r hN hr q ((cellData I M hI (largeSquare N r hN hr) 0).toFun a))
        ν hν P ∂law D) =
    ∫ a, dualCellEnergy (smallSquare r hr)
      ((cellData I M hI (smallSquare r hr) 0).toFun a) ν hν P ∂law D := by
  simp_rw [restrictTile_cellData_eq]
  exact (measurePreserving_augTranslate D (((q.1.val : ℤ) * r), ((q.2.val : ℤ) * r))).integral_comp
    (augTranslateEquiv (((q.1.val : ℤ) * r), ((q.2.val : ℤ) * r))).measurableEmbedding
    (fun a : Ω => dualCellEnergy (smallSquare r hr)
      ((cellData I M hI (smallSquare r hr) 0).toFun a) ν hν P)

/-- Coarsening a square reduces the expected dual energy for the same cutoff. -/
theorem integral_dualCellEnergy_le_of_tiling (D : StationaryModel)
    (I : Set ℝ) (K : ℕ) (hI : I ⊆ Iic ((K : ℝ) + 1))
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (ν : ℝ) (hν : 0 < ν) (P : SquareIce.FiniteCell.Datum2) :
    (∫ a, dualCellEnergy (largeSquare N r hN hr)
      ((cellData I K hI (largeSquare N r hN hr) 0).toFun a) ν hν P ∂law D) ≤
    ∫ a, dualCellEnergy (smallSquare r hr)
      ((cellData I K hI (smallSquare r hr) 0).toFun a) ν hν P ∂law D :=
  integral_finiteRange_dualCellEnergy_le_of_stationary (law D) N r hN hr ν hν P
    (cellData I K hI (largeSquare N r hN hr) 0) _
    (fun q => integral_tile_dualCellEnergy_eq D I K hI N r hN hr q ν hν P)

/-- Section 5's contraction for the radius-selected fields. The stationary
law gives all tile expectations from the field on the corresponding square
at the origin. For a planar radius set `J`, take `I = (· + 2) ⁻¹' J`. -/
theorem exists_radius_fixedCutoff_contraction {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ (b₀ : ℕ) (C θ : ℝ), 1 ≤ b₀ ∧ 0 < C ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (D : StationaryModel) (I : Set ℝ) (K : ℕ) (hI : I ⊆ Iic ((K : ℝ) + 1))
      (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
      (ν : ℝ) (hν : 0 < ν) (s : ℝ) (hs : ν ≤ s)
      (hNlarge : 3 ^ b₀ ≤ N) (hMlarge : C * s / ν ≤ (M : ℝ))
      (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)),
    let U := largeSquare N (M*k) hN (Nat.mul_pos hM hk)
    let Q := smallSquare (M*k) (Nat.mul_pos hM hk)
    let V := smallSquare k hk
    let restrict := restrictTileFace N (M*k) hN (Nat.mul_pos hM hk)
    let g := (cellData I K hI U 0).toFun
    let t := (Real.sqrt s)⁻¹
    ∀ (G : Set Ω), MeasurableSet G →
    (∀ a ∈ G, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M)
      (X : SquareIce.FiniteCell.Datum2),
      inner ℝ X (SquareIce.FiniteCell.coarseOperator ν hν
        (streamOperator V (restrictTileFace M k hM hk j (restrict q (g a))))
        (datumConstant V) (potZero V) (solZero V) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2)) →
    (∀ q : Fin N × Fin N,
      (∫ a, ‖normalizedCellCoarse Q (restrict q (g a)) ν hν t -
        ContinuousLinearMap.id ℝ SquareIce.FiniteCell.Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2) →
    let gn := ∫ a, dualCellEnergy U (g a) ν hν (datumDiagonalScale t (SquareIce.FiniteCell.pair p p))
      ∂law D
    let gm := ∫ a, dualCellEnergy Q ((cellData I K hI Q 0).toFun a) ν hν
      (datumDiagonalScale t (SquareIce.FiniteCell.pair p p)) ∂law D
    let Mn := Real.sqrt (∫ a, ‖normalizedCellCoarse U (g a) ν hν t‖ ^ 2 ∂law D)
    let Hn := Real.sqrt (∫ a, (cellHeightMaximum U (g a)) ^ 2 ∂law D)
    gn ≤ θ * gm + C * ε ^ 2 * ‖p‖ ^ 2 + C * (1 + Mn) * ‖p‖ ^ 2 *
      (((M*k : ℕ) : ℝ) / ((N*(M*k) : ℕ) : ℝ) * (1 + ν⁻¹ * Hn) +
        Real.sqrt ((law D).real Gᶜ)) := by
  obtain ⟨b₀, C, θ, hb₀, hC, hθ, hθ₁, hcontraction⟩ :=
    exists_finiteRange_fixedCutoff_uniform_contraction hC₀
  refine ⟨b₀, C, θ, hb₀, hC, hθ, hθ₁, ?_⟩
  intro D I K hI N M k hN hM hk ν hν s hs hNlarge hMlarge ε p
  dsimp only
  intro G hG hAfine herror
  exact hcontraction (law D) N M k hN hM hk ν hν s hs hNlarge hMlarge ε p _
    (cellData I K hI (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) 0)
    G hG hAfine
    (fun q => integral_tile_dualCellEnergy_eq D I K hI N (M*k) hN (Nat.mul_pos hM hk) q ν hν _)
    herror

end
end SquareIce.ComponentBandBridge.RealRadiusCutoff
