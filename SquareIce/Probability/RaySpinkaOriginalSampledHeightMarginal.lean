import SquareIce.Probability.RaySpinkaAdaptiveOriginalFullOutput

/-!
# The full original output has the unchanged sampled-height marginal

Every adaptive fibre has the same height outside the radius-two diamond.  The
proof uses the frozen radius-three boundary, the common zero circuit, and the
native exterior-connectivity path.  Consequently the first input in the full
stitched output is redundant: the stitched height is literally the second
sampled height, including outside the enclosure.  Its exact PMF is therefore
the original uniform sampled-height pushforward.  This is a finite
original-diamond identity, not a nested or infinite-volume mixing theorem.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

set_option maxHeartbeats 800000

private local instance originalSampledMarginalPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

private lemma mem_frozenBoundary_of_mem_three_not_mem_two
    (v : DiamondDomain) (hv : v.1 ∉ diamond 2) :
    v ∈ internalBoundary (diamond 3) := by
  rw [mem_internalBoundary]
  rcases v with ⟨⟨x, y⟩, h3⟩
  change (x, y) ∉ diamond 2 at hv
  rw [mem_diamond] at h3
  rcases h3 with ⟨⟨hxl, hxu, hyl, hyu⟩, hxy⟩
  interval_cases x <;> interval_cases y <;>
    norm_num [east, north, west, south, mem_diamond] at *

/-- On the whole complement of the radius-two diamond, the global colouring
is the fixed alternating colouring.  The radius-three shell is frozen; beyond
it this is the definition of the global extension. -/
private lemma diamondGlobalColor_exterior (c : DiamondAdaptiveFiber)
    {z : ℤ × ℤ} (hz : z ∉ diamond 2) :
    diamondGlobalColor c z = diamondOutside z := by
  by_cases h3 : z ∈ diamond 3
  · let v : DiamondDomain := ⟨z, h3⟩
    change (if h : z ∈ diamond 3 then c.1.1 ⟨z, h⟩ else diamondOutside z) = _
    rw [dif_pos h3]
    simpa [diamondOutside, diamondModel, squareLatticeModel, v] using
      c.1.2.2 v (mem_frozenBoundary_of_mem_three_not_mem_two v hz)
  · simp [diamondGlobalColor, h3]

private lemma exteriorStep_symm {z w : ℤ × ℤ}
    (h : AvoidingColoringStep diamondCircuit z w) :
    AvoidingColoringStep diamondCircuit w z :=
  ⟨coloringAdjacent_symm h.1, h.2.2, h.2.1⟩

private lemma exteriorReach_symm {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z w) :
    Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) w z := by
  induction h with
  | refl => exact .refl
  | tail hzw hxy ih => exact Relation.ReflTransGen.head (exteriorStep_symm hxy) ih

private lemma not_mem_diamond_two_of_exteriorReach {z w : ℤ × ℤ}
    (hz : z ∉ diamond 2)
    (h : Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z w) :
    w ∉ diamond 2 := by
  induction h with
  | refl => exact hz
  | tail hzw hxy ih =>
      intro hw
      exact hxy.2.2 (mem_circuit_of_inside_outside hw ih
        (coloringAdjacent_symm hxy.1))

private lemma exteriorPathHeightFrom_eq (c d : DiamondAdaptiveFiber) :
    pathHeightFrom (diamondGlobalColor c) (2, 0)
      [(3, 0), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)] =
    pathHeightFrom (diamondGlobalColor d) (2, 0)
      [(3, 0), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)] := by
  have hc0 : (2, 0) ∈ diamondCircuit := by norm_num [diamondCircuit]
  have h3 : ((3, 0) : ℤ × ℤ) ∉ diamond 2 := by norm_num [mem_diamond]
  have h40 : ((4, 0) : ℤ × ℤ) ∉ diamond 2 := by norm_num [mem_diamond]
  have h41 : ((4, 1) : ℤ × ℤ) ∉ diamond 2 := by norm_num [mem_diamond]
  have h42 : ((4, 2) : ℤ × ℤ) ∉ diamond 2 := by norm_num [mem_diamond]
  have h43 : ((4, 3) : ℤ × ℤ) ∉ diamond 2 := by norm_num [mem_diamond]
  have h44 : ((4, 4) : ℤ × ℤ) ∉ diamond 2 := by norm_num [mem_diamond]
  simp only [pathHeightFrom]
  rw [diamondGlobalColor_circuit c hc0, diamondGlobalColor_circuit d hc0,
    diamondGlobalColor_exterior c h3, diamondGlobalColor_exterior d h3,
    diamondGlobalColor_exterior c h40, diamondGlobalColor_exterior d h40,
    diamondGlobalColor_exterior c h41, diamondGlobalColor_exterior d h41,
    diamondGlobalColor_exterior c h42, diamondGlobalColor_exterior d h42,
    diamondGlobalColor_exterior c h43, diamondGlobalColor_exterior d h43,
    diamondGlobalColor_exterior c h44, diamondGlobalColor_exterior d h44]

private lemma diamondHeight_exterior_anchor (c d : DiamondAdaptiveFiber) :
    diamondHeight c (4, 4) = diamondHeight d (4, 4) := by
  let q : List (ℤ × ℤ) := [(3, 0), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)]
  have hp : LatticeAdjacentFrom (2, 0) q := by
    norm_num [q, LatticeAdjacentFrom, ColoringAdjacent, east, north]
  have hc := lift_pathHeightFrom (diamondGlobalColor c)
    (diamondGlobalColor_proper c) (diamondAnchor c) (2, 0) q hp
  have hd := lift_pathHeightFrom (diamondGlobalColor d)
    (diamondGlobalColor_proper d) (diamondAnchor d) (2, 0) q hp
  have hend : pathEnd (2, 0) q = (4, 4) := rfl
  have hc0 : (2, 0) ∈ diamondCircuit := by norm_num [diamondCircuit]
  rw [hend] at hc hd
  change diamondHeight c (4, 4) - diamondHeight c (2, 0) = _ at hc
  change diamondHeight d (4, 4) - diamondHeight d (2, 0) = _ at hd
  rw [diamondHeight_circuit c hc0] at hc
  rw [diamondHeight_circuit d hc0] at hd
  change diamondHeight c (4, 4) - 0 = _ at hc
  change diamondHeight d (4, 4) - 0 = _ at hd
  simp only [sub_zero] at hc hd
  rw [hc, hd]
  exact exteriorPathHeightFrom_eq c d

private lemma diamondHeight_eq_of_exteriorReach (c d : DiamondAdaptiveFiber)
    {z w : ℤ × ℤ} (hz : z ∉ diamond 2)
    (h : Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z w)
    (h0 : diamondHeight c z = diamondHeight d z) :
    diamondHeight c w = diamondHeight d w := by
  induction h with
  | refl => exact h0
  | tail hzw hxy ih =>
      have ha : _ ∉ diamond 2 := not_mem_diamond_two_of_exteriorReach hz hzw
      have hb : _ ∉ diamond 2 := not_mem_diamond_two_of_exteriorReach hz (hzw.tail hxy)
      have hc := lift_step_of_adjacent (diamondGlobalColor c)
        (diamondGlobalColor_proper c) (diamondAnchor c) hxy.1
      have hd := lift_step_of_adjacent (diamondGlobalColor d)
        (diamondGlobalColor_proper d) (diamondAnchor d) hxy.1
      change diamondHeight c _ - diamondHeight c _ = _ at hc
      change diamondHeight d _ - diamondHeight d _ = _ at hd
      rw [diamondGlobalColor_exterior c ha, diamondGlobalColor_exterior c hb] at hc
      rw [diamondGlobalColor_exterior d ha, diamondGlobalColor_exterior d hb] at hd
      omega

private lemma diamondHeight_exterior_eq (c d : DiamondAdaptiveFiber)
    {z : ℤ × ℤ} (hz : z ∉ diamond 2) :
    diamondHeight c z = diamondHeight d z := by
  have hanchor : ((4, 4) : ℤ × ℤ) ∉ diamond 2 := by norm_num [mem_diamond]
  apply diamondHeight_eq_of_exteriorReach c d hanchor
    (exteriorReach_symm (reach_exterior_of_not_mem_diamond_two hz))
  exact diamondHeight_exterior_anchor c d

private lemma diamondSampledHeight_exterior_eq
    (c d : Coloring diamondModel) {z : ℤ × ℤ} (hz : z ∉ diamond 2) :
    diamondSampledHeight c z = diamondSampledHeight d z := by
  exact diamondHeight_exterior_eq _ _ hz

/-- The full stitched output is exactly the unchanged second sampled height.
The first donor therefore has no residual exterior effect. -/
theorem originalDiamondStitchedHeight_eq_second
    (p : Coloring diamondModel × Coloring diamondModel) :
    originalDiamondStitchedHeight p = diamondSampledHeight p.2 := by
  funext z
  by_cases hz : z ∈ diamond 2
  · simp [originalDiamondStitchedHeight, hz]
  · rw [originalDiamondStitchedHeight, if_neg hz]
    exact diamondSampledHeight_exterior_eq p.1 p.2 hz

private local instance originalSampledMarginalColouringNonempty :
    Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- The genuine full stitched-output PMF is exactly the unchanged original
sampled-height PMF, as actual functions on all full lattice heights. -/
theorem originalDiamondOutputHeightLaw_eq_sampled :
    originalDiamondOutputHeightLaw =
      (PMF.uniformOfFintype (Coloring diamondModel)).map diamondSampledHeight := by
  rw [originalDiamondOutputHeightLaw]
  have hfun : originalDiamondStitchedHeight =
      diamondSampledHeight ∘ Prod.snd := by
    funext p
    exact originalDiamondStitchedHeight_eq_second p
  rw [hfun, ← PMF.map_comp, independentColoringCoupling_snd]

/-- The literal adaptive splice's first-height marginal is the unchanged
original sampled-height PMF, without an interior restriction. -/
theorem adaptiveDiamondOriginalSplice_map_firstHeight_eq_sampled :
    (adaptiveCommonZeroHeightSplice diamondModel
      (fun (_ : Unit) (e : Empty) => e.elim) (fun _ => ())
      (fun _ => DiamondLoopSuccessState) diamondSampledHeight diamondSampledHeight).map
      (fun q => q.2.2.1) =
      (PMF.uniformOfFintype (Coloring diamondModel)).map diamondSampledHeight := by
  rw [adaptiveDiamondOriginalSplice_map_firstHeight,
    originalDiamondOutputHeightLaw_eq_sampled]

end

end SquareIce.RaySpinka
