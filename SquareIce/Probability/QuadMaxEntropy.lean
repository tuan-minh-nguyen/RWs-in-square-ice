import SquareIce.Probability.RaySpinkaQuadReflectedAlternatingLaw
import SquareIce.Probability.RaySpinkaTranslationErgodicity

set_option warningAsError true
set_option autoImplicit false

/-!
# Reflected alternating sources and the maximal-entropy plane law

The declarations in this file are proved from the finite local-mixing input;
maximal-entropy uniqueness is deliberately not an input.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.QuadMaxEntropy

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.RaySpinka.QuadReflectedAlternating

noncomputable section

/-- Evaluation of a four-source reflected colouring at an interior point of a
reflected cell is evaluation of that cell's source, with no rerouting through
an entropy model. -/
theorem quadReflectedColoring_apply_of_interior (M : ℕ) (hM : 0 < M)
    (f : QuadSources M) (z : Lattice)
    (hx₀ : 0 < reflectedIndex (M : ℤ) z.1)
    (hx₁ : reflectedIndex (M : ℤ) z.1 < (M : ℤ))
    (hy₀ : 0 < reflectedIndex (M : ℤ) z.2)
    (hy₁ : reflectedIndex (M : ℤ) z.2 < (M : ℤ)) :
    (quadReflectedColoring M hM f).1 z =
      (f (quadCellAt (z.1 / (M : ℤ)) (z.2 / (M : ℤ)))).1
        ⟨(reflectedIndex (M : ℤ) z.1, reflectedIndex (M : ℤ) z.2),
          mem_positiveSquare.mpr
            ⟨⟨hx₀.le, hx₁.le⟩, hy₀.le, hy₁.le⟩⟩ := by
  change (((reflectedBoxHeight (M : ℤ) (fun i j a b =>
    boxHeightExtension M (sourceBoxHeight M (f (quadCellAt i j))) a b) z : ℤ) :
      ZMod 3)) = _
  unfold reflectedBoxHeight
  dsimp only
  rw [boxHeightExtension_apply M _ hx₀.le hx₁.le hy₀.le hy₁.le]
  exact sourceBoxHeight_color M _ _

/-- The same formula for a single repeated source. -/
theorem singleSourceReflectedColoring_apply_of_interior (M : ℕ) (hM : 0 < M)
    (c : AlternatingSource M) (z : Lattice)
    (hx₀ : 0 < reflectedIndex (M : ℤ) z.1)
    (hx₁ : reflectedIndex (M : ℤ) z.1 < (M : ℤ))
    (hy₀ : 0 < reflectedIndex (M : ℤ) z.2)
    (hy₁ : reflectedIndex (M : ℤ) z.2 < (M : ℤ)) :
    (quadReflectedColoring M hM (fun _ => c)).1 z =
      c.1 ⟨(reflectedIndex (M : ℤ) z.1, reflectedIndex (M : ℤ) z.2),
        mem_positiveSquare.mpr ⟨⟨hx₀.le, hx₁.le⟩, hy₀.le, hy₁.le⟩⟩ := by
  exact quadReflectedColoring_apply_of_interior M hM (fun _ => c) z hx₀ hx₁ hy₀ hy₁

/-- A product fibre of a projection from a finite function type splits into
the fibre at the selected coordinate and all remaining coordinates. -/
def fiberFunSplitAt {ι β B : Type*} [DecidableEq ι] (i : ι)
    (G : β → B) (b : B) :
    {f : (ι → β) // G (f i) = b} ≃
      {x : β // G x = b} × ({j : ι // j ≠ i} → β) :=
  (Equiv.subtypeEquiv (Equiv.funSplitAt i β)
    (p := fun f : (ι → β) => G (f i) = b)
    (q := fun x : β × ({j : ι // j ≠ i} → β) => G x.1 = b)
    (fun _ => Iff.rfl)).trans
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : β => G x = b))

/-- Cardinality of a projection fibre in a finite product. -/
theorem card_fiber_funSplitAt {ι β B : Type*} [Fintype ι] [Fintype β] [Fintype B]
    [DecidableEq ι] [DecidableEq B] (i : ι) (G : β → B) (b : B) :
    Fintype.card {f : (ι → β) // G (f i) = b} =
      Fintype.card {x : β // G x = b} *
        (Fintype.card β) ^ (Fintype.card {j : ι // j ≠ i}) := by
  classical
  rw [Fintype.card_congr (fiberFunSplitAt i G b), Fintype.card_prod,
    Fintype.card_fun]

/-- Counting normalizations sums over a projection fibre. -/
theorem sum_boole_funSplitAt {ι β B : Type*} [Fintype ι] [Fintype β] [Fintype B]
    [DecidableEq ι] [DecidableEq B] (i : ι) (G : β → B) (b : B) :
    (∑ f : (ι → β), if G (f i) = b then (1 : ℝ) else 0) =
      (∑ x : β, if G x = b then (1 : ℝ) else 0) *
        (Fintype.card β) ^ (Fintype.card {j : ι // j ≠ i}) := by
  classical
  simp_rw [Finset.sum_boole]
  rw [(Fintype.card_subtype (fun f : (ι → β) => G (f i) = b)).symm,
    (Fintype.card_subtype (fun x : β => G x = b)).symm]
  exact_mod_cast card_fiber_funSplitAt (B := B) i G b

end

end SquareIce.RaySpinka.QuadMaxEntropy

namespace SquareIce.RaySpinka.QuadMaxEntropy

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka.QuadReflectedAlternating

noncomputable section

/-- Independent reflections in the two coordinate axes. -/
def axisSignPoint (sx sy : Bool) (z : Lattice) : Lattice :=
  (if sx then -z.1 else z.1, if sy then -z.2 else z.2)

@[simp] lemma axisSignPoint_involutive (sx sy : Bool) (z : Lattice) :
    axisSignPoint sx sy (axisSignPoint sx sy z) = z := by
  cases sx <;> cases sy <;> simp [axisSignPoint]

lemma coloringAdjacent_axisSignPoint_map (sx sy : Bool) {z w : Lattice}
    (h : ColoringAdjacent z w) :
    ColoringAdjacent (axisSignPoint sx sy z) (axisSignPoint sx sy w) := by
  rcases h with h | h | h | h
  all_goals
    subst_vars
    cases sx <;> cases sy <;>
      simp_all [axisSignPoint, ColoringAdjacent, east, north, Prod.ext_iff]

lemma coloringAdjacent_axisSignPoint_iff (sx sy : Bool) (z w : Lattice) :
    ColoringAdjacent (axisSignPoint sx sy z) (axisSignPoint sx sy w) ↔
      ColoringAdjacent z w := by
  constructor
  · intro h
    have hm := coloringAdjacent_axisSignPoint_map sx sy h
    simpa only [axisSignPoint_involutive] using hm
  · exact coloringAdjacent_axisSignPoint_map sx sy

/-- Precomposition of a proper colouring by independent axis reflections. -/
def axisSignColoring (sx sy : Bool) (c : ProperColoring) : ProperColoring where
  val z := c.1 (axisSignPoint sx sy z)
  property := by
    rw [isProperColoring_iff_adjacent]
    intro z w hzw
    exact (isProperColoring_iff_adjacent c.1).mp c.2 _ _
      ((coloringAdjacent_axisSignPoint_iff sx sy z w).mpr hzw)

lemma measurable_axisSignColoring (sx sy : Bool) :
    Measurable (axisSignColoring sx sy) := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro z
  exact (measurable_pi_apply (axisSignPoint sx sy z)).comp measurable_subtype_coe

lemma continuous_axisSignColoring (sx sy : Bool) :
    Continuous (axisSignColoring sx sy) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro z
  exact (continuous_apply (axisSignPoint sx sy z)).comp continuous_subtype_val

lemma evenVertex_axisSignPoint_iff (sx sy : Bool) (z : Lattice) :
    EvenVertex (axisSignPoint sx sy z) ↔ EvenVertex z := by
  cases sx <;> cases sy <;>
    simp only [axisSignPoint, Bool.false_eq_true, ↓reduceIte, EvenVertex,
      Int.even_iff] <;> omega

lemma alternatingColor_axisSignPoint (sx sy : Bool) (i j : ZMod 3) (z : Lattice) :
    alternatingColor i j (axisSignPoint sx sy z) = alternatingColor i j z := by
  by_cases hz : EvenVertex z
  · rw [alternatingColor, alternatingColor, if_pos hz,
      if_pos ((evenVertex_axisSignPoint_iff sx sy z).mpr hz)]
  · rw [alternatingColor, alternatingColor, if_neg hz,
      if_neg (fun h => hz ((evenVertex_axisSignPoint_iff sx sy z).mp h))]

/-- Axis reflections on a finite alternating-domain colouring. -/
def axisSignFiniteColoring (D : Finset Lattice) (sx sy : Bool)
    (hD : ∀ z, z ∈ D ↔ axisSignPoint sx sy z ∈ D)
    (c : Coloring (squareLatticeModel D 0 1)) :
    Coloring (squareLatticeModel D 0 1) where
  val v := c.1 ⟨axisSignPoint sx sy v.1, (hD v.1).mp v.2⟩
  property := by
    constructor
    · intro v w hvw heq
      change ColoringAdjacent v.1 w.1 at hvw
      exact c.2.1 ⟨axisSignPoint sx sy v.1, (hD v.1).mp v.2⟩
        ⟨axisSignPoint sx sy w.1, (hD w.1).mp w.2⟩
        (show ColoringAdjacent (axisSignPoint sx sy v.1) (axisSignPoint sx sy w.1) from
          (coloringAdjacent_axisSignPoint_iff sx sy v.1 w.1).mpr hvw) heq
    · intro v hv
      change v ∈ internalBoundary D at hv
      have hv' : (⟨axisSignPoint sx sy v.1, (hD v.1).mp v.2⟩ : D) ∈
          internalBoundary D := by
        rw [mem_internalBoundary] at hv ⊢
        have out (z : Lattice) (hz : z ∉ D) : axisSignPoint sx sy z ∉ D :=
          fun h => hz ((hD z).mpr h)
        have hsub (x : ℤ) : 1 - x = -x + 1 := by ring
        have hneg (x : ℤ) : -(x - 1) = -x + 1 := by ring
        rcases hv with he | hn | hw | hs
        · cases sx <;> cases sy <;>
            simp only [axisSignPoint, east, north, west, south, Bool.false_eq_true,
              ↓reduceIte, sub_eq_add_neg] at out ⊢
          · exact Or.inl (out (east v.1) he)
          · exact Or.inl (out (east v.1) he)
          · refine Or.inr (Or.inr (Or.inl ?_))
            simpa [east, west, add_comm] using out (east v.1) he
          · refine Or.inr (Or.inr (Or.inl ?_))
            simpa [east, west, add_comm] using out (east v.1) he
        · cases sx <;> cases sy <;>
            simp only [axisSignPoint, east, north, west, south, Bool.false_eq_true,
              ↓reduceIte, sub_eq_add_neg] at out ⊢
          · exact Or.inr (Or.inl (out (north v.1) hn))
          · refine Or.inr (Or.inr (Or.inr ?_))
            simpa [north, south, add_comm] using out (north v.1) hn
          · exact Or.inr (Or.inl (out (north v.1) hn))
          · refine Or.inr (Or.inr (Or.inr ?_))
            simpa [north, south, add_comm] using out (north v.1) hn
        · cases sx <;> cases sy <;>
            simp only [axisSignPoint, east, north, west, south, Bool.false_eq_true,
              ↓reduceIte, sub_eq_add_neg] at out ⊢
          · exact Or.inr (Or.inr (Or.inl (out (west v.1) hw)))
          · exact Or.inr (Or.inr (Or.inl (out (west v.1) hw)))
          · refine Or.inl ?_
            simpa only [west, hneg] using out (west v.1) hw
          · refine Or.inl ?_
            simpa only [west, hneg] using out (west v.1) hw
        · cases sx <;> cases sy <;>
            simp only [axisSignPoint, east, north, west, south, Bool.false_eq_true,
              ↓reduceIte, sub_eq_add_neg] at out ⊢
          · exact Or.inr (Or.inr (Or.inr (out (south v.1) hs)))
          · refine Or.inr (Or.inl ?_)
            simpa only [south, hneg] using out (south v.1) hs
          · exact Or.inr (Or.inr (Or.inr (out (south v.1) hs)))
          · refine Or.inr (Or.inl ?_)
            simpa only [south, hneg] using out (south v.1) hs
      have hc := c.2.2 _ hv'
      change c.1 ⟨axisSignPoint sx sy v.1, (hD v.1).mp v.2⟩ =
        alternatingColor 0 1 (axisSignPoint sx sy v.1) at hc
      change c.1 ⟨axisSignPoint sx sy v.1, (hD v.1).mp v.2⟩ = alternatingColor 0 1 v.1
      exact hc.trans (alternatingColor_axisSignPoint sx sy 0 1 v.1)

lemma axisSignFiniteColoring_involutive (D : Finset Lattice) (sx sy : Bool)
    (hD : ∀ z, z ∈ D ↔ axisSignPoint sx sy z ∈ D)
    (c : Coloring (squareLatticeModel D 0 1)) :
    axisSignFiniteColoring D sx sy hD (axisSignFiniteColoring D sx sy hD c) = c := by
  apply Subtype.ext
  funext v
  exact congrArg c.1 (Subtype.ext (axisSignPoint_involutive sx sy v.1))

/-- The finite configuration-space equivalence induced by axis reflections. -/
def axisSignFiniteColoringEquiv (D : Finset Lattice) (sx sy : Bool)
    (hD : ∀ z, z ∈ D ↔ axisSignPoint sx sy z ∈ D) :
    Coloring (squareLatticeModel D 0 1) ≃ Coloring (squareLatticeModel D 0 1) where
  toFun := axisSignFiniteColoring D sx sy hD
  invFun := axisSignFiniteColoring D sx sy hD
  left_inv := axisSignFiniteColoring_involutive D sx sy hD
  right_inv := axisSignFiniteColoring_involutive D sx sy hD

lemma uniformOfFintype_axisSign {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply]
  conv_lhs => rw [← e.apply_symm_apply b]
  simp only [Equiv.apply_eq_iff_eq, PMF.uniformOfFintype_apply]
  rw [tsum_ite_eq' (e.symm b), Fintype.card_congr e]

lemma squareLatticeUniformLaw_map_axisSign (D : Finset Lattice) (sx sy : Bool)
    (hD : ∀ z, z ∈ D ↔ axisSignPoint sx sy z ∈ D) :
    (squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1)).map
        (axisSignFiniteColoringEquiv D sx sy hD) =
      squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1) := by
  let _ := squareLatticeColoringNonempty D (by decide : (0 : ZMod 3) ≠ 1)
  unfold squareLatticeUniformLaw
  exact uniformOfFintype_axisSign (axisSignFiniteColoringEquiv D sx sy hD)

lemma axisSignColoring_extendedProperColoring (D : Finset Lattice) (sx sy : Bool)
    (hD : ∀ z, z ∈ D ↔ axisSignPoint sx sy z ∈ D)
    (c : Coloring (squareLatticeModel D 0 1)) :
    axisSignColoring sx sy (extendedProperColoring D c) =
      extendedProperColoring D (axisSignFiniteColoringEquiv D sx sy hD c) := by
  apply Subtype.ext
  funext z
  change extendColor D c (axisSignPoint sx sy z) =
    extendColor D (axisSignFiniteColoringEquiv D sx sy hD c) z
  by_cases hz : z ∈ D
  · simp only [extendColor, dif_pos hz, dif_pos ((hD z).mp hz)]
    rfl
  · have hRz : axisSignPoint sx sy z ∉ D := fun h => hz ((hD z).mpr h)
    simp only [extendColor, dif_neg hz, dif_neg hRz]
    exact alternatingColor_axisSignPoint sx sy 0 1 z

lemma extendedColoringLaw_map_axisSign (D : Finset Lattice) (sx sy : Bool)
    (hD : ∀ z, z ∈ D ↔ axisSignPoint sx sy z ∈ D) :
    (extendedColoringLaw D).map (axisSignColoring sx sy) = extendedColoringLaw D := by
  rw [extendedColoringLaw, PMF.map_comp]
  have he : axisSignColoring sx sy ∘ extendedProperColoring D =
      extendedProperColoring D ∘ axisSignFiniteColoringEquiv D sx sy hD := by
    funext c
    exact axisSignColoring_extendedProperColoring D sx sy hD c
  rw [he, ← PMF.map_comp, squareLatticeUniformLaw_map_axisSign D sx sy hD]

end

end SquareIce.RaySpinka.QuadMaxEntropy

namespace SquareIce.RaySpinka.QuadMaxEntropy

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka.QuadReflectedAlternating

noncomputable section

lemma mem_largeDiamond_axisSignPoint_iff (sx sy : Bool) (t j : ℕ) (z : Lattice) :
    z ∈ (sourceLargeDiamond t j).enclosed ↔
      axisSignPoint sx sy z ∈ (sourceLargeDiamond t j).enclosed := by
  change z ∈ diamond (2 * (t + j + 2)) ↔ axisSignPoint sx sy z ∈ diamond _
  rw [mem_diamond_iff_latticeRadius, mem_diamond_iff_latticeRadius]
  cases sx <;> cases sy <;> simp [axisSignPoint, latticeRadius]

lemma extendedColoringProbability_map_axisSign_largeDiamond
    (sx sy : Bool) (t j : ℕ) :
    (extendedColoringProbability (sourceLargeDiamond t j).enclosed).map
      (measurable_axisSignColoring sx sy).aemeasurable =
        extendedColoringProbability (sourceLargeDiamond t j).enclosed := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (axisSignColoring sx sy)
    (extendedColoringLaw (sourceLargeDiamond t j).enclosed).toMeasure = _
  rw [PMF.toMeasure_map _ _ (measurable_axisSignColoring sx sy)]
  exact congrArg PMF.toMeasure (extendedColoringLaw_map_axisSign _ sx sy
    (mem_largeDiamond_axisSignPoint_iff sx sy t j))

/-- Every actual large-diamond full limit is invariant under independent
reflection of either lattice coordinate. -/
theorem measurePreserving_axisSignColoring_largeDiamondLimit
    {μ : ProbabilityMeasure ProperColoring} (sx sy : Bool)
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    MeasurePreserving (axisSignColoring sx sy) (μ : Measure ProperColoring) μ := by
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
    (continuous_axisSignColoring sx sy)
  have hm' : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop
      (𝓝 (μ.map (measurable_axisSignColoring sx sy).aemeasurable)) := by
    apply hm.congr'
    filter_upwards [] with n
    exact extendedColoringProbability_map_axisSign_largeDiamond sx sy 0 n
  refine ⟨measurable_axisSignColoring sx sy, ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hm' hμ)

end

end SquareIce.RaySpinka.QuadMaxEntropy

namespace SquareIce.RaySpinka.QuadMaxEntropy

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka.QuadReflectedAlternating

noncomputable section

/-- Parity of a reflected-cell index as a Boolean reflection marker. -/
def cellSign (i : ℤ) : Bool := decide (i % 2 ≠ 0)

/-- Integer offset turning reflection in cell `i` into an axis reflection. -/
def cellOffset (M i p : ℤ) : ℤ :=
  if i % 2 = 0 then p - i * M else i * M + M - p

/-- A cell and its actual strict-interior conditions for one finite box. -/
def CellGood (M N : ℕ) (i j : ℤ) (p : Vertex (2 * M)) : Prop :=
  (∀ v : RaySpinkaFiniteRectangles.Rectangle (N : ℤ) (N : ℤ),
    ((v : Lattice) + phasePoint p).1 / (M : ℤ) = i ∧
    ((v : Lattice) + phasePoint p).2 / (M : ℤ) = j ∧
    0 < reflectedIndex (M : ℤ) ((v : Lattice) + phasePoint p).1 ∧
    reflectedIndex (M : ℤ) ((v : Lattice) + phasePoint p).1 < (M : ℤ) ∧
    0 < reflectedIndex (M : ℤ) ((v : Lattice) + phasePoint p).2 ∧
    reflectedIndex (M : ℤ) ((v : Lattice) + phasePoint p).2 < (M : ℤ))

/-- There is some reflected cell containing the whole observation box in its
strict interior. -/
def GoodPhase (M N : ℕ) (p : Vertex (2 * M)) : Prop :=
  ∃ i j, CellGood M N i j p

/-- Signed coordinates inside the good reflected cell. -/
def cellCoordinates (M : ℕ) (i j : ℤ) (p : Vertex (2 * M)) (v : Lattice) : Lattice :=
  axisSignPoint (cellSign i) (cellSign j) v +
    (cellOffset (M : ℤ) i (phasePoint p).1,
      cellOffset (M : ℤ) j (phasePoint p).2)

lemma reflectedIndex_eq_cellCoordinate_x {M : ℕ} {i : ℤ}
    (p : Vertex (2 * M)) (v : Lattice)
    (hi : (v + phasePoint p).1 / (M : ℤ) = i) :
    reflectedIndex (M : ℤ) (v + phasePoint p).1 =
      (axisSignPoint (cellSign i) (cellSign i) v).1 +
        cellOffset (M : ℤ) i (phasePoint p).1 := by
  have hrem := Int.emod_add_mul_ediv ((v + phasePoint p).1) (M : ℤ)
  rw [hi] at hrem
  have hdiff : (v + phasePoint p).1 % (M : ℤ) =
      (v + phasePoint p).1 - i * (M : ℤ) := by
    simp only [Prod.fst_add] at hrem ⊢
    linarith
  unfold reflectedIndex cellOffset cellSign axisSignPoint
  rw [hi, hdiff]
  split <;> simp_all <;> ring

lemma reflectedIndex_eq_cellCoordinate_y {M : ℕ} {j : ℤ}
    (p : Vertex (2 * M)) (v : Lattice)
    (hj : (v + phasePoint p).2 / (M : ℤ) = j) :
    reflectedIndex (M : ℤ) (v + phasePoint p).2 =
      (axisSignPoint (cellSign j) (cellSign j) v).2 +
        cellOffset (M : ℤ) j (phasePoint p).2 := by
  have hrem := Int.emod_add_mul_ediv ((v + phasePoint p).2) (M : ℤ)
  rw [hj] at hrem
  have hdiff : (v + phasePoint p).2 % (M : ℤ) =
      (v + phasePoint p).2 - j * (M : ℤ) := by
    simp only [Prod.snd_add] at hrem ⊢
    linarith
  unfold reflectedIndex cellOffset cellSign axisSignPoint
  rw [hj, hdiff]
  split <;> simp_all <;> ring

/-- Strict-cell coordinates are exactly a signed translate of the observed
vertex, with the same proof of cell membership. -/
theorem cellCoordinates_eq (M N : ℕ) (i j : ℤ) (p : Vertex (2 * M))
    (v : RaySpinkaFiniteRectangles.Rectangle (N : ℤ) (N : ℤ))
    (hg : CellGood M N i j p) :
    cellCoordinates M i j p v.1 =
      (reflectedIndex (M : ℤ) ((v : Lattice) + phasePoint p).1,
        reflectedIndex (M : ℤ) ((v : Lattice) + phasePoint p).2) := by
  obtain ⟨hi, hj, -, -, -, -⟩ := hg v
  apply Prod.ext
  · change _ = reflectedIndex (M : ℤ) ((v : Lattice) + phasePoint p).1
    rw [reflectedIndex_eq_cellCoordinate_x p v.1 hi]
    rfl
  · change _ = reflectedIndex (M : ℤ) ((v : Lattice) + phasePoint p).2
    rw [reflectedIndex_eq_cellCoordinate_y p v.1 hj]
    rfl

end

end SquareIce.RaySpinka.QuadMaxEntropy

namespace SquareIce.RaySpinka.QuadMaxEntropy

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka.QuadReflectedAlternating

noncomputable section

/-- The natural number represented by a cell offset. -/
def cellOffsetNat (M N : ℕ) (i : Fin 2) (a : Fin (M - N - 1)) : ℕ :=
  i.val * M + 1 + a.val

lemma cellOffsetNat_lt_two_mul (M N : ℕ) (hM : N + 2 ≤ M)
    (i : Fin 2) (a : Fin (M - N - 1)) :
    cellOffsetNat M N i a < 2 * M := by
  have ha : a.val < M - N - 1 := a.isLt
  have ha' : a.val + N + 2 ≤ M := by omega
  have hi : i.val < 2 := i.isLt
  have hiM : i.val * M ≤ M := by
    simpa using Nat.mul_le_mul_right M (by omega : i.val ≤ 1)
  dsimp [cellOffsetNat]
  omega

/-- The phase coordinate with the same natural value as `cellOffsetNat`. -/
def cellPhase (M N : ℕ) (i : Fin 2) (a : Fin (M - N - 1)) : ZMod (2 * M) :=
  (cellOffsetNat M N i a : ℕ)

lemma cellPhase_val (M N : ℕ) (hM : N + 2 ≤ M)
    (i : Fin 2) (a : Fin (M - N - 1)) :
    (cellPhase M N i a).val = cellOffsetNat M N i a := by
  exact ZMod.val_natCast_of_lt (cellOffsetNat_lt_two_mul M N hM i a)

lemma cellOffsetNat_div (M N : ℕ) (hM : N + 2 ≤ M)
    (i : Fin 2) (a : Fin (M - N - 1)) :
    cellOffsetNat M N i a / M = i.val := by
  have ha : a.val < M - N - 1 := a.isLt
  have haM : 1 + a.val < M := by omega
  dsimp [cellOffsetNat]
  rw [show i.val * M + 1 + a.val = 1 + a.val + M * i.val by ac_rfl,
    Nat.add_mul_div_left _ _ (by omega : 0 < M), Nat.div_eq_of_lt haM, Nat.zero_add]

lemma cellOffsetNat_good (M N : ℕ) (hM : N + 2 ≤ M)
    (i : Fin 2) (a : Fin (M - N - 1)) {x : ℤ} (hx₀ : 0 ≤ x)
    (hxN : x ≤ (N : ℤ)) :
    (x + (cellOffsetNat M N i a : ℤ)) / (M : ℤ) = (i.val : ℤ) ∧
      0 < reflectedIndex (M : ℤ) (x + (cellOffsetNat M N i a : ℤ)) ∧
      reflectedIndex (M : ℤ) (x + (cellOffsetNat M N i a : ℤ)) < (M : ℤ) := by
  have ha : a.val < M - N - 1 := a.isLt
  have hMZ : 0 < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
  have ha₀ : 0 < 1 + (a.val : ℤ) + x := by positivity
  have heq : x = (x.toNat : ℤ) := by exact_mod_cast (Int.toNat_of_nonneg hx₀).symm
  have hx' : x.toNat ≤ N := by exact_mod_cast (heq ▸ hxN)
  have ha₁ : 1 + (a.val : ℤ) + x < (M : ℤ) := by
    rw [heq]
    exact_mod_cast (show 1 + a.val + x.toNat < M by omega)
  let r : ℤ := 1 + (a.val : ℤ) + x
  have heq : x + (cellOffsetNat M N i a : ℤ) = r + (M : ℤ) * (i.val : ℤ) := by
    dsimp [r, cellOffsetNat]
    ring
  have hr₀ : 0 ≤ r := ha₀.le
  have hr₁ : r < (M : ℤ) := ha₁
  have hdiv := (Int.ediv_emod_unique hMZ).2 ⟨heq.symm, hr₀, hr₁⟩
  refine ⟨hdiv.1, ?_, ?_⟩
  · unfold reflectedIndex
    rw [hdiv.1, hdiv.2]
    dsimp [r]
    split <;> omega
  · unfold reflectedIndex
    rw [hdiv.1, hdiv.2]
    dsimp [r]
    split <;> omega

/-- The four cells with their offset parameters, considered as phases. -/
def goodPhaseCandidate (M N : ℕ) :
    (Fin 2 × Fin 2) × (Fin (M - N - 1) × Fin (M - N - 1)) → Vertex (2 * M) :=
  fun q => (cellPhase M N q.1.1 q.2.1, cellPhase M N q.1.2 q.2.2)

lemma goodPhaseCandidate_phasePoint_x (M N : ℕ) (hM : N + 2 ≤ M)
    (i j : Fin 2) (a b : Fin (M - N - 1)) :
    (phasePoint (goodPhaseCandidate M N ((i, j), (a, b)))).1 =
      (cellOffsetNat M N i a : ℤ) := by
  simp [phasePoint, goodPhaseCandidate, cellPhase_val M N hM]

lemma goodPhaseCandidate_phasePoint_y (M N : ℕ) (hM : N + 2 ≤ M)
    (i j : Fin 2) (a b : Fin (M - N - 1)) :
    (phasePoint (goodPhaseCandidate M N ((i, j), (a, b)))).2 =
      (cellOffsetNat M N j b : ℤ) := by
  simp [phasePoint, goodPhaseCandidate, cellPhase_val M N hM]

lemma goodPhaseCandidate_cellGood (M N : ℕ) (hM : N + 2 ≤ M)
    (i j : Fin 2) (a b : Fin (M - N - 1)) :
    CellGood M N (i.val : ℤ) (j.val : ℤ)
      (goodPhaseCandidate M N ((i, j), (a, b))) := by
  intro v
  have hv := v.2
  simp only [RaySpinkaFiniteRectangles.Rectangle, Set.mem_Icc, Prod.le_def] at hv
  have hx₀ : 0 ≤ (v : Lattice).1 := hv.1.1
  have hy₀ : 0 ≤ (v : Lattice).2 := hv.1.2
  have hxN : (v : Lattice).1 ≤ (N : ℤ) := hv.2.1
  have hyN : (v : Lattice).2 ≤ (N : ℤ) := hv.2.2
  rw [Prod.fst_add, Prod.snd_add, goodPhaseCandidate_phasePoint_x M N hM,
    goodPhaseCandidate_phasePoint_y M N hM]
  exact ⟨cellOffsetNat_good M N hM i a hx₀ hxN |>.1,
    cellOffsetNat_good M N hM j b hy₀ hyN |>.1,
    cellOffsetNat_good M N hM i a hx₀ hxN |>.2.1,
    cellOffsetNat_good M N hM i a hx₀ hxN |>.2.2,
    cellOffsetNat_good M N hM j b hy₀ hyN |>.2.1,
    cellOffsetNat_good M N hM j b hy₀ hyN |>.2.2⟩

lemma goodPhaseCandidate_good (M N : ℕ) (hM : N + 2 ≤ M)
    (i j : Fin 2) (a b : Fin (M - N - 1)) :
    GoodPhase M N (goodPhaseCandidate M N ((i, j), (a, b))) :=
  ⟨(i.val : ℤ), (j.val : ℤ), goodPhaseCandidate_cellGood M N hM i j a b⟩

/-- The finite phase set with a whole observation box in one strict cell. -/
noncomputable def goodPhaseFinset (M N : ℕ) (hM : N + 2 ≤ M) :
    Finset (Vertex (2 * M)) := by
  let _ : NeZero (2 * M) := ⟨by omega⟩
  classical
  exact Finset.univ.filter (GoodPhase M N)

/-- A lower bound on the number of good phases, before dividing by the total
number of phases. -/
theorem card_goodPhase_ge (M N : ℕ) (hM : N + 2 ≤ M) :
    4 * (M - N - 1) ^ 2 ≤ (goodPhaseFinset M N hM).card := by
  classical
  let _ : NeZero (2 * M) := ⟨by omega⟩
  let C := (Fin 2 × Fin 2) × (Fin (M - N - 1) × Fin (M - N - 1))
  let f : C → Vertex (2 * M) := goodPhaseCandidate M N
  have hf : Function.Injective f := by
    intro q r hqr
    have hx := congrArg (fun p : Vertex (2 * M) => p.1.val) hqr
    have hy := congrArg (fun p : Vertex (2 * M) => p.2.val) hqr
    simp only [goodPhaseCandidate, f, cellPhase_val M N hM] at hx hy
    have hix : q.1.1.val = r.1.1.val := by
      rw [← cellOffsetNat_div M N hM q.1.1 q.2.1,
        ← cellOffsetNat_div M N hM r.1.1 r.2.1, hx]
    have hjy : q.1.2.val = r.1.2.val := by
      rw [← cellOffsetNat_div M N hM q.1.2 q.2.2,
        ← cellOffsetNat_div M N hM r.1.2 r.2.2, hy]
    apply Prod.ext
    · apply Prod.ext
      · exact Fin.ext hix
      · exact Fin.ext hjy
    · apply Prod.ext
      · apply Fin.ext
        dsimp [cellOffsetNat] at hx
        rw [hix] at hx
        omega
      · apply Fin.ext
        dsimp [cellOffsetNat] at hy
        rw [hjy] at hy
        omega
  have hc := Fintype.card_le_of_injective f hf
  have hsub : (Finset.univ.image f) ⊆ Finset.univ.filter (GoodPhase M N) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, goodPhaseCandidate_good M N hM
      q.1.1 q.1.2 q.2.1 q.2.2⟩
  change (goodPhaseFinset M N hM).card ≥ 4 * (M - N - 1) ^ 2
  unfold goodPhaseFinset
  calc
    4 * (M - N - 1) ^ 2 = Fintype.card C := by
      simp [C, Fintype.card_prod, pow_two, Nat.mul_assoc, Nat.mul_comm]
    _ = (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
    _ ≤ _ := Finset.card_le_card hsub

end

end SquareIce.RaySpinka.QuadMaxEntropy

namespace SquareIce.RaySpinka.QuadMaxEntropy

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka.QuadReflectedAlternating

noncomputable section

/-- Axis reflection as an embedding of lattice coordinates. -/
def axisSignPointEmbedding (sx sy : Bool) : Lattice ↪ Lattice where
  toFun := axisSignPoint sx sy
  inj' z w h := by
    have hi := congrArg (axisSignPoint sx sy) h
    simpa only [axisSignPoint_involutive] using hi

/-- The signed image of the positive finite observation square. -/
def signedBox (N : ℕ) (sx sy : Bool) : Finset Lattice :=
  (positiveSquare N).map (axisSignPointEmbedding sx sy)

/-- The exact reindexing equivalence for the signed observation square. -/
def signedBoxEquiv (N : ℕ) (sx sy : Bool) :
    positiveSquare N ≃ ↥(signedBox N sx sy) :=
  Finset.equivMap (axisSignPointEmbedding sx sy) (positiveSquare N)

/-- Translation from the signed observation cell back to its alternating
source square. -/
def cellTranslate (M : ℕ) (i j : ℤ) (p : Vertex (2 * M)) : Lattice :=
  (cellOffset (M : ℤ) i (phasePoint p).1,
    cellOffset (M : ℤ) j (phasePoint p).2)

/-- The four-source observation on the signed box induced by a good cell. -/
def quadSignedObservation (M N : ℕ) (hM : 0 < M) (i j : ℤ) (p : Vertex (2 * M))
    (f : QuadSources M) : signedBox N (cellSign i) (cellSign j) → ZMod 3 :=
  fun u => (quadReflectedColoring M hM f).1
    (axisSignPoint (cellSign i) (cellSign j) u.1 + phasePoint p)

/-- The translated alternating-source observation on the same signed box. -/
def sourceSignedObservation (M N : ℕ) (i j : ℤ) (p : Vertex (2 * M))
    (c : AlternatingSource M) :
    signedBox N (cellSign i) (cellSign j) → ZMod 3 :=
  fun u => (nativeColorTranslate (cellTranslate M i j p)
    (extendedProperColoring (positiveSquare M) c)).1 u.1

lemma mem_cellCoordinates_positiveSquare (M N : ℕ)
    (i j : ℤ) (p : Vertex (2 * M)) (hg : CellGood M N i j p)
    (v : positiveSquare N) :
    cellCoordinates M i j p v.1 ∈ positiveSquare M := by
  change cellCoordinates M i j p (positiveSquareBoxEquiv N v).1 ∈ positiveSquare M
  rw [cellCoordinates_eq M N i j p (positiveSquareBoxEquiv N v) hg]
  have hv := hg (positiveSquareBoxEquiv N v)
  exact mem_positiveSquare.mpr
    ⟨⟨hv.2.2.1.le, hv.2.2.2.1.le⟩, hv.2.2.2.2.1.le, hv.2.2.2.2.2.le⟩

/-- On a strict cell, the four-source observation is exactly the selected
source transported to the signed box. -/
theorem quadSignedObservation_eq_source (M N : ℕ) (hM : 0 < M)
    (i j : ℤ) (p : Vertex (2 * M)) (hg : CellGood M N i j p)
    (f : QuadSources M) :
    quadSignedObservation M N hM i j p f =
      sourceSignedObservation M N i j p (f (quadCellAt i j)) := by
  funext u
  let w := (signedBoxEquiv N (cellSign i) (cellSign j)).symm u
  have hu : (signedBoxEquiv N (cellSign i) (cellSign j)) w = u :=
    (signedBoxEquiv N (cellSign i) (cellSign j)).apply_symm_apply u
  have hus : (u : Lattice) = axisSignPoint (cellSign i) (cellSign j) w.1 := by
    rw [← hu]
    rfl
  have hwgood := hg (positiveSquareBoxEquiv N w)
  have hw : (positiveSquareBoxEquiv N w : Lattice) = w.1 := rfl
  rw [hw] at hwgood
  have hcoords := cellCoordinates_eq M N i j p (positiveSquareBoxEquiv N w) hg
  rw [hw] at hcoords
  change (quadReflectedColoring M hM f).1
    (axisSignPoint (cellSign i) (cellSign j) u.1 + phasePoint p) =
      (nativeColorTranslate (cellTranslate M i j p)
        (extendedProperColoring (positiveSquare M)
          (f (quadCellAt i j)))).1 u.1
  rw [hus]
  simp only [axisSignPoint_involutive]
  rw [quadReflectedColoring_apply_of_interior M hM f _ hwgood.2.2.1
    hwgood.2.2.2.1 hwgood.2.2.2.2.1 hwgood.2.2.2.2.2]
  simp only [hwgood.1, hwgood.2.1]
  change _ = extendColor (positiveSquare M) (f (quadCellAt i j))
    (axisSignPoint (cellSign i) (cellSign j) w.1 + cellTranslate M i j p)
  have harg : axisSignPoint (cellSign i) (cellSign j) w.1 + cellTranslate M i j p =
      cellCoordinates M i j p w.1 := rfl
  rw [harg]
  simp only [extendColor, dif_pos (mem_cellCoordinates_positiveSquare M N i j p hg w)]
  apply congrArg (f (quadCellAt i j)).1
  apply Subtype.ext
  exact hcoords.symm

end

end SquareIce.RaySpinka.QuadMaxEntropy

namespace SquareIce.RaySpinka.QuadMaxEntropy

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka.QuadReflectedAlternating

noncomputable section

local instance alternatingSourceMeasurableSpace (M : ℕ) :
    MeasurableSpace (AlternatingSource M) := ⊤

local instance alternatingSourceMeasurableSingletonClass (M : ℕ) :
    MeasurableSingletonClass (AlternatingSource M) := inferInstance

local instance alternatingSourceNonempty (M : ℕ) : Nonempty (AlternatingSource M) :=
  squareLatticeColoringNonempty (positiveSquare M) (by decide : (0 : ZMod 3) ≠ 1)

/-- The normalized uniform law on one exact alternating source. -/
noncomputable def alternatingSourceProbability (M : ℕ) :
    ProbabilityMeasure (AlternatingSource M) := by
  let _ := squareLatticeColoringNonempty (positiveSquare M) (by decide : (0 : ZMod 3) ≠ 1)
  exact ⟨(PMF.uniformOfFintype (AlternatingSource M)).toMeasure, inferInstance⟩

lemma alternatingSourceProbability_toMeasure (M : ℕ) :
    (alternatingSourceProbability M : Measure (AlternatingSource M)) =
      (PMF.uniformOfFintype (AlternatingSource M)).toMeasure := rfl

/-- One alternating source observed on its signed finite box. -/
noncomputable def sourceSignedProbability (M N : ℕ) (i j : ℤ) (p : Vertex (2 * M)) :
    ProbabilityMeasure (signedBox N (cellSign i) (cellSign j) → ZMod 3) :=
  (alternatingSourceProbability M).map (measurable_of_finite
    (sourceSignedObservation M N i j p)).aemeasurable

lemma sourceSignedProbability_toMeasure (M N : ℕ) (i j : ℤ) (p : Vertex (2 * M)) :
    (sourceSignedProbability M N i j p : Measure
      (signedBox N (cellSign i) (cellSign j) → ZMod 3)) =
      Measure.map (sourceSignedObservation M N i j p)
        (alternatingSourceProbability M : Measure (AlternatingSource M)) := rfl

/-- The exact finite local-mixing field for the selected cell. -/
noncomputable def cellFieldLaw (M : ℕ) (i j : ℤ) (p : Vertex (2 * M)) :
    M7.FieldLaw Lattice (ZMod 3) :=
  finiteFieldLaw (translateDomain (cellTranslate M i j p) (positiveSquare M))
    (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1)
      (cellTranslate M i j p))

lemma cellFieldLaw_mem (M : ℕ) (i j : ℤ) (p : Vertex (2 * M)) :
    cellFieldLaw M i j p ∈ raySpinkaFiniteFamily := by
  refine ⟨translateDomain (cellTranslate M i j p) (positiveSquare M), _, _,
    translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1)
      (cellTranslate M i j p), FiniteGeometry.finiteSimplyConnected_translateDomain
        (cellTranslate M i j p) _ (finiteSimplyConnected_positiveSquare M), rfl⟩

lemma signedBox_subset_cellDomain (M N : ℕ) (i j : ℤ) (p : Vertex (2 * M))
    (hg : CellGood M N i j p) :
    (signedBox N (cellSign i) (cellSign j) : Set Lattice) ⊆
      (cellFieldLaw M i j p).domain := by
  intro u hu
  change u ∈ translateDomain (cellTranslate M i j p) (positiveSquare M)
  rw [mem_translateDomain]
  let w := (signedBoxEquiv N (cellSign i) (cellSign j)).symm
    ⟨u, hu⟩
  have hw : (signedBoxEquiv N (cellSign i) (cellSign j)) w = ⟨u, hu⟩ :=
    (signedBoxEquiv N (cellSign i) (cellSign j)).apply_symm_apply ⟨u, hu⟩
  have hus : u = axisSignPoint (cellSign i) (cellSign j) w.1 :=
    congrArg Subtype.val hw.symm
  rw [hus]
  change cellCoordinates M i j p w.1 ∈ positiveSquare M
  exact mem_cellCoordinates_positiveSquare M N i j p hg w

/-- The one-source signed marginal is exactly the ambient marginal of the
literal finite local-mixing field. -/
theorem sourceSignedProbability_eq_cellAmbientMarginal (M N : ℕ)
    (i j : ℤ) (p : Vertex (2 * M)) :
    sourceSignedProbability M N i j p =
      M7.FieldLaw.ambientMarginal
        ((extendedAlternatingColoringProbability
          (translateDomain (cellTranslate M i j p) (positiveSquare M))
          (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1)
            (cellTranslate M i j p))).map measurable_subtype_coe.aemeasurable)
        (signedBox N (cellSign i) (cellSign j)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [sourceSignedProbability_toMeasure]
  unfold M7.FieldLaw.ambientMarginal
  change Measure.map (sourceSignedObservation M N i j p)
    (alternatingSourceProbability M : Measure (AlternatingSource M)) =
      Measure.map (signedBox N (cellSign i) (cellSign j)).restrict
        (Measure.map (Subtype.val : ProperColoring → Lattice → ZMod 3)
          ((extendedAlternatingColoringProbability
            (translateDomain (cellTranslate M i j p) (positiveSquare M))
            (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1)
              (cellTranslate M i j p)) : Measure ProperColoring)))
  have hcov := extendedColoringProbability_map_nativeColorTranslate
    (cellTranslate M i j p) (positiveSquare M)
  have hcov' : Measure.map (nativeColorTranslate (cellTranslate M i j p))
      (extendedColoringLaw (positiveSquare M)).toMeasure =
        (extendedAlternatingColoringProbability
          (translateDomain (cellTranslate M i j p) (positiveSquare M))
          (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1)
            (cellTranslate M i j p)) : Measure ProperColoring) := by
    exact congrArg ProbabilityMeasure.toMeasure hcov
  rw [← hcov', alternatingSourceProbability_toMeasure]
  unfold extendedColoringLaw squareLatticeUniformLaw
  rw [PMF.toMeasure_map _ _ (measurable_of_finite _)]
  rw [PMF.toMeasure_map _ _ (measurable_nativeColorTranslate _)]
  rw [PMF.toMeasure_map _ _ (measurable_subtype_coe)]
  rw [PMF.toMeasure_map _ _ (signedBox N (cellSign i) (cellSign j)).measurable_restrict]
  simp only [PMF.map_comp]
  rfl

end

end SquareIce.RaySpinka.QuadMaxEntropy
