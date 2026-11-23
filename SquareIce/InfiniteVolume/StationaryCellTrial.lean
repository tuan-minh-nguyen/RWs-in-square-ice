import SquareIce.Analysis.CellResponse
import SquareIce.InfiniteVolume.PhaseAugmented

/-!
# Measurable finite-cell observables and the independent grid offset

Finite-range cell data is used deliberately: a bounded finite-radius cutoff
has this form, while the unanchored full height does not.  Measurability of the
minimizer is proved, not postulated.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

structure FiniteRangeMap (α β : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] where
  toFun : α → β
  measurable_toFun : Measurable toFun
  finite_range : (Set.range toFun).Finite

namespace FiniteRangeMap

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass β] [MeasurableSpace γ]

lemma measurable_comp (F : FiniteRangeMap α β) (g : β → γ) :
    Measurable (fun a => g (F.toFun a)) := by
  letI := F.finite_range.fintype
  have hg : Measurable (fun b : Set.range F.toFun => g b.1) :=
    measurable_of_finite _
  exact hg.comp F.measurable_toFun.rangeFactorization

lemma bound_comp (F : FiniteRangeMap α β) [NormedAddCommGroup γ] (g : β → γ) :
    ∃ C : ℝ, ∀ a, ‖g (F.toFun a)‖ ≤ C := by
  letI := F.finite_range.fintype
  obtain ⟨C, hC⟩ := Finite.exists_le (fun b : Set.range F.toFun => ‖g b.1‖)
  exact ⟨C, fun a => hC ⟨F.toFun a, ⟨a, rfl⟩⟩⟩

lemma memLp_comp (F : FiniteRangeMap α β) [NormedAddCommGroup γ]
    [OpensMeasurableSpace γ] [SecondCountableTopology γ]
    {μ : Measure α} [IsFiniteMeasure μ] (p : ℝ≥0∞) (g : β → γ) :
    MemLp (fun a => g (F.toFun a)) p μ := by
  obtain ⟨C, hC⟩ := F.bound_comp g
  exact MemLp.of_bound (F.measurable_comp g).aestronglyMeasurable C
    (ae_of_all _ hC)

lemma integrable_comp (F : FiniteRangeMap α β) [NormedAddCommGroup γ]
    [OpensMeasurableSpace γ] [SecondCountableTopology γ]
    {μ : Measure α} [IsFiniteMeasure μ] (g : β → γ) :
    Integrable (fun a => g (F.toFun a)) μ := by
  obtain ⟨C, hC⟩ := F.bound_comp g
  exact Integrable.of_bound (F.measurable_comp g).aestronglyMeasurable C
    (ae_of_all _ hC)

def toLp (F : FiniteRangeMap α β) [NormedAddCommGroup γ]
    [OpensMeasurableSpace γ] [SecondCountableTopology γ]
    {μ : Measure α} [IsFiniteMeasure μ] (p : ℝ≥0∞) (g : β → γ) :
    Lp γ p μ := (F.memLp_comp (μ := μ) p g).toLp _

lemma coeFn_toLp (F : FiniteRangeMap α β) [NormedAddCommGroup γ]
    [OpensMeasurableSpace γ] [SecondCountableTopology γ]
    {μ : Measure α} [IsFiniteMeasure μ] (p : ℝ≥0∞) (g : β → γ) :
    F.toLp (μ := μ) p g =ᵐ[μ] fun a => g (F.toFun a) :=
  MemLp.coeFn_toLp _

end FiniteRangeMap

abbrev GridOffset (U : Rect) := ZMod U.m × ZMod U.n

local instance cellTrialNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance cellTrialNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

/-- `Rect.EdgeField` has a project-specific norm, so its Borel measurable
space is declared locally rather than relying on the underlying Pi synonym. -/
local instance edgeFieldMeasurableSpace (U : Rect) : MeasurableSpace (Rect.EdgeField U) :=
  borel _
local instance edgeFieldBorelSpace (U : Rect) : BorelSpace (Rect.EdgeField U) := ⟨rfl⟩

noncomputable def offsetLaw (U : Rect) : Measure (GridOffset U) :=
  (PMF.uniformOfFintype (GridOffset U)).toMeasure

local instance offsetLaw_isProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

noncomputable abbrev jointLaw (D : StationaryModel) (U : Rect) :
    Measure (Environment × GridOffset U) := D.π.prod (offsetLaw U)

def offsetCast (U : Rect) (z : Lattice) : GridOffset U := (z.1, z.2)

def jointTranslate (U : Rect) (z : Lattice) :
    Environment × GridOffset U → Environment × GridOffset U
  | (ω, θ) => (translate z ω, θ - offsetCast U z)

@[simp] lemma jointTranslate_zero (U : Rect) (x : Environment × GridOffset U) :
    jointTranslate U 0 x = x := by
  rcases x with ⟨ω, θ⟩
  simp [jointTranslate, offsetCast]

lemma jointTranslate_add (U : Rect) (z w : Lattice) (x : Environment × GridOffset U) :
    jointTranslate U (z + w) x = jointTranslate U z (jointTranslate U w x) := by
  rcases x with ⟨ω, θ⟩
  simp [jointTranslate, offsetCast, translate_translate, sub_eq_add_neg,
    add_comm, add_left_comm, add_assoc]

lemma map_offsetLaw_equiv (U : Rect) (e : GridOffset U ≃ GridOffset U) :
    Measure.map e (offsetLaw U) = offsetLaw U := by
  classical
  unfold offsetLaw
  ext s hs
  letI := Fintype.ofFinite s
  letI := Fintype.ofFinite (e ⁻¹' s)
  rw [Measure.map_apply (measurable_of_finite e) hs,
    PMF.toMeasure_uniformOfFintype_apply _ hs,
    PMF.toMeasure_uniformOfFintype_apply _ (hs.preimage (measurable_of_finite e))]
  have he : (e ⁻¹' s : Set (GridOffset U)) ≃ s :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr he]

lemma measurePreserving_offset_sub (U : Rect) (θ : GridOffset U) :
    MeasurePreserving (fun η => η - θ) (offsetLaw U) (offsetLaw U) := by
  refine ⟨measurable_of_finite _, ?_⟩
  exact map_offsetLaw_equiv U (Equiv.subRight θ)

lemma measurePreserving_jointTranslate (D : StationaryModel) (U : Rect) (z : Lattice) :
    MeasurePreserving (jointTranslate U z) (jointLaw D U) (jointLaw D U) := by
  exact (D.stationary z).prod (measurePreserving_offset_sub U (offsetCast U z))

def localPrimalMinimizer (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) : PairSpace (Rect.EdgeField U) :=
  primalMinimizer ν hν (Rect.streamOperator U g) (datumConstant U)
    (Rect.potZero U) (Rect.solZero U) P

def localFlux (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) : Rect.EdgeField U :=
  WithLp.snd (localPrimalMinimizer U ν hν g P)

def localCorrectorFlux (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) : Rect.EdgeField U :=
  correctorFlux ν (Rect.streamOperator U g) (localPrimalMinimizer U ν hν g P)

def localVariation (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) : PairSpace (Rect.EdgeField U) :=
  constantMap (datumConstant U) P - localPrimalMinimizer U ν hν g P

lemma localVariation_mem (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) :
    localVariation U ν hν g P ∈ pairSubspace (Rect.potZero U) (Rect.solZero U) := by
  exact constant_sub_primalMinimizer_mem ν hν (Rect.streamOperator U g)
    (datumConstant U) (Rect.potZero U) (Rect.solZero U) P

def localCorrectionPotential (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) : Rect.dirichlet U :=
  Classical.choose (localVariation_mem U ν hν g P).1

lemma gradient_localCorrectionPotential (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) :
    Rect.dirichletGradient U (localCorrectionPotential U ν hν g P) =
      WithLp.fst (localVariation U ν hν g P) := by
  exact Classical.choose_spec (localVariation_mem U ν hν g P).1

def localPotential (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) : Rect.dirichlet U :=
  -localCorrectionPotential U ν hν g P

lemma gradient_localPotential (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) :
    WithLp.fst (localPrimalMinimizer U ν hν g P) =
      datumConstant U (WithLp.fst P) +
        Rect.dirichletGradient U (localPotential U ν hν g P) := by
  have h := gradient_localCorrectionPotential U ν hν g P
  change WithLp.fst (localPrimalMinimizer U ν hν g P) = _
  rw [localPotential, map_neg, h]
  change _ = datumConstant U (WithLp.fst P) +
    -(WithLp.fst (constantMap (datumConstant U) P - localPrimalMinimizer U ν hν g P))
  change _ = datumConstant U (WithLp.fst P) -
    (datumConstant U (WithLp.fst P) - WithLp.fst (localPrimalMinimizer U ν hν g P))
  abel

theorem localFlux_mean (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) :
    datumMean U (localFlux U ν hν g P) = WithLp.snd P := by
  have h := meanMap_primalMinimizer ν hν (Rect.streamOperator U g)
    (datumConstant U) (datumMean U) (Rect.potZero U) (Rect.solZero U)
    (datum_mean_constant U) (datum_mean_potZero U) (datum_mean_solZero U) P
  exact congrArg (fun x : Datum2 => WithLp.snd x) h

theorem localCorrectorFlux_mean (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) :
    datumMean U (localCorrectorFlux U ν hν g P) =
      WithLp.snd P - WithLp.fst
        (coarseOperator ν hν (Rect.streamOperator U g) (datumConstant U)
          (Rect.potZero U) (Rect.solZero U) P) := by
  exact FiniteCell.Response.Grid.grid_celflux U g ν hν P

noncomputable def localPrimalMinimizerLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    (F : FiniteRangeMap α (Rect.Face U → ℝ)) (p : ℝ≥0∞)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Lp (PairSpace (Rect.EdgeField U)) p μ :=
  F.toLp (μ := μ) p (fun g => localPrimalMinimizer U ν hν g P)

noncomputable def localFluxLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    (F : FiniteRangeMap α (Rect.Face U → ℝ)) (p : ℝ≥0∞)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : Lp (Rect.EdgeField U) p μ :=
  F.toLp (μ := μ) p (fun g => localFlux U ν hν g P)

theorem integral_localFlux_mean {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    (F : FiniteRangeMap α (Rect.Face U → ℝ))
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∫ a, datumMean U (localFlux U ν hν (F.toFun a) P) ∂μ = WithLp.snd P := by
  have heq : (fun a => datumMean U (localFlux U ν hν (F.toFun a) P)) =
      (fun _ : α => WithLp.snd P) := by
    funext a
    exact localFlux_mean U ν hν (F.toFun a) P
  rw [heq, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

theorem integral_localCorrectorFlux_mean {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    (F : FiniteRangeMap α (Rect.Face U → ℝ))
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∫ a, datumMean U (localCorrectorFlux U ν hν (F.toFun a) P) ∂μ =
      WithLp.snd P - ∫ a, WithLp.fst
        (coarseOperator ν hν (Rect.streamOperator U (F.toFun a)) (datumConstant U)
          (Rect.potZero U) (Rect.solZero U) P) ∂μ := by
  have heq : (fun a => datumMean U (localCorrectorFlux U ν hν (F.toFun a) P)) =
      (fun a => WithLp.snd P - WithLp.fst
        (coarseOperator ν hν (Rect.streamOperator U (F.toFun a)) (datumConstant U)
          (Rect.potZero U) (Rect.solZero U) P)) := by
    funext a
    exact localCorrectorFlux_mean U ν hν (F.toFun a) P
  rw [heq]
  have hi := F.integrable_comp (μ := μ) (fun g => WithLp.fst
    (coarseOperator ν hν (Rect.streamOperator U g) (datumConstant U)
      (Rect.potZero U) (Rect.solZero U) P))
  rw [integral_sub (integrable_const _) hi, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]

#print axioms FiniteRangeMap.measurable_comp
#print axioms FiniteRangeMap.memLp_comp
#print axioms measurePreserving_jointTranslate
#print axioms gradient_localPotential
#print axioms localFlux_mean
#print axioms localCorrectorFlux_mean
#print axioms integral_localFlux_mean
#print axioms integral_localCorrectorFlux_mean

end
end SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance cellTrialPeriodicNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance cellTrialPeriodicNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance periodicOffsetLaw_isProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

namespace FiniteRangeMap

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
  [MeasurableSpace δ] [MeasurableSingletonClass δ]

/-- Precompose finite-range data with a measurable map. -/
def comp (F : FiniteRangeMap α β) (f : γ → α) (hf : Measurable f) :
    FiniteRangeMap γ β where
  toFun := F.toFun ∘ f
  measurable_toFun := F.measurable_toFun.comp hf
  finite_range := F.finite_range.subset (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩)

/-- Apply an arbitrary function to finite-range data.  The output is again
finite-range and measurable; no continuity of the function is needed. -/
def map (F : FiniteRangeMap α β) (g : β → γ) : FiniteRangeMap α γ where
  toFun := fun a => g (F.toFun a)
  measurable_toFun := F.measurable_comp g
  finite_range := by
    change (Set.range (g ∘ F.toFun)).Finite
    rw [Set.range_comp]
    exact F.finite_range.image g

/-- Add a finite discrete coordinate to finite-range data. -/
def prodRight [Finite δ] (F : FiniteRangeMap α β) :
    FiniteRangeMap (α × δ) (β × δ) where
  toFun := fun a => (F.toFun a.1, a.2)
  measurable_toFun := (F.measurable_toFun.comp measurable_fst).prodMk measurable_snd
  finite_range := (F.finite_range.prod Set.finite_univ).subset (by
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨a.1, rfl⟩, Set.mem_univ a.2⟩)

end FiniteRangeMap

/-- A bounded finite-range face field with exact environment translation
covariance.  This is the input supplied by a bounded stationary cutoff; it is
not the unanchored full height. -/
structure FiniteRangeFaceField where
  data : FiniteRangeMap Environment (Lattice → ℝ)
  covariant : ∀ z ω x, data.toFun (translate z ω) x = data.toFun ω (x + z)

/-- The local coordinate in `0, …, N-1`, computed entirely in `ZMod N` so
that translation identities do not depend on representatives. -/
def localCoordinate {N : ℕ} [NeZero N] (θ : ZMod N) (x : ℤ) : ℕ :=
  ((x : ZMod N) - θ).val

lemma localCoordinate_lt {N : ℕ} [NeZero N] (θ : ZMod N) (x : ℤ) :
    localCoordinate θ x < N := ZMod.val_lt _

lemma localCoordinate_translate {N : ℕ} [NeZero N]
    (θ : ZMod N) (x z : ℤ) :
    localCoordinate (θ - (z : ZMod N)) (x - z) = localCoordinate θ x := by
  unfold localCoordinate
  congr 1
  simp only [Int.cast_sub]
  abel

def localFaceCoordinate {N : ℕ} [NeZero N] (θ : ZMod N) (x : ℤ) : Fin N :=
  ⟨localCoordinate θ x, localCoordinate_lt θ x⟩

def localVertexCoordinate {N : ℕ} [NeZero N] (θ : ZMod N) (x : ℤ) : Fin (N + 1) :=
  ⟨localCoordinate θ x, Nat.lt_succ_of_lt (localCoordinate_lt θ x)⟩

/-- The local vertex containing a global lattice point. -/
def gridVertex (U : Rect) (θ : GridOffset U) (x : Lattice) : Rect.Vertex U :=
  (localVertexCoordinate θ.1 x.1, localVertexCoordinate θ.2 x.2)

/-- The southwest anchor of the cell containing `x`. -/
def cellAnchor (U : Rect) (θ : GridOffset U) (x : Lattice) : Lattice :=
  (x.1 - (localCoordinate θ.1 x.1 : ℤ),
    x.2 - (localCoordinate θ.2 x.2 : ℤ))

lemma gridVertex_translate (U : Rect) (θ : GridOffset U) (x z : Lattice) :
    gridVertex U (θ - offsetCast U z) (x - z) = gridVertex U θ x := by
  apply Prod.ext <;> apply Fin.ext <;> simp [gridVertex, localVertexCoordinate,
    offsetCast, localCoordinate_translate]

lemma cellAnchor_translate (U : Rect) (θ : GridOffset U) (x z : Lattice) :
    cellAnchor U (θ - offsetCast U z) (x - z) + z = cellAnchor U θ x := by
  apply Prod.ext <;>
    simp [cellAnchor, offsetCast, localCoordinate_translate] <;> abel

lemma cellAnchor_add_gridVertex (U : Rect) (θ : GridOffset U) (x : Lattice) :
    cellAnchor U θ x +
      (((gridVertex U θ x).1.val : ℤ), ((gridVertex U θ x).2.val : ℤ)) = x := by
  apply Prod.ext <;> simp [cellAnchor, gridVertex, localVertexCoordinate]

/-- Restrict a global face field to the cell containing `x`. -/
def cellFaceData (U : Rect) (θ : GridOffset U) (x : Lattice)
    (H : Lattice → ℝ) : Rect.Face U → ℝ := fun f =>
  H (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ)))

/-- A scalar-form local field at `a` on the environment/offset space. -/
def fieldCellFaceData (G : FiniteRangeFaceField) (U : Rect)
    (a : Environment × GridOffset U) (x : Lattice) : Rect.Face U → ℝ :=
  cellFaceData U a.2 x (G.data.toFun a.1)

/-- The joint finite-range map before specializing to local cell data. -/
def fieldOffsetMap (G : FiniteRangeFaceField) (U : Rect) :
    FiniteRangeMap (Environment × GridOffset U) ((Lattice → ℝ) × GridOffset U) :=
  G.data.prodRight

/-- Exact finite-range local cell data at every lattice cell. -/
def fieldCellDataMap (G : FiniteRangeFaceField) (U : Rect) (x : Lattice) :
    FiniteRangeMap (Environment × GridOffset U) (Rect.Face U → ℝ) :=
  (fieldOffsetMap G U).map (fun Hθ => cellFaceData U Hθ.2 x Hθ.1)

lemma fieldCellDataMap_toFun (G : FiniteRangeFaceField) (U : Rect)
    (x : Lattice) (a : Environment × GridOffset U) :
    (fieldCellDataMap G U x).toFun a = fieldCellFaceData G U a x := by
  rcases a with ⟨ω, θ⟩
  rfl

lemma fieldCellFaceData_translate (G : FiniteRangeFaceField) (U : Rect)
    (z x : Lattice) (a : Environment × GridOffset U) :
    fieldCellFaceData G U (jointTranslate U z a) (x - z) =
      fieldCellFaceData G U a x := by
  rcases a with ⟨ω, θ⟩
  funext f
  change G.data.toFun (translate z ω)
      (cellAnchor U (θ - offsetCast U z) (x - z) +
        ((f.1.val : ℤ), (f.2.val : ℤ))) = _
  rw [G.covariant]
  have ha := cellAnchor_translate U θ x z
  rw [add_right_comm, ha]
  rfl

lemma localCorrectionPotential_eq_localPotential (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) :
    localPotential U ν hν g P = -localCorrectionPotential U ν hν g P := rfl

/-- The zero-boundary tiled potential at an arbitrary lattice vertex. -/
def tiledPotentialValue (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  (localPotential U ν hν (fieldCellFaceData G U a x) P).1 (gridVertex U a.2 x)

/-- Its defining restriction formula is exactly evaluation of the minimizing
cell's Dirichlet potential; the cell anchor is the remainder-based anchor. -/
theorem tiledPotentialValue_restriction (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    tiledPotentialValue G U ν hν P a x =
      (localPotential U ν hν (fieldCellFaceData G U a x) P).1
        (gridVertex U a.2 x) := rfl

theorem tiledPotentialValue_translate (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z x : Lattice)
    (a : Environment × GridOffset U) :
    tiledPotentialValue G U ν hν P (jointTranslate U z a) (x - z) =
      tiledPotentialValue G U ν hν P a x := by
  rcases a with ⟨ω, θ⟩
  unfold tiledPotentialValue
  rw [fieldCellFaceData_translate]
  change (localPotential U ν hν (fieldCellFaceData G U (ω, θ) x) P).1
      (gridVertex U (θ - offsetCast U z) (x - z)) = _
  rw [gridVertex_translate]

/-- Zero on every horizontal or vertical grid boundary.  All four geometric
Dirichlet alternatives are retained; the remainder coordinates prove them. -/
theorem tiledPotentialValue_eq_zero_of_boundary (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice)
    (hx : localCoordinate a.2.1 x.1 = 0 ∨ localCoordinate a.2.2 x.2 = 0) :
    tiledPotentialValue G U ν hν P a x = 0 := by
  apply (localPotential U ν hν (fieldCellFaceData G U a x) P).2
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (Or.inr (Or.inl hx))

/-- The complex-valued tiled potential, before its `Lp` inclusion. -/
def tiledPotentialComplex (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) : ℂ :=
  (tiledPotentialValue G U ν hν P a x : ℂ)

/-- Real `Lp` inclusion of the explicit tiled potential. -/
noncomputable def tiledPotentialLp (G : FiniteRangeFaceField) (U : Rect)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ]
    (p : ℝ≥0∞) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    Lp ℝ p μ :=
  (fieldOffsetMap G U).toLp (μ := μ) p (fun Hθ =>
    (localPotential U ν hν (cellFaceData U Hθ.2 x Hθ.1) P).1
      (gridVertex U Hθ.2 x))

lemma coeFn_tiledPotentialLp (G : FiniteRangeFaceField) (U : Rect)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ]
    (p : ℝ≥0∞) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    tiledPotentialLp (μ := μ) G U p ν hν P x =ᵐ[μ] fun a =>
      tiledPotentialValue G U ν hν P a x :=
  (fieldOffsetMap G U).coeFn_toLp (μ := μ) p _

/-- Complex `L²` inclusion on the actual independent environment/offset law. -/
noncomputable def tiledPotentialL2 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    Lp ℂ 2 (jointLaw D U) :=
  (fieldOffsetMap G U).toLp (μ := jointLaw D U) 2 (fun Hθ =>
    (((localPotential U ν hν (cellFaceData U Hθ.2 x Hθ.1) P).1
      (gridVertex U Hθ.2 x) : ℝ) : ℂ))

lemma coeFn_tiledPotentialL2 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    tiledPotentialL2 D G U ν hν P x =ᵐ[jointLaw D U] fun a =>
      tiledPotentialComplex G U ν hν P a x :=
  (fieldOffsetMap G U).coeFn_toLp (μ := jointLaw D U) 2 _

/-- Translation on complex `Lp` over the independent offset law. -/
noncomputable def jointTranslateLp (D : StationaryModel) (U : Rect)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Lattice) :
    Lp ℂ p (jointLaw D U) →ₗᵢ[ℂ] Lp ℂ p (jointLaw D U) :=
  Lp.compMeasurePreservingₗᵢ ℂ (jointTranslate U z)
    (measurePreserving_jointTranslate D U z)

lemma coeFn_jointTranslateLp (D : StationaryModel) (U : Rect)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Lattice) (v : Lp ℂ p (jointLaw D U)) :
    jointTranslateLp D U p z v =ᵐ[jointLaw D U] fun a => v (jointTranslate U z a) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_jointTranslate D U z)

/-- Translation covariance of the actual complex `L²` tiled potential. -/
theorem jointTranslateLp_tiledPotentialL2 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z x : Lattice) :
    jointTranslateLp D U 2 z (tiledPotentialL2 D G U ν hν P x) =
      tiledPotentialL2 D G U ν hν P (x + z) := by
  apply Lp.ext
  filter_upwards [coeFn_jointTranslateLp D U 2 z (tiledPotentialL2 D G U ν hν P x),
    coeFn_tiledPotentialL2 D G U ν hν P (x + z),
    (measurePreserving_jointTranslate D U z).quasiMeasurePreserving.ae
      (coeFn_tiledPotentialL2 D G U ν hν P x)] with a htrans hright hleft
  rw [htrans, hleft, hright]
  have h := tiledPotentialValue_translate G U ν hν P z (x + z) a
  simpa only [tiledPotentialComplex, add_sub_cancel_right] using
    congrArg (fun r : ℝ => (r : ℂ)) h

#print axioms FiniteRangeMap.map
#print axioms localCoordinate_translate
#print axioms cellAnchor_add_gridVertex
#print axioms fieldCellFaceData_translate
#print axioms tiledPotentialValue_translate
#print axioms tiledPotentialValue_eq_zero_of_boundary
#print axioms tiledPotentialLp
#print axioms tiledPotentialL2
#print axioms jointTranslateLp_tiledPotentialL2


end
end SquareIce.InfiniteVolume.StationaryCellTrial
