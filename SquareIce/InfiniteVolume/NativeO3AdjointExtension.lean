import SquareIce.InfiniteVolume.NativeO3VertexExtension
import SquareIce.InfiniteVolume.TiledMinimizerFluxBalance

/-!
# Exact adjoint under the weighted extension

Use the same cells, with their southwest anchors written explicitly.
For each edge the two endpoint indicators in the finite-cell adjoint
select exactly two local vertex copies. Their displacement differs by
one positive lattice step. This avoids a separate boundary condition
on either physical current.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeO3AdjointExtension

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

open SquareIce.InfiniteVolume.NativeO3MaximumMoments

open SquareIce.InfiniteVolume.NativeO3PotentialMoments

noncomputable section

local instance o3NeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance o3NeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance o3OffsetProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

open SquareIce.InfiniteVolume.NativeO3EdgeExtension

open SquareIce.InfiniteVolume.NativeO3VertexExtension

/-- The local face restriction at a specified southwest anchor. -/
def anchoredFaceData (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (a : Ω) (y : Lattice) : Face U → ℝ :=
  fun z => G.toFun a (y+((z.1.val:ℤ),(z.2.val:ℤ)))

/-- A cell whose specified local vertex lies at x belongs to the offset
grid precisely under this residue condition. -/
def incidentVertex (U : Rect) (θ : GridOffset U) (x : Lattice) (v : Vertex U) : Prop :=
  θ = offsetCast U x+FiniteRangeJointField.vertexResidue U v

local instance incidentVertexDecidable (U : Rect) (θ : GridOffset U)
    (x : Lattice) (v : Vertex U) : Decidable (incidentVertex U θ x v) :=
  Classical.propDecidable _

lemma incidentVertex_iff_anchor (U : Rect) (θ : GridOffset U)
    (x : Lattice) (v : Vertex U) :
    incidentVertex U θ x v ↔ offsetCast U (x-localVertexDisplacement U v) = θ := by
  have he : offsetCast U (x-localVertexDisplacement U v) =
      offsetCast U x+FiniteRangeJointField.vertexResidue U v := by
    apply Prod.ext <;>
      simp [offsetCast,localVertexDisplacement,FiniteRangeJointField.vertexResidue,
        Int.cast_sub,sub_eq_add_neg]
  rw [he]
  exact eq_comm

lemma augmentedCellFaceData_eq_anchored_of_incident
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (a : Ω × GridOffset U)
    (x : Lattice) (v : Vertex U) (hv : incidentVertex U a.2 x v) :
    augmentedCellFaceData G U a (x-localVertexDisplacement U v) =
      anchoredFaceData G U a.1 (x-localVertexDisplacement U v) := by
  funext z
  rw [augmentedCellFaceData_apply,cellAnchor_at_incidentVertex U a.2 x v hv] <;> rfl

/-- Equivalent anchor expression for the original weighted vertex extension. -/
theorem augmentedLocalVertexValue_eq_anchored
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → Vertex U → ℝ) (a : Ω × GridOffset U)
    (x : Lattice) :
    augmentedLocalVertexValue G U Φ a x =
      ∑ v : Vertex U, if incidentVertex U a.2 x v then
        vertexWeight U v*Φ (anchoredFaceData G U a.1
          (x-localVertexDisplacement U v)) v else 0 := by
  classical
  unfold augmentedLocalVertexValue
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : incidentVertex U a.2 x v
  · have h := augmentedCellFaceData_eq_anchored_of_incident G U a x v hv
    simp [vertexIncidenceWeight,incidentVertex] at hv
    simp [vertexIncidenceWeight,incidentVertex,hv,h]
  · have hn : ¬ a.2 = offsetCast U x+FiniteRangeJointField.vertexResidue U v := hv
    simp [vertexIncidenceWeight,incidentVertex,hn]

/-- The two oriented edge sums written with the same anchor incidence.
The equivalence with positive physical edge gluing is proved below. -/
def anchoredHorizontalValue (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (a : Ω × GridOffset U)
    (x : Lattice) : ℝ :=
  ∑ e : HEdge U, if incidentVertex U a.2 x (leftEndpoint U (Sum.inl e)) then
    edgeWeight U (Sum.inl e)*Φ (anchoredFaceData G U a.1
      (x-localVertexDisplacement U (leftEndpoint U (Sum.inl e)))) (Sum.inl e)
    else 0

def anchoredVerticalValue (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (a : Ω × GridOffset U)
    (x : Lattice) : ℝ :=
  ∑ e : VEdge U, if incidentVertex U a.2 x (leftEndpoint U (Sum.inr e)) then
    edgeWeight U (Sum.inr e)*Φ (anchoredFaceData G U a.1
      (x-localVertexDisplacement U (leftEndpoint U (Sum.inr e)))) (Sum.inr e)
    else 0

private lemma rightDisplacement_horizontal (U : Rect) (e : HEdge U) :
    localVertexDisplacement U (rightEndpoint U (Sum.inl e)) =
      localVertexDisplacement U (leftEndpoint U (Sum.inl e))+step 0 := by
  apply Prod.ext <;> simp [localVertexDisplacement,rightEndpoint,leftEndpoint,step]

private lemma rightDisplacement_vertical (U : Rect) (e : VEdge U) :
    localVertexDisplacement U (rightEndpoint U (Sum.inr e)) =
      localVertexDisplacement U (leftEndpoint U (Sum.inr e))+step 1 := by
  apply Prod.ext <;> simp [localVertexDisplacement,rightEndpoint,leftEndpoint,step]

/-- The adjoint identity for the anchor-indexed edge sums. This is a
pointwise identity on the infinite lattice; all sums in the proof are finite. -/
theorem augmentedLocalVertexAdjoint_eq_anchoredDivergence
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (a : Ω × GridOffset U)
    (x : Lattice) :
    augmentedLocalVertexValue G U (fun g => cellGradientAdjoint U (Φ g)) a x =
      anchoredHorizontalValue G U Φ a (x-step 0)-anchoredHorizontalValue G U Φ a x+
      (anchoredVerticalValue G U Φ a (x-step 1)-anchoredVerticalValue G U Φ a x) := by
  classical
  let f (v : Vertex U) (e : Edge U) : ℝ :=
    if incidentVertex U a.2 x v then edgeWeight U e*
      Φ (anchoredFaceData G U a.1 (x-localVertexDisplacement U v)) e else 0
  have he (v : Vertex U) :
      (if incidentVertex U a.2 x v then vertexWeight U v*
        cellGradientAdjoint U (Φ (anchoredFaceData G U a.1
          (x-localVertexDisplacement U v))) v else 0) =
        ∑ e : Edge U, ((if rightEndpoint U e=v then f v e else 0)-
          (if leftEndpoint U e=v then f v e else 0)) := by
    by_cases hv : incidentVertex U a.2 x v
    · simp only [hv,if_pos,cellGradientAdjoint,← mul_assoc,
        mul_inv_cancel₀ (vertexWeight_pos U v).ne',one_mul]
      apply Finset.sum_congr rfl
      intro e _
      rw [gradient_eq_endpoints]
      unfold cellVertexIndicator f
      simp only [hv,if_pos]
      split_ifs <;> ring
    · simp [f,hv]
  rw [augmentedLocalVertexValue_eq_anchored]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hs (e : Edge U) :
      (∑ v : Vertex U, ((if rightEndpoint U e=v then f v e else 0)-
        (if leftEndpoint U e=v then f v e else 0))) =
        f (rightEndpoint U e) e-f (leftEndpoint U e) e := by
    rw [Finset.sum_sub_distrib]
    congr 1 <;> simp
  simp_rw [hs]
  rw [Fintype.sum_sum_type]
  have hH (e : HEdge U) :
      f (rightEndpoint U (Sum.inl e)) (Sum.inl e) =
        (if incidentVertex U a.2 (x-step 0) (leftEndpoint U (Sum.inl e)) then
          edgeWeight U (Sum.inl e)*Φ (anchoredFaceData G U a.1
            (x-step 0-localVertexDisplacement U (leftEndpoint U (Sum.inl e)))) (Sum.inl e)
          else 0) := by
    have h := rightDisplacement_horizontal U e
    have heq : x-localVertexDisplacement U (rightEndpoint U (Sum.inl e)) =
        x-step 0-localVertexDisplacement U (leftEndpoint U (Sum.inl e)) := by rw [h]; abel
    unfold f
    simp only [incidentVertex_iff_anchor,heq]
  have hV (e : VEdge U) :
      f (rightEndpoint U (Sum.inr e)) (Sum.inr e) =
        (if incidentVertex U a.2 (x-step 1) (leftEndpoint U (Sum.inr e)) then
          edgeWeight U (Sum.inr e)*Φ (anchoredFaceData G U a.1
            (x-step 1-localVertexDisplacement U (leftEndpoint U (Sum.inr e)))) (Sum.inr e)
          else 0) := by
    have h := rightDisplacement_vertical U e
    have heq : x-localVertexDisplacement U (rightEndpoint U (Sum.inr e)) =
        x-step 1-localVertexDisplacement U (leftEndpoint U (Sum.inr e)) := by rw [h]; abel
    unfold f
    simp only [incidentVertex_iff_anchor,heq]
  simp_rw [hH,hV,Finset.sum_sub_distrib] <;> rfl

private lemma sum_incident_face {N : ℕ} [NeZero N] (t : ZMod N)
    (f : Fin N → ℝ) :
    (∑ i : Fin N, if (i.val:ZMod N)=t then f i else 0) =
      f ⟨t.val,ZMod.val_lt t⟩ := by
  classical
  let i : Fin N := ⟨t.val,ZMod.val_lt t⟩
  have hi : (i.val:ZMod N)=t := ZMod.natCast_zmod_val t
  rw [show (∑ j : Fin N, if (j.val:ZMod N)=t then f j else 0) =
      (if (i.val:ZMod N)=t then f i else 0) by
    apply Fintype.sum_eq_single i
    intro j hj
    have hn : (j.val:ZMod N)≠t := by
      intro h
      apply hj
      apply Fin.ext
      have hh := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt j.isLt] at hh
    simp [hn]]
  simp [hi,i]

private lemma sum_incident_vertex {N : ℕ} [NeZero N] (t : ZMod N)
    (f : Fin (N+1) → ℝ) :
    (∑ j : Fin (N+1), if (j.val:ZMod N)=t then f j else 0) =
      f (⟨t.val,ZMod.val_lt t⟩ : Fin N).castSucc+
      (if t=0 then f (Fin.last N) else 0) := by
  classical
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,ZMod.natCast_self]
  rw [sum_incident_face]
  by_cases ht : t=0 <;> simp [ht,eq_comm]

private lemma incidentVertex_iff_components (U : Rect) (θ : GridOffset U)
    (x : Lattice) (v : Vertex U) :
    incidentVertex U θ x v ↔
      (v.1.val:ZMod U.m)=(x.1:ZMod U.m)-θ.1 ∧
      (v.2.val:ZMod U.n)=(x.2:ZMod U.n)-θ.2 := by
  constructor
  · intro h
    change θ=offsetCast U x+FiniteRangeJointField.vertexResidue U v at h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    change θ.1=(x.1:ZMod U.m)+ -((v.1.val:ℤ):ZMod U.m) at h0
    change θ.2=(x.2:ZMod U.n)+ -((v.2.val:ℤ):ZMod U.n) at h1
    simp only [Int.cast_natCast] at h0 h1
    constructor
    · rw [h0]; abel
    · rw [h1]; abel
  · rintro ⟨h0,h1⟩
    change θ=offsetCast U x+FiniteRangeJointField.vertexResidue U v
    apply Prod.ext
    · change θ.1=(x.1:ZMod U.m)+ -((v.1.val:ℤ):ZMod U.m)
      rw [Int.cast_natCast,h0]; abel
    · change θ.2=(x.2:ZMod U.n)+ -((v.2.val:ℤ):ZMod U.n)
      rw [Int.cast_natCast,h1]; abel

/-- The horizontal anchor sum is precisely the original physical edge
extension, including the predecessor half-weight on a grid line. -/
theorem anchoredHorizontalValue_eq_augmentedLocalEdgeValue
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (a : Ω × GridOffset U)
    (x : Lattice) :
    anchoredHorizontalValue G U Φ a x = augmentedLocalEdgeValue G U Φ 0 a x := by
  classical
  let t : ZMod U.m := (x.1:ZMod U.m)-a.2.1
  let u : ZMod U.n := (x.2:ZMod U.n)-a.2.2
  let i : Fin U.m := ⟨t.val,ZMod.val_lt t⟩
  let j : Fin U.n := ⟨u.val,ZMod.val_lt u⟩
  let B (k : Fin U.m) (l : Fin (U.n+1)) : ℝ :=
    coordWeight U.n l*Φ (anchoredFaceData G U a.1
      (x-((k.val:ℤ),(l.val:ℤ)))) (Sum.inl (k,l))
  have hsum : anchoredHorizontalValue G U Φ a x =
      ∑ k : Fin U.m, if (k.val:ZMod U.m)=t then
        ∑ l : Fin (U.n+1), if (l.val:ZMod U.n)=u then B k l else 0 else 0 := by
    unfold anchoredHorizontalValue
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : (k.val:ZMod U.m)=t
    · simp only [if_pos hk]
      apply Finset.sum_congr rfl
      intro l _
      rw [incidentVertex_iff_components]
      change (if (k.val:ZMod U.m)=t ∧ (l.val:ZMod U.n)=u then B k l else 0)=_
      simp [hk]
    · simp only [if_neg hk]
      apply Finset.sum_eq_zero
      intro l _
      rw [incidentVertex_iff_components]
      change (if (k.val:ZMod U.m)=t ∧ (l.val:ZMod U.n)=u then B k l else 0)=0
      simp [hk]
  rw [hsum,sum_incident_face,sum_incident_vertex]
  change B i j.castSucc+(if u=0 then B i (Fin.last U.n) else 0)=_
  have hmain : x-((i.val:ℤ),(j.val:ℤ))=cellAnchor U a.2 x := rfl
  have hu : u=0 ↔ localCoordinate a.2.2 x.2=0 := by
    change u=0 ↔ u.val=0
    exact ZMod.val_eq_zero.symm
  have hprev (hz : u=0) :
      x-((i.val:ℤ),(U.n:ℤ))=cellAnchor U a.2 (x-step 1) := by
    have hz' := hu.mp hz
    have hj := localCoordinate_sub_one_of_zero a.2.2 x.2 hz'
    have hN : (0:ℕ)<U.n := U.hn
    apply Prod.ext
    · simp [cellAnchor,step,i,t,localCoordinate]
    · change x.2-(U.n:ℤ)=x.2-1-(localCoordinate a.2.2 (x.2-1):ℤ)
      rw [hj]
      omega
  unfold augmentedLocalEdgeValue gluedCellData gluedCellHorizontalData
  change _ = coordWeight U.n (gridHEdge U a.2 x).2*
    Φ (augmentedCellFaceData G U a x) (Sum.inl (gridHEdge U a.2 x))+
    (if localCoordinate a.2.2 x.2=0 then coordWeight U.n (cellTopHEdge U a.2 x).2*
      Φ (augmentedCellFaceData G U a (x-step 1)) (Sum.inl (cellTopHEdge U a.2 x)) else 0)
  have hgrid : gridHEdge U a.2 x=(i,j.castSucc) := by
    apply Prod.ext <;> apply Fin.ext <;> rfl
  have htop : cellTopHEdge U a.2 x=(i,Fin.last U.n) := by
    apply Prod.ext <;> apply Fin.ext <;> rfl
  rw [hgrid,htop,← hu]
  have hmain' : B i j.castSucc =
      coordWeight U.n j.castSucc*Φ (augmentedCellFaceData G U a x) (Sum.inl (i,j.castSucc)) := by
    unfold B
    simp only [Fin.val_castSucc,hmain] <;> rfl
  rw [hmain']
  by_cases hz : u=0
  · simp only [hz,if_pos]
    unfold B
    simp only [Fin.val_last,hprev hz] <;> rfl
  · simp [hz]



/-- The vertical anchor sum is precisely the original physical edge
extension, including the predecessor half-weight on a grid line. -/
theorem anchoredVerticalValue_eq_augmentedLocalEdgeValue
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (a : Ω × GridOffset U)
    (x : Lattice) :
    anchoredVerticalValue G U Φ a x = augmentedLocalEdgeValue G U Φ 1 a x := by
  classical
  let t : ZMod U.m := (x.1:ZMod U.m)-a.2.1
  let u : ZMod U.n := (x.2:ZMod U.n)-a.2.2
  let i : Fin U.m := ⟨t.val,ZMod.val_lt t⟩
  let j : Fin U.n := ⟨u.val,ZMod.val_lt u⟩
  let B (k : Fin (U.m+1)) (l : Fin U.n) : ℝ :=
    coordWeight U.m k*Φ (anchoredFaceData G U a.1
      (x-((k.val:ℤ),(l.val:ℤ)))) (Sum.inr (k,l))
  have hsum : anchoredVerticalValue G U Φ a x =
      ∑ l : Fin U.n, if (l.val:ZMod U.n)=u then
        ∑ k : Fin (U.m+1), if (k.val:ZMod U.m)=t then B k l else 0 else 0 := by
    unfold anchoredVerticalValue
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : (l.val:ZMod U.n)=u
    · simp only [if_pos hl]
      apply Finset.sum_congr rfl
      intro k _
      rw [incidentVertex_iff_components]
      change (if (k.val:ZMod U.m)=t ∧ (l.val:ZMod U.n)=u then B k l else 0)=_
      simp [hl]
    · simp only [if_neg hl]
      apply Finset.sum_eq_zero
      intro k _
      rw [incidentVertex_iff_components]
      change (if (k.val:ZMod U.m)=t ∧ (l.val:ZMod U.n)=u then B k l else 0)=0
      simp [hl]
  rw [hsum,sum_incident_face,sum_incident_vertex]
  change B i.castSucc j+(if t=0 then B (Fin.last U.m) j else 0)=_
  have hmain : x-((i.val:ℤ),(j.val:ℤ))=cellAnchor U a.2 x := rfl
  have ht : t=0 ↔ localCoordinate a.2.1 x.1=0 := by
    change t=0 ↔ t.val=0
    exact ZMod.val_eq_zero.symm
  have hprev (hz : t=0) :
      x-((U.m:ℤ),(j.val:ℤ))=cellAnchor U a.2 (x-step 0) := by
    have hz' := ht.mp hz
    have hi := localCoordinate_sub_one_of_zero a.2.1 x.1 hz'
    have hM : (0:ℕ)<U.m := U.hm
    apply Prod.ext
    · change x.1-(U.m:ℤ)=x.1-1-(localCoordinate a.2.1 (x.1-1):ℤ)
      rw [hi]
      omega
    · simp [cellAnchor,step,j,u,localCoordinate]
  unfold augmentedLocalEdgeValue gluedCellData gluedCellVerticalData
  change _ = coordWeight U.m (gridVEdge U a.2 x).1*
    Φ (augmentedCellFaceData G U a x) (Sum.inr (gridVEdge U a.2 x))+
    (if localCoordinate a.2.1 x.1=0 then coordWeight U.m (cellRightVEdge U a.2 x).1*
      Φ (augmentedCellFaceData G U a (x-step 0)) (Sum.inr (cellRightVEdge U a.2 x)) else 0)
  have hgrid : gridVEdge U a.2 x=(i.castSucc,j) := by
    apply Prod.ext <;> apply Fin.ext <;> rfl
  have hright : cellRightVEdge U a.2 x=(Fin.last U.m,j) := by
    apply Prod.ext <;> apply Fin.ext <;> rfl
  rw [hgrid,hright,← ht]
  have hmain' : B i.castSucc j =
      coordWeight U.m i.castSucc*Φ (augmentedCellFaceData G U a x) (Sum.inr (i.castSucc,j)) := by
    unfold B
    simp only [Fin.val_castSucc,hmain] <;> rfl
  rw [hmain']
  by_cases hz : t=0
  · simp only [hz,if_pos]
    unfold B
    simp only [Fin.val_last,hprev hz] <;> rfl
  · simp [hz]

/-- Full-lattice adjoint identity for the two original weighted extensions. -/
theorem augmentedLocalVertexAdjoint_eq_divergence
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (a : Ω × GridOffset U)
    (x : Lattice) :
    augmentedLocalVertexValue G U (fun g => cellGradientAdjoint U (Φ g)) a x =
      MinimizerDivergence.currentDivergenceData
        (fun i y => augmentedLocalEdgeValue G U Φ i a y) x := by
  rw [augmentedLocalVertexAdjoint_eq_anchoredDivergence]
  simp only [anchoredHorizontalValue_eq_augmentedLocalEdgeValue,
    anchoredVerticalValue_eq_augmentedLocalEdgeValue,
    MinimizerDivergence.currentDivergenceData]

/-- Addition commutes with the original weighted vertex extension. -/
theorem augmentedLocalVertexValue_add (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (Φ Ψ : (Face U → ℝ) → Vertex U → ℝ)
    (a : Ω × GridOffset U) (x : Lattice) :
    augmentedLocalVertexValue G U (fun g v => Φ g v+Ψ g v) a x =
      augmentedLocalVertexValue G U Φ a x+augmentedLocalVertexValue G U Ψ a x := by
  unfold augmentedLocalVertexValue
  simp only [mul_add,Finset.sum_add_distrib]

/-- Local density identities imply the global density identities with no
additional solenoidal or zero-boundary assumption on either current. -/
theorem augmentedLocalDensity_eq_base_add_divergence
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (d b : (Face U → ℝ) → Vertex U → ℝ) (V : (Face U → ℝ) → EdgeField U)
    (h : ∀ g v, d g v=b g v+cellGradientAdjoint U (V g) v)
    (a : Ω × GridOffset U) (x : Lattice) :
    augmentedLocalVertexValue G U d a x =
      augmentedLocalVertexValue G U b a x+
      MinimizerDivergence.currentDivergenceData
        (fun i y => augmentedLocalEdgeValue G U V i a y) x := by
  have he : d = fun g v => b g v+cellGradientAdjoint U (V g) v := by
    funext g v
    exact h g v
  rw [he,augmentedLocalVertexValue_add,
    augmentedLocalVertexAdjoint_eq_divergence]


/-- The finite-cell adjoint commutes with multiplication by a scalar. -/
lemma cellGradientAdjoint_smul (U : Rect) (V : EdgeField U) (s : ℝ)
    (v : Vertex U) :
    cellGradientAdjoint U (s • V) v = s*cellGradientAdjoint U V v := by
  unfold cellGradientAdjoint
  simp only [edgeField_smul_apply]
  have h : (∑ e : Edge U, edgeWeight U e*
      gradient U (cellVertexIndicator U v) e*(s*V e)) =
      s*∑ e : Edge U, edgeWeight U e*gradient U (cellVertexIndicator U v) e*V e := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [h]
  ring

/-- Both normalized qdens identities, on the full lattice, for the same
canonical local minimizer and the two physical currents. -/
theorem canonicalExtendedDensity_eq_base_add_divergence
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (hU : U.m=U.n)
    (P : Datum2) (s : ℝ) (a : Ω × GridOffset U) (x : Lattice) :
    (augmentedLocalVertexValue G U (fun g => canonicalEnergyDensity U g P) a x =
      augmentedLocalVertexValue G U (fun g => cellBaseEnergyDensity U g P) a x+
      MinimizerDivergence.currentDivergenceData
        (fun i y => augmentedLocalEdgeValue G U (fun g => canonicalEnergyCurrent U g P) i a y) x) ∧
    (augmentedLocalVertexValue G U (fun g => canonicalDifferenceDensity U g P s) a x =
      augmentedLocalVertexValue G U (fun g => cellBaseResidualDensity U g P s) a x+
      MinimizerDivergence.currentDivergenceData
        (fun i y => augmentedLocalEdgeValue G U (fun g => canonicalResidualCurrent U g P s) i a y) x) := by
  constructor
  · apply augmentedLocalDensity_eq_base_add_divergence
    intro g v
    exact (canonicalCellResidual_density U hU g P v).1
  · apply augmentedLocalDensity_eq_base_add_divergence
    intro g v
    have h := (canonicalCellResidual_density U hU g P v).2
    unfold canonicalDifferenceDensity cellBaseResidualDensity canonicalResidualCurrent
    rw [cellGradientAdjoint_smul]
    unfold cellBaseEnergyDensity
    dsimp only
    have he := congrArg (fun z : ℝ => s⁻¹*z) h
    dsimp only at he
    dsimp only [localGradient,localResidual]
    nlinarith only [he]


end
end SquareIce.InfiniteVolume.NativeO3AdjointExtension
