import SquareIce.Probability.RaySpinkaRawReferenceCertificatesClient
import SquareIce.Probability.RaySpinkaRawSimpleCoverObstruction

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# A genuine second raw/source-simple reference observation

The second radius-four-to-radius-two six-cone maximum is transported to an
actual normalized `AdaptiveDeepHistory` current.  The raw maximum is proved for
the closed simple `nearGeometry` representative; it does not depend on the
representative returned by a raw catalogue.  All comparisons of heights are
local to the current parent, so the zero extension outside a finite domain is
not identified with the six cone outside that domain.

Two compatible observations determine an actual two-observation history fibre
and its canonical reference sample.  No construction of arbitrary later
histories is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.TwoStepDeepHistory

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw
open SquareIce.RaySpinka.PairedAdaptiveRecursion
open SquareIce.RaySpinka.AdaptiveDeepHistory
open SquareIce.RaySpinka.RawReferenceCertificates
open SquareIce.RaySpinka.RawSimpleCoverObstruction
open SquareIce.RaySpinka.Cor42Geometry
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Raw outermostness is invariant under changing a parent representative and
its height only inside the common parent domain.  Both directions of
eligibility are used, so no global-height equality is required. -/
theorem sourceOutermostChild_of_localAgreement
    {h k : ℤ × ℤ → ℤ} {p : EssentialLoopDatum h 0}
    {q : EssentialLoopDatum k 0}
    (hdom : p.certificate.enclosed = q.certificate.enclosed)
    (hheight : p.height = q.height)
    (hagree : ∀ z ∈ p.certificate.enclosed, h z = k z)
    {δ : LoopGeometry 0} (hout : SourceOutermostChild δ p) :
    SourceOutermostChild δ q := by
  refine ⟨essentialChildGeometry_of_localAgreement hdom hheight hagree hout.1, ?_⟩
  intro η hη
  apply hout.2 η
  apply essentialChildGeometry_of_localAgreement (p := q) (q := p)
    hdom.symm hheight.symm ?_ hη
  intro z hz
  exact (hagree z (hdom ▸ hz)).symm

/-- Raw maximality survives the exact even vertical normalization used by the
source recursion.  Simplicity is separate and is supplied by the closed
representative below. -/
theorem sourceOutermostChild_verticalShift {v : ℤ × ℤ}
    {h h' : ℤ × ℤ → ℤ} {γ : LoopGeometry v}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v} {a : ℤ}
    (hshift : ∀ z, h' z = verticalHeightShift a h z)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height + 2 * a)
    (hout : SourceOutermostChild γ parent) :
    SourceOutermostChild γ parent' := by
  refine ⟨essentialChildGeometry_verticalShift hshift hdomains hheight hout.1, ?_⟩
  intro η hη
  exact hout.2 η ((essentialChildGeometry_verticalShift_iff
    hshift hdomains hheight).mp hη)

/-- The closed simple radius-two representative contains every raw eligible
child of the actual radius-four, level-two six-cone middle parent. -/
theorem nearGeometry_rawOutermost_sixCone
    {mid : EssentialLoopDatum sixConeHeight 0}
    (hmid : mid.height = 2) (hdom : mid.certificate.enclosed = diamond 4) :
    SourceOutermostChild nearGeometry mid := by
  have hc : circuitHeight nearGeometry sixConeHeight = 4 := by
    apply sixConeHeight_on_diamondCircuit
    exact mem_nearCircuit.mp (List.head_mem nearGeometry.circuit_ne)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hdom]
    exact diamond_mono (by omega)
  · rw [hc, hmid]
    norm_num
  · intro z hz
    exact (sixConeHeight_on_diamondCircuit (mem_nearCircuit.mp hz)).trans hc.symm
  · intro η hη
    exact secondSix_eligible_enclosed_subset hmid hdom hη

/-- Transport the second six-cone maximum to a zero-normalized current whose
actual height is `sixConeHeight - 2` on its radius-four parent. -/
theorem nearGeometry_rawOutermost_of_normalizedView (s : ShiftedCurrent 0)
    (hdom : s.root.certificate.enclosed = diamond 4)
    (hvalues : ∀ z ∈ s.root.certificate.enclosed,
      s.currentHeight z = sixConeHeight z - 2) :
    SourceOutermostChild nearGeometry s.root := by
  let mid : EssentialLoopDatum sixConeHeight 0 := sixConeFirst
  have hmid : mid.height = 2 := sixCone_children_spec.2.2.1
  have hmiddom : mid.certificate.enclosed = diamond 4 := sixCone_children_spec.1
  let shifted := shiftEssentialLoopDatum mid (-1)
  have hraw : SourceOutermostChild nearGeometry mid :=
    nearGeometry_rawOutermost_sixCone hmid hmiddom
  have hraw' : SourceOutermostChild nearGeometry shifted := by
    apply sourceOutermostChild_verticalShift (a := -1) (parent := mid)
      (parent' := shifted) (h' := verticalHeightShift (-1) sixConeHeight)
      (fun _ => rfl) rfl ?_ hraw
    change mid.height + 2 * (-1) = mid.height + 2 * (-1)
    rfl
  apply sourceOutermostChild_of_localAgreement (p := shifted) (q := s.root)
    (by change mid.certificate.enclosed = s.root.certificate.enclosed
        exact hmiddom.trans hdom.symm)
    (by simp [shifted, hmid, s.root_height]) ?_
    hraw'
  intro z hz
  have hz' : z ∈ s.root.certificate.enclosed := by
    rw [hdom]
    exact hmiddom ▸ hz
  change sixConeHeight z + 2 * (-1) = s.currentHeight z
  rw [hvalues z hz']
  ring

/-- A second reference observation at the normalized successor of an existing
raw reference observation.  Its anchor and strict-separation data are retained
explicitly, and its raw maximum is the genuine second six-cone maximum. -/
noncomputable def secondObservationOfNormalizedSixCone {c : InteriorCurrent 0}
    (o : Observation c) (hdom : o.δ.enclosed = diamond 4)
    (hvalues : ∀ z ∈ o.δ.enclosed,
      o.advance.current.currentHeight z = sixConeHeight z - 2)
    (b : (nearGeometry.enclosed : Set (ℤ × ℤ)))
    (hb : b.1 ∈ nearGeometry.circuit)
    (ha : o.b.1 ∉ nearGeometry.enclosed)
    (hstrict : ∀ z ∈ o.δ.circuit, z ∉ nearGeometry.enclosed) :
    Observation o.advance where
  δ := nearGeometry
  rawOutermost := nearGeometry_rawOutermost_of_normalizedView
    o.advance.current (by simpa using hdom) (by
      intro z hz
      exact hvalues z (by simpa using hz))
  simple := near_simpleDiagonalLoop
  b := b
  hb := hb
  anchor_not_mem := ha
  strict := hstrict

/-- The two-observation reference history. -/
noncomputable def twoStepHistory {c : InteriorCurrent 0} (o : Observation c)
    (p : Observation o.advance) : History c :=
  .cons o (.cons p (.nil p.advance))

/-- The canonical reference sample belongs to the complete two-history fibre:
first the reference first shell, then the reference second shell in its
normalized child, and finally the unrestricted terminal interior. -/
def twoStepSelf {c : InteriorCurrent 0} (o : Observation c)
    (p : Observation o.advance) : (twoStepHistory o p).fibre :=
  ⟨c.interior, ⟨o.self, rfl, ⟨p.self, rfl, trivial⟩⟩⟩

@[simp] theorem startInterior_twoStepSelf {c : InteriorCurrent 0}
    (o : Observation c) (p : Observation o.advance) :
    History.startInterior (twoStepSelf o p) = c.interior := rfl

@[simp] theorem startCurrent_twoStepSelf {c : InteriorCurrent 0}
    (o : Observation c) (p : Observation o.advance) :
    History.startCurrent (twoStepSelf o p) = c.current := rfl

@[simp] theorem length_twoStepHistory {c : InteriorCurrent 0}
    (o : Observation c) (p : Observation o.advance) :
    (twoStepHistory o p).length = 2 := rfl

end
end SquareIce.RaySpinka.TwoStepDeepHistory
