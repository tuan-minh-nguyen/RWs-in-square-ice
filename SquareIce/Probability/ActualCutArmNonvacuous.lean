import SquareIce.Components.ActualPositiveCircuitRadius
import SquareIce.Components.NestedTent
import SquareIce.Components.ComponentTranslation

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce
namespace ActualCutArmNonvacuous

open Components ComponentBandBridge InfiniteVolume TorusLimit

lemma sum_zmod_eq_sum_fin (n : ℕ) [NeZero n] (f : ZMod n → ℤ) :
    (∑ j, f j) = ∑ i : Fin n, f (ZMod.finEquiv n i) :=
  (Equiv.sum_comp (ZMod.finEquiv n).toEquiv f).symm

/-- The published cut-and-arm counter evaluated on the actual normalized
height. Its zero level is not defined using the component radius. -/
noncomputable def actualCutArmK : Environment → Lattice → ℝ → ℝ → ℕ :=
  fun ω seed R r => scaledCutArmCounter (normalizedHeight ω) seed R r

/-- The geometric clause of `ActualRadiusCircuitInterface` for the literal
cut-and-arm counter. The probability tails remain data of `E`; this theorem
only identifies its counting field with the published geometric counter. -/
theorem actualRadiusCircuitInterface_of_K_eq (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualCutArmK ω seed R r) :
    ActualRadiusCircuitInterface D E := by
  intro ω seed L hL hzero
  rw [hK] at hzero
  exact componentRadiusTop_le_of_scaledCutArmCounter_eq_zero hL hzero

/-- The odd centre used by the explicit non-vacuous example. -/
def oddSeed : Lattice := (1, 0)

/-- A normalized height which is the radial tent translated to `oddSeed` and
re-anchored at the origin. -/
noncomputable def oddTentHeight : Lattice → ℤ :=
  ComponentTranslation.translatedHeight NestedTent.height (-oddSeed)

lemma oddTentHeight_zero : oddTentHeight 0 = 0 :=
  ComponentTranslation.translatedHeight_zero _ _

lemma oddTentHeight_oneLipschitz : OneLipschitz oddTentHeight :=
  ComponentTranslation.translatedHeight_oneLipschitz NestedTent.height_oneLipschitz _

lemma oddFace_oddSeed : OddFace oddSeed := by
  norm_num [OddFace, Int.odd_iff, oddSeed]

/-- The translated tent is just the centred radial profile with unit gauge. -/
lemma oddTentHeight_eq_profile (z : Lattice) :
    oddTentHeight z = NestedTent.profile (NestedTent.radius (z - oddSeed)) - 1 := by
  simp only [oddTentHeight, ComponentTranslation.translatedHeight,
    NestedTent.height]
  have hz : z + -oddSeed = z - oddSeed := by abel
  rw [hz]
  norm_num [oddSeed, NestedTent.radius, NestedTent.profile]

lemma five_le_radius_of_le_latticeRadius {z : Lattice}
    (hz : 5 ≤ latticeRadius oddSeed z) : 5 ≤ NestedTent.radius (z - oddSeed) := by
  have hm : (latticeRadius oddSeed z : ℤ) ≤ NestedTent.radius (z - oddSeed) := by
    rw [latticeRadius, NestedTent.radius]
    push_cast
    simp only [Prod.fst_sub, Prod.snd_sub]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))
  have hz' : (5 : ℤ) ≤ (latticeRadius oddSeed z : ℤ) := by exact_mod_cast hz
  exact_mod_cast hz'.trans hm

/-- Outside radius four the translated tent profile is injective. -/
lemma radius_eq_of_five_le_of_profile_eq {z w : Lattice}
    (hz : 5 ≤ NestedTent.radius (z - oddSeed))
    (hw : 5 ≤ NestedTent.radius (w - oddSeed))
    (h : NestedTent.profile (NestedTent.radius (z - oddSeed)) =
      NestedTent.profile (NestedTent.radius (w - oddSeed))) :
    NestedTent.radius (z - oddSeed) = NestedTent.radius (w - oddSeed) := by
  have hz' := NestedTent.radius_nonneg (z - oddSeed)
  have hw' := NestedTent.radius_nonneg (w - oddSeed)
  unfold NestedTent.profile at h
  split_ifs at h <;> omega

/-- No signed arm in this height can go from `ℓ∞`-radius five to fourteen.
The proof uses both endpoint conditions and constancy of the actual height on
an agreement path; it does not assume anything about components. -/
theorem no_oddTentArm (κ : ℤ) :
    SignedAgreementArm oddTentHeight κ oddSeed 5 14 → False := by
  intro A
  have hne : A.vertices ≠ [] := by
    intro hnil
    have hh := A.head_eq
    simp [hnil] at hh
  have hfirst : A.firstVertex ∈ A.vertices := start_mem_signedAgreementArm_vertices A
  have hlast : A.lastVertex ∈ A.vertices := by
    have heq : A.lastVertex = A.vertices.getLast hne := by
      have hl := A.last_eq
      rw [List.getLast?_eq_some_getLast hne] at hl
      exact Option.some.inj hl.symm
    rw [heq]
    exact List.getLast_mem hne
  have hh := height_eq_of_mem_signedAgreementPath oddTentHeight_zero
    oddTentHeight_oneLipschitz A.path hne hfirst hlast
  have hp : NestedTent.profile (NestedTent.radius (A.firstVertex - oddSeed)) =
      NestedTent.profile (NestedTent.radius (A.lastVertex - oddSeed)) := by
    rw [oddTentHeight_eq_profile, oddTentHeight_eq_profile] at hh
    omega
  have hfive := five_le_radius_of_le_latticeRadius (A.support A.firstVertex hfirst).2
  have hlfive := five_le_radius_of_le_latticeRadius (A.support A.lastVertex hlast).2
  have hr := radius_eq_of_five_le_of_profile_eq hfive hlfive hp
  let df := NestedTent.radius (A.firstVertex - oddSeed)
  let dl := NestedTent.radius (A.lastVertex - oddSeed)
  have hfdf : df = dl := hr
  have hdf : df ≤ 10 := by
    have hinner := A.inner_radius
    rw [latticeRadius] at hinner
    have hx : |A.firstVertex.1 - oddSeed.1| ≤ 5 := by
      have hm := le_max_left (A.firstVertex.1 - oddSeed.1).natAbs
        (A.firstVertex.2 - oddSeed.2).natAbs
      rw [hinner] at hm
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hm
    have hy : |A.firstVertex.2 - oddSeed.2| ≤ 5 := by
      have hm := le_max_right (A.firstVertex.1 - oddSeed.1).natAbs
        (A.firstVertex.2 - oddSeed.2).natAbs
      rw [hinner] at hm
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hm
    dsimp [df, NestedTent.radius]
    omega
  have hdl : 14 ≤ dl := by
    have houter := A.outer_radius
    rw [latticeRadius] at houter
    have hx : (14 : ℤ) ≤ |A.lastVertex.1 - oddSeed.1| +
        |A.lastVertex.2 - oddSeed.2| := by
      have hm : ((14 : ℕ) : ℤ) ≤
          ((max (A.lastVertex.1 - oddSeed.1).natAbs
            (A.lastVertex.2 - oddSeed.2).natAbs : ℕ) : ℤ) := by
        exact_mod_cast (show 14 ≤ max (A.lastVertex.1 - oddSeed.1).natAbs
          (A.lastVertex.2 - oddSeed.2).natAbs from houter.ge)
      refine hm.trans ?_
      rw [Nat.cast_max, ← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))
    exact hx
  dsimp [df, dl] at hfdf
  omega

/-- Consequently there are no positive-size alternating arm families in the
shifted annulus `(5,14)`. -/
theorem not_oddTentAlternatingArms {m : ℕ} (hm : 0 < m) :
    ¬ AlternatingArms oddTentHeight oddSeed 5 14 m := by
  rintro ⟨A, hsign, hdisj, hang⟩
  let i : Fin (2 * m) := ⟨0, by omega⟩
  exact no_oddTentArm (A i).1 (A i).2

theorem oddTent_alternatingArmNumber :
    alternatingArmNumber oddTentHeight oddSeed 5 14 = 0 := by
  unfold alternatingArmNumber
  have hg : Nat.findGreatest (fun m => AlternatingArms oddTentHeight oddSeed 5 14 m)
      (centeredFaceBox oddSeed 5).card = 0 := by
    apply Nat.findGreatest_eq_zero_iff.mpr
    intro m hm _hm_bound
    exact not_oddTentAlternatingArms hm
  rw [hg]

/-- The selected-face Manhattan-diamond of radius thirteen around the odd
seed. Its vertices have selected spin `-1`. -/
def oddInnerCircuit : List Lattice :=
  [(14, 0), (13, 1), (12, 2), (11, 3),
   (10, 4), (9, 5), (8, 6), (7, 7),
   (6, 8), (5, 9), (4, 10), (3, 11),
   (2, 12), (1, 13), (0, 12), (-1, 11),
   (-2, 10), (-3, 9), (-4, 8), (-5, 7),
   (-6, 6), (-7, 5), (-8, 4), (-9, 3),
   (-10, 2), (-11, 1), (-12, 0), (-11, -1),
   (-10, -2), (-9, -3), (-8, -4), (-7, -5),
   (-6, -6), (-5, -7), (-4, -8), (-3, -9),
   (-2, -10), (-1, -11), (0, -12), (1, -13),
   (2, -12), (3, -11), (4, -10), (5, -9),
   (6, -8), (7, -7), (8, -6), (9, -5),
   (10, -4), (11, -3), (12, -2), (13, -1),
   (14, 0)]

/-- The concentric radius-fifteen selected-face diamond, of spin `+1`. -/
def oddOuterCircuit : List Lattice :=
  [(16, 0), (15, 1), (14, 2), (13, 3),
   (12, 4), (11, 5), (10, 6), (9, 7),
   (8, 8), (7, 9), (6, 10), (5, 11),
   (4, 12), (3, 13), (2, 14), (1, 15),
   (0, 14), (-1, 13), (-2, 12), (-3, 11),
   (-4, 10), (-5, 9), (-6, 8), (-7, 7),
   (-8, 6), (-9, 5), (-10, 4), (-11, 3),
   (-12, 2), (-13, 1), (-14, 0), (-13, -1),
   (-12, -2), (-11, -3), (-10, -4), (-9, -5),
   (-8, -6), (-7, -7), (-6, -8), (-5, -9),
   (-4, -10), (-3, -11), (-2, -12), (-1, -13),
   (0, -14), (1, -15), (2, -14), (3, -13),
   (4, -12), (5, -11), (6, -10), (7, -9),
   (8, -8), (9, -7), (10, -6), (11, -5),
   (12, -4), (13, -3), (14, -2), (15, -1),
   (16, 0)]

 theorem oddInnerCircuit_signed :
    SignedAgreementCircuit oddTentHeight (-1) oddInnerCircuit := by
  norm_num [SignedAgreementCircuit, SignedAgreementPath, oddInnerCircuit,
    AgreementDiagonal, oddTentHeight_eq_profile, NestedTent.radius,
    NestedTent.profile, evenSpin, signPow, DiagonalAdjacent, EvenFace,
    oddSeed, Int.even_iff]

 theorem oddOuterCircuit_signed :
    SignedAgreementCircuit oddTentHeight 1 oddOuterCircuit := by
  norm_num [SignedAgreementCircuit, SignedAgreementPath, oddOuterCircuit,
    AgreementDiagonal, oddTentHeight_eq_profile, NestedTent.radius,
    NestedTent.profile, evenSpin, signPow, DiagonalAdjacent, EvenFace,
    oddSeed, Int.even_iff]

 theorem oddInnerCircuit_annulus : CircuitInAnnulus oddSeed 4 15 oddInnerCircuit := by
  norm_num [CircuitInAnnulus, oddInnerCircuit, centeredFaceBox, latticeRadius,
    oddSeed]

 theorem oddOuterCircuit_annulus : CircuitInAnnulus oddSeed 4 15 oddOuterCircuit := by
  norm_num [CircuitInAnnulus, oddOuterCircuit, centeredFaceBox, latticeRadius,
    oddSeed]

/--A numerically indexed presentation of the inner circuit polygon. -/
def oddInnerPolygon : Pick.LatticePolygon where
  n := 52
  pos := by norm_num
  vert := fun i : ZMod 52 => oddInnerCircuit.dropLast.get
    ⟨i.val, by simpa [oddInnerCircuit] using i.val_lt⟩

/--A numerically indexed presentation of the outer circuit polygon. -/
def oddOuterPolygon : Pick.LatticePolygon where
  n := 60
  pos := by norm_num
  vert := fun i : ZMod 60 => oddOuterCircuit.dropLast.get
    ⟨i.val, by simpa [oddOuterCircuit] using i.val_lt⟩

 theorem oddInnerPolygon_eq_circuit :
    oddInnerPolygon = agreementCircuitPolygon oddInnerCircuit_signed := by
  have hlen : oddInnerCircuit.dropLast.length = 52 := by norm_num [oddInnerCircuit]
  unfold oddInnerPolygon agreementCircuitPolygon closedListPolygon
  cases hlen
  rfl

 theorem oddOuterPolygon_eq_circuit :
    oddOuterPolygon = agreementCircuitPolygon oddOuterCircuit_signed := by
  have hlen : oddOuterCircuit.dropLast.length = 60 := by norm_num [oddOuterCircuit]
  unfold oddOuterPolygon agreementCircuitPolygon closedListPolygon
  cases hlen
  rfl

/--The centre has winding one for the inner diamond. -/
theorem oddInnerCircuit_winding_seed :
    (agreementCircuitPolygon oddInnerCircuit_signed).winding (Pick.toReal oddSeed) = 1 := by
  rw [← oddInnerPolygon_eq_circuit, Pick.winding_toReal_eq, sum_zmod_eq_sum_fin]
  unfold oddInnerPolygon
  dsimp only
  decide

/--The centre has winding one for the outer diamond as well. -/
theorem oddOuterCircuit_winding_seed :
    (agreementCircuitPolygon oddOuterCircuit_signed).winding (Pick.toReal oddSeed) = 1 := by
  rw [← oddOuterPolygon_eq_circuit, Pick.winding_toReal_eq, sum_zmod_eq_sum_fin]
  unfold oddOuterPolygon
  dsimp only
  decide

theorem oddInner_seed_not_boundary :
    Pick.toReal oddSeed ∉ (agreementCircuitPolygon oddInnerCircuit_signed).boundary := by
  rw [← oddInnerPolygon_eq_circuit]
  apply Pick.not_mem_boundary_of_crossZ_ne
  intro j
  unfold oddInnerPolygon
  dsimp only
  fin_cases j <;> decide

theorem oddOuter_seed_not_boundary :
    Pick.toReal oddSeed ∉ (agreementCircuitPolygon oddOuterCircuit_signed).boundary := by
  rw [← oddOuterPolygon_eq_circuit]
  apply Pick.not_mem_boundary_of_crossZ_ne
  intro j
  unfold oddOuterPolygon
  dsimp only
  fin_cases j <;> decide

 theorem oddInner_seed_inside :
    Pick.toReal oddSeed ∈
      boundedComplementInterior (agreementCircuitPolygon oddInnerCircuit_signed) := by
  rw [mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple _)]
  exact ⟨oddInner_seed_not_boundary, by rw [oddInnerCircuit_winding_seed]; norm_num⟩

 theorem oddOuter_seed_inside :
    Pick.toReal oddSeed ∈
      boundedComplementInterior (agreementCircuitPolygon oddOuterCircuit_signed) := by
  rw [mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple _)]
  exact ⟨oddOuter_seed_not_boundary, by rw [oddOuterCircuit_winding_seed]; norm_num⟩

/-- The two explicit circuits give the exact cut-certified event used by
`cutArmCounter`; no nesting or probability hypothesis is supplied. -/
theorem oddTent_alternatingCutCircuits :
    AlternatingCutCircuits oddTentHeight oddSeed 4 15 := by
  refine ⟨oddOuterCircuit, oddInnerCircuit, oddOuterCircuit_annulus,
    oddInnerCircuit_annulus, oddOuterCircuit_signed, oddInnerCircuit_signed,
    disjoint_signedAgreementCircuit_one_neg_one oddOuterCircuit_signed
      oddInnerCircuit_signed, ?_, ?_⟩
  · exact circuitSeparates_of_mem_boundedComplementInterior
      oddOuterCircuit_signed oddOuterCircuit_annulus oddOuter_seed_inside
  · exact circuitSeparates_of_mem_boundedComplementInterior
      oddInnerCircuit_signed oddInnerCircuit_annulus oddInner_seed_inside

/-- The literal unscaled counter is zero on the explicit odd-seed height. -/
theorem oddTent_cutArmCounter : cutArmCounter oddTentHeight oddSeed 4 15 = 0 := by
  rw [cutArmCounter, if_pos oddTent_alternatingCutCircuits]
  norm_num [oddTent_alternatingArmNumber]

/-- The same zero level after the source's real-scale floor/ceiling wrapper. -/
theorem oddTent_scaledCutArmCounter :
    scaledCutArmCounter oddTentHeight oddSeed 15 4 = 0 := by
  simpa [scaledCutArmCounter] using oddTent_cutArmCounter

/-- The explicit square-ice environment whose canonical normalized height is
`oddTentHeight`. -/
noncomputable def oddTentEnvironment : Environment :=
  arrowOfHeight oddTentHeight oddTentHeight_oneLipschitz

 theorem normalizedHeight_oddTentEnvironment :
    normalizedHeight oddTentEnvironment = oddTentHeight :=
  (normalizedHeight_unique oddTentHeight_zero
    (arrowOfHeight_rep oddTentHeight oddTentHeight_oneLipschitz)).symm

/-- Evaluation of the actual full-plane counter on the non-vacuous client. -/
theorem oddTentEnvironment_actualCutArmK :
    actualCutArmK oddTentEnvironment oddSeed 15 4 = 0 := by
  rw [actualCutArmK, normalizedHeight_oddTentEnvironment]
  exact oddTent_scaledCutArmCounter

/-- The same evaluation at the exact `R = L/8`, `r = 4` scale with `L = 120`. -/
theorem oddTentEnvironment_actualCutArmK_at_120 :
    actualCutArmK oddTentEnvironment oddSeed (120 / 8) 4 = 0 := by
  norm_num [actualCutArmK, normalizedHeight_oddTentEnvironment,
    scaledCutArmCounter, oddTent_cutArmCounter]

/-- Component finiteness is derived from the negative circuit's separator, not
inserted as an assumption about the example. -/
theorem finite_complementComponent_oddTentEnvironment :
    (complementComponent (normalizedHeight oddTentEnvironment) oddSeed).Finite := by
  rw [normalizedHeight_oddTentEnvironment]
  exact finite_complementComponent_of_circuitSeparates
    (circuitSeparates_of_mem_boundedComplementInterior
      oddInnerCircuit_signed oddInnerCircuit_annulus oddInner_seed_inside)

/-- The actual top-valued component radius is bounded by the exact source scale
`L = 120` on a configuration where the published cut-and-arm counter is zero. -/
theorem oddTentEnvironment_componentRadiusTop_le :
    componentRadiusTop (normalizedHeight oddTentEnvironment) oddSeed ≤
      ENNReal.ofReal 120 := by
  apply componentRadiusTop_le_of_scaledCutArmCounter_eq_zero (by norm_num)
  rw [normalizedHeight_oddTentEnvironment]
  have hz := oddTentEnvironment_actualCutArmK_at_120
  rw [actualCutArmK, normalizedHeight_oddTentEnvironment] at hz
  exact hz

/-- The containment behind the radius bound is also explicit: the entire
physical complementary component lies in the source centred box. -/
theorem oddTentEnvironment_complementComponent_subset :
    complementComponent (normalizedHeight oddTentEnvironment) oddSeed ⊆
      centeredFaceBox oddSeed 15 := by
  rw [normalizedHeight_oddTentEnvironment]
  exact complementComponent_subset_centeredFaceBox_of_circuitSeparates
    (circuitSeparates_of_mem_boundedComplementInterior
      oddInnerCircuit_signed oddInnerCircuit_annulus oddInner_seed_inside)

end ActualCutArmNonvacuous
end SquareIce
