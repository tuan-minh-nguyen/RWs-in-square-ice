import SquareIce.TorusLimit.ExteriorBoundarySeed
import SquareIce.Components.Bands.AlmostEverywhereActualBand

/-! # Finite-record exterior-interface certificates

The exterior seed constructed in `ExteriorBoundarySeed` is a finite-record
property of the actual rooted component.  In fact its existence is exactly the
literal finite-component event; no probability law is used. -/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set
namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

/-- Existence of an exterior interface square for the actual component at one
root, with its native zero-form escape and finite-component proof. -/
def RootedExteriorInterfaceCertificate (h : Lattice → ℤ) (seed : Lattice)
    (hs : OddFace seed) : Prop :=
  ∃ hC : (complementComponent h seed).Finite,
    Nonempty (ExteriorInterfaceSeed (BoundedOddComponent.ofSeed seed hs hC))


/-- Zero component-form steps do not depend on selected spins: along a
nearest-neighbour edge they are exactly the steps whose odd face is outside
the indicated component. -/
lemma zeroStep_componentForm_congr {h k : Lattice → ℤ} {F : Set Lattice}
    {u v : Lattice} (huv : Adjacent u v)
    (hz : componentForm 1 (evenSpin h) F u v = 0) :
    componentForm 1 (evenSpin k) F u v = 0 := by
  rcases evenFace_or_oddFace u with hu | hu
  · have hv : OddFace v := oddFace_of_even_adjacent huv hu
    by_cases hvF : v ∈ F
    · rw [componentForm_even_mem 1 _ hu hvF, one_mul] at hz
      rcases evenSpin_eq_or h u with hs | hs <;> rw [hs] at hz <;> norm_num at hz
    · exact componentForm_even_not_mem 1 _ hu hvF
  · have hv : EvenFace v := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    have hn : ¬ EvenFace u := not_evenFace_of_oddFace hu
    by_cases huF : u ∈ F
    · simp only [componentForm, hn, hv, huF, ↓reduceIte,
        mul_one, one_mul, neg_eq_zero] at hz
      rcases evenSpin_eq_or h v with hs | hs <;> rw [hs] at hz <;> norm_num at hz
    · simp [componentForm, hn, hv, huF]

/-- Zero-form paths transport between heights whenever their underlying odd
component set is unchanged. -/
lemma zeroConnected_componentForm_congr {h k : Lattice → ℤ} {F G : Set Lattice}
    (hFG : F = G) {u v : Lattice}
    (p : ZeroConnected (componentForm 1 (evenSpin h) F) u v) :
    ZeroConnected (componentForm 1 (evenSpin k) G) u v := by
  subst G
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hab hstep ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨hstep.1, zeroStep_componentForm_congr hstep.1 hstep.2⟩

/-- Exterior connectivity can be written either on the representative or on
the canonical component carrier, with the corresponding finite bound. -/
lemma exteriorConnected_representative_iff {h : Lattice → ℤ}
    (C : BoundedOddComponent h) (w : Lattice) :
    ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h C.representative)) w
        (exteriorAnchor (finiteCoordinateBound C.finite_complementComponent_representative)) ↔
      ZeroConnected (componentForm 1 (evenSpin h) C.1) w
        (exteriorAnchor (finiteCoordinateBound C.2.1)) := by
  have hset := C.complementComponent_representative
  have hbound : finiteCoordinateBound C.finite_complementComponent_representative =
      finiteCoordinateBound C.2.1 := by
    unfold finiteCoordinateBound
    rw [Set.Finite.toFinset_inj.mpr hset]
  constructor <;> intro hp
  · simpa only [hset, hbound] using hp
  · simpa only [hset, hbound] using hp

/-- A rooted exterior certificate is fixed by one finite normalized-height
record. -/
theorem heightLocallyPersistent_rootedExteriorInterfaceCertificate
    (seed : Lattice) (hs : OddFace seed) :
    HeightLocallyPersistent (fun ω : Environment =>
      RootedExteriorInterfaceCertificate (normalizedHeight ω) seed hs) := by
  rintro ω ⟨hC, ⟨S⟩⟩
  let R := finiteCoordinateBound hC
  refine ⟨boxFaces (R + 1), fun η hη => ?_⟩
  have hagree : ∀ z ∈ boxFaces (R + 1),
      normalizedHeight ω z = normalizedHeight η z := fun z hz => (hη z hz).symm
  have hcomp := complementComponent_eq_of_agree_on_box hC hagree
    (containedInBox_finiteCoordinateBound hC)
  have hCη : (complementComponent (normalizedHeight η) seed).Finite := by
    rw [hcomp]
    exact hC
  have hbound : finiteCoordinateBound hC = finiteCoordinateBound hCη := by
    unfold finiteCoordinateBound
    rw [Set.Finite.toFinset_inj.mpr hcomp]
  have hroot : ZeroConnected
      (componentForm 1 (evenSpin (normalizedHeight ω)) (complementComponent
        (normalizedHeight ω) seed)) S.w (exteriorAnchor (finiteCoordinateBound hC)) := by
    exact (exteriorConnected_representative_iff
      (BoundedOddComponent.ofSeed seed hs hC) S.w).mp S.escape
  have hrootη : ZeroConnected
      (componentForm 1 (evenSpin (normalizedHeight η)) (complementComponent
        (normalizedHeight η) seed)) S.w (exteriorAnchor (finiteCoordinateBound hCη)) := by
    rw [← hbound]
    exact zeroConnected_componentForm_congr hcomp.symm hroot
  refine ⟨hCη, ⟨{
    u := S.u
    z := S.z
    v := S.v
    w := S.w
    even_u := S.even_u
    even_z := S.even_z
    odd_v := S.odd_v
    odd_w := S.odd_w
    diagonal := S.diagonal
    adj_uv := S.adj_uv
    adj_uw := S.adj_uw
    adj_zv := S.adj_zv
    adj_zw := S.adj_zw
    ne_uz := S.ne_uz
    inside := by
      change S.v ∈ complementComponent (normalizedHeight η) seed
      have hi : S.v ∈ complementComponent (normalizedHeight ω) seed := S.inside
      exact hcomp.symm ▸ hi
    outside := by
      change S.w ∉ complementComponent (normalizedHeight η) seed
      have ho : S.w ∉ complementComponent (normalizedHeight ω) seed := S.outside
      simpa only [← hcomp] using ho
    escape := (exteriorConnected_representative_iff
      (BoundedOddComponent.ofSeed seed hs hCη) S.w).mpr hrootη }⟩⟩

/-- The rooted exterior-interface event is arrow-cylinder measurable. -/
theorem measurableSet_rootedExteriorInterfaceCertificate
    (seed : Lattice) (hs : OddFace seed) :
    MeasurableSet {ω : Environment |
      RootedExteriorInterfaceCertificate (normalizedHeight ω) seed hs} :=
  measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_rootedExteriorInterfaceCertificate seed hs)

/-- Exterior-interface existence is not an additional premise: on an actual
component it is logically equivalent to finiteness of that component. -/
theorem rootedExteriorInterfaceCertificate_iff_finite
    (h : Lattice → ℤ) (seed : Lattice) (hs : OddFace seed) :
    RootedExteriorInterfaceCertificate h seed hs ↔
      (complementComponent h seed).Finite := by
  constructor
  · rintro ⟨hC, _⟩
    exact hC
  · intro hC
    exact ⟨hC, exists_exteriorInterfaceSeed (BoundedOddComponent.ofSeed seed hs hC)⟩

/-- Consequently the same event has the established finite-component
measurable-set proof as a second independent route. -/
theorem measurableSet_rootedExteriorInterfaceCertificate_eq_finiteComponentAt
    (seed : Lattice) (hs : OddFace seed) :
    {ω : Environment | RootedExteriorInterfaceCertificate (normalizedHeight ω) seed hs} =
      {ω : Environment | FiniteComponentAt seed ω} := by
  ext ω
  exact rootedExteriorInterfaceCertificate_iff_finite (normalizedHeight ω) seed hs

/-- A native potential consumer on the measurable rooted event: a finite
actual component always supplies a signed exterior square with both even
potentials zero and the inside potential equal to its exterior sign. -/
theorem rooted_exterior_potential_reconstruction
    (h : Lattice → ℤ) (seed : Lattice) (hs : OddFace seed)
    (hcert : RootedExteriorInterfaceCertificate h seed hs) :
    ∃ hC : (complementComponent h seed).Finite, ∃ u z v : Lattice,
      (dualBoundaryGraph (complementComponent h seed)).Adj u z ∧
      componentPotential h seed hC u = 0 ∧ componentPotential h seed hC z = 0 ∧
      v ∈ complementComponent h seed ∧ componentPotential h seed hC v = evenSpin h u ∧
      componentPotential h seed hC v ≠ 0 := by
  obtain ⟨hC, S⟩ := hcert
  obtain ⟨u, z, v, hd, hu, hz, hv, hp⟩ :=
    exists_exterior_potential_reconstruction (BoundedOddComponent.ofSeed seed hs hC)
  have hn : componentPotential h seed hC v ≠ 0 := by
    rw [show componentPotential h seed hC v = evenSpin h u by
      simpa only [BoundedOddComponent.potential_ofSeed] using hp]
    rcases evenSpin_eq_or h u with hs | hs <;> rw [hs] <;> norm_num
  refine ⟨hC, u, z, v, hd, ?_, ?_, hv, ?_, hn⟩
  · simpa only [BoundedOddComponent.potential_ofSeed] using hu
  · simpa only [BoundedOddComponent.potential_ofSeed] using hz
  · simpa only [BoundedOddComponent.potential_ofSeed] using hp

end SquareIce.TorusLimit
