import SquareIce.DKKLM.Plane.EvenSpinFiniteEnergy
import SquareIce.DKKLM.Plane.SpinLimit
import SquareIce.TorusLimit.E8WindowAssociation

set_option autoImplicit false
set_option warningAsError true

/-!
# Association after fixing finitely many even spins

We apply the association inequality on the full E8 tori to clopen events
supported on finitely many even faces and pass the intersection
inequality to the plane spin law. This uses the even-spin part of
DKKLM, arXiv:2603.06268v1, Proposition 15.4 and Theorem 17.1(v).
-/

open scoped Classical Topology
open Filter MeasureTheory Set
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

open InfiniteVolume Entropy M7 Client Lemma18_5Transport ProjectedSignedLaw

private theorem e8Plane_decreasing_association
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    (J K : Finset Lattice) (hJ : ∀ z ∈ J, EvenFace z) (hK : ∀ z ∈ K, EvenFace z)
    (hj : Set.InjOn (vertexMod L) (↑J : Set Lattice)) (ξ : J → Bool)
    {A B : Set PlaneSpinState} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hA : ∀ s t, (∀ z ∈ K, planeSpin s z ≤ planeSpin t z) → t ∈ A → s ∈ A)
    (hB : ∀ s t, (∀ z ∈ K, planeSpin s z ≤ planeSpin t z) → t ∈ B → s ∈ B) :
    let μ : Measure PlaneSpinState := e8PlaneProbability L 1 le_rfl
    let E := planePatternCell J ξ
    μ.real (E ∩ A) * μ.real (E ∩ B) ≤ μ.real E * μ.real (E ∩ (A ∩ B)) := by
  let I := planeResidues L J
  have hsurj (v : I) : ∃ z ∈ J, vertexMod L z = v.1 := Finset.mem_image.mp v.2
  let θ (v : I) : Bool :=
    ξ ⟨Classical.choose (hsurj v), (Classical.choose_spec (hsurj v)).1⟩
  let R := residueReveal I (evenFace_mem_planeResidues hL hJ) θ
  have hθ (z : J) : θ ⟨vertexMod L z.1, mem_planeResidues L z.2⟩ = ξ z := by
    let v : I := ⟨vertexMod L z.1, mem_planeResidues L z.2⟩
    apply congrArg ξ
    apply Subtype.ext
    exact hj (Classical.choose_spec (hsurj v)).1 z.2 (Classical.choose_spec (hsurj v)).2
  have hE : toSpinState ⁻¹' R.event =
      (planeOfState : State L → PlaneSpinState) ⁻¹' planePatternCell J ξ := by
    rw [← residueCell_eq_preimage_reveal I (evenFace_mem_planeResidues hL hJ) θ]
    ext s
    change residueObservation I s = θ ↔ finitePlaneObservation J (planeOfState s) = ξ
    rw [finitePlaneObservation_planeOfState hL hJ]
    constructor
    · intro h
      funext z
      exact (congrFun h _).trans (hθ z)
    · intro h
      funext v
      obtain ⟨z, hz, hzv⟩ := hsurj v
      have hv : (⟨vertexMod L z, mem_planeResidues L hz⟩ : I) = v := Subtype.ext hzv
      rw [← hv]
      exact (congrFun h ⟨z, hz⟩).trans (hθ ⟨z, hz⟩).symm
  let lower (C : Set PlaneSpinState) : Set (TorusSignedState L) :=
    {s | ∃ t ∈ C, ∀ z ∈ K, s.1 (vertexMod L z) ≤ planeSpin t z}
  have hlower (C : Set PlaneSpinState) {s t : TorusSignedState L}
      (hst : EvenSignedLE s t) (ht : t ∈ lower C) : s ∈ lower C := by
    obtain ⟨a, ha, ht⟩ := ht
    refine ⟨a, ha, fun z hz => (hst.1 _ ?_).trans (ht z hz)⟩
    exact (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L z)).symm).mp (hK z hz)
  have hpre (C : Set PlaneSpinState)
      (hC : ∀ s t, (∀ z ∈ K, planeSpin s z ≤ planeSpin t z) → t ∈ C → s ∈ C) :
      e8SignedEvent (lower C) = (planeOfState : State L → PlaneSpinState) ⁻¹' C := by
    ext a
    change (∃ t ∈ C, ∀ z ∈ K, evenSpinRepresentative (torusSpin a.1) (vertexMod L z) ≤
      planeSpin t z) ↔ planeOfState a ∈ C
    have heq (z : Lattice) (hz : z ∈ K) :
        evenSpinRepresentative (torusSpin a.1) (vertexMod L z) = planeSpin (planeOfState a) z := by
      have he := (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L z)).symm).mp (hK z hz)
      rw [planeSpin_planeOfState hL (hK z hz) a]
      simp [evenSpinRepresentative, he, toSpinState]
    constructor
    · rintro ⟨t, ht, hle⟩
      exact hC _ _ (fun z hz => (heq z hz) ▸ hle z hz) ht
    · intro ha
      exact ⟨planeOfState a, ha, fun z hz => (heq z hz).le⟩
  let E := planePatternCell J ξ
  have hEm : MeasurableSet E := (isClopen_planePatternCell J ξ).1.measurableSet
  have h := e8PMF_reveal_decreasing_association hL 1 le_rfl R
    (A := lower A) (B := lower B) (fun ⦃s t⦄ hst ht => hlower A (s := s) (t := t) hst ht)
    (fun ⦃s t⦄ hst ht => hlower B (s := s) (t := t) hst ht)
  dsimp only at h
  rw [hE, hpre A hA, hpre B hB] at h
  change
    (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real (E ∩ A) *
        (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real (E ∩ B) ≤
      (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real E *
        (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real (E ∩ (A ∩ B))
  simpa only [e8Plane_measureReal 1 le_rfl E hEm,
    e8Plane_measureReal 1 le_rfl (E ∩ A) (hEm.inter hAm),
    e8Plane_measureReal 1 le_rfl (E ∩ B) (hEm.inter hBm),
    e8Plane_measureReal 1 le_rfl (E ∩ (A ∩ B)) (hEm.inter (hAm.inter hBm)),
    Set.preimage_inter] using h

private theorem planeSpinLaw_decreasing_association
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (J K : Finset Lattice) (hJ : ∀ z ∈ J, EvenFace z) (hK : ∀ z ∈ K, EvenFace z) (ξ : J → Bool)
    {A B : Set PlaneSpinState} (hAc : IsClopen A) (hBc : IsClopen B)
    (hA : ∀ s t, (∀ z ∈ K, planeSpin s z ≤ planeSpin t z) → t ∈ A → s ∈ A)
    (hB : ∀ s t, (∀ z ∈ K, planeSpin s z ≤ planeSpin t z) → t ∈ B → s ∈ B) :
    let μ : Measure PlaneSpinState := planeSpinLaw H.law
    let E := planePatternCell J ξ
    μ.real (E ∩ A) * μ.real (E ∩ B) ≤ μ.real E * μ.real (E ∩ (A ∩ B)) := by
  let E := planePatternCell J ξ
  have hE : IsClopen E := isClopen_planePatternCell J ξ
  have hlim (C : Set PlaneSpinState) (hC : IsClopen C) :=
    SquareIce.RaySpinka.LimitCoupling.tendsto_measureReal_of_isClopen
      (tendsto_e8Sequence_planeSpinLaw H U) hC
  apply le_of_tendsto_of_tendsto
    ((hlim _ (hE.inter hAc)).mul (hlim _ (hE.inter hBc)))
    ((hlim _ hE).mul (hlim _ (hE.inter (hAc.inter hBc))))
  filter_upwards [eventually_vertexMod_injOn J] with k hk
  exact e8Plane_decreasing_association (L := 2 * (k + 1)) (even_two_mul _) J K hJ hK hk ξ
    hAc.1.measurableSet hBc.1.measurableSet hA hB

/-- Clopen events increasing in the spins of one prescribed sign retain
positive association after fixing a finite pattern of even spins. -/
theorem planeSpinLaw_evenSpin_association
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (J K : Finset Lattice) (hJ : ∀ z ∈ J, EvenFace z) (hK : ∀ z ∈ K, EvenFace z) (ξ : J → Bool)
    (σ : Bool) {A B : Set PlaneSpinState} (hAc : IsClopen A) (hBc : IsClopen B)
    (hA : ∀ s t, (∀ z ∈ K, planeSpin s z = σ → planeSpin t z = σ) → s ∈ A → t ∈ A)
    (hB : ∀ s t, (∀ z ∈ K, planeSpin s z = σ → planeSpin t z = σ) → s ∈ B → t ∈ B) :
    let μ : Measure PlaneSpinState := planeSpinLaw H.law
    let E := planePatternCell J ξ
    μ.real (E ∩ A) * μ.real (E ∩ B) ≤ μ.real E * μ.real (E ∩ (A ∩ B)) := by
  let μ : Measure PlaneSpinState := planeSpinLaw H.law
  let E := planePatternCell J ξ
  change μ.real (E ∩ A) * μ.real (E ∩ B) ≤ μ.real E * μ.real (E ∩ (A ∩ B))
  cases σ
  · apply planeSpinLaw_decreasing_association H U J K hJ hK ξ hAc hBc
    · intro s t hle ht
      exact hA t s (fun z hz ht => Bool.eq_false_iff.mpr fun hs =>
        by
          have h := hle z hz
          rw [hs, ht] at h
          exact (by decide : ¬ (true ≤ false)) h) ht
    · intro s t hle ht
      exact hB t s (fun z hz ht => Bool.eq_false_iff.mpr fun hs =>
        by
          have h := hle z hz
          rw [hs, ht] at h
          exact (by decide : ¬ (true ≤ false)) h) ht
  · have hinc {s t : PlaneSpinState} (hle : ∀ z ∈ K, planeSpin s z ≤ planeSpin t z)
        (z : Lattice) (hz : z ∈ K) (hs : planeSpin s z = true) : planeSpin t z = true := by
      apply Bool.eq_true_of_true_le
      simpa only [hs] using hle z hz
    have h := planeSpinLaw_decreasing_association H U J K hJ hK ξ hAc.compl hBc.compl
      (fun s t hle ht hs => ht (hA s t (hinc hle) hs))
      (fun s t hle ht hs => ht (hB s t (hinc hle) hs))
    change μ.real (E ∩ Aᶜ) * μ.real (E ∩ Bᶜ) ≤ μ.real E * μ.real (E ∩ (Aᶜ ∩ Bᶜ)) at h
    have hcomp {C : Set PlaneSpinState} (hC : MeasurableSet C) :
        μ.real (E ∩ Cᶜ) = μ.real E - μ.real (E ∩ C) := by
      rw [← Set.sdiff_eq]
      linarith [measureReal_inter_add_sdiff (μ := μ) (s := E) hC]
    have hu : μ.real (E ∩ (A ∪ B)) =
        μ.real (E ∩ A) + μ.real (E ∩ B) - μ.real (E ∩ (A ∩ B)) := by
      have hE : MeasurableSet E := (isClopen_planePatternCell J ξ).1.measurableSet
      rw [Set.inter_union_distrib_left]
      have ht := measureReal_union_add_inter (μ := μ) (s := E ∩ A) (hE.inter hBc.1.measurableSet)
      rw [show (E ∩ A) ∩ (E ∩ B) = E ∩ (A ∩ B) by ext; simp only [mem_inter_iff]; tauto] at ht
      linarith
    rw [← Set.compl_union, hcomp hAc.1.measurableSet, hcomp hBc.1.measurableSet,
      hcomp (hAc.1.measurableSet.union hBc.1.measurableSet), hu] at h
    nlinarith only [h]

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
