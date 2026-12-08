import SquareIce.Components.LocalHeight
import SquareIce.Components.ActualComponentLocality
import SquareIce.Components.ActualContinuousCircuitDefect
import SquareIce.TorusLimit.PlanarLocality
import SquareIce.TorusLimit.PolarGeometry

/-!
# Local reconstruction inside a protective circuit

We recover the protective event from a finite set of arrows. Inside its
inner circuit the same arrows give the planar component, its fill and its
finitely supported potential, with the sign chosen by the external boundary.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Metric MeasureTheory
open scoped BigOperators

namespace SquareIce.TorusLimit

open InfiniteVolume Components ComponentBandBridge.O3LocalDependence

noncomputable section

private theorem closedBall_subset_boundedComplementInterior_of_annulus
    {P : Pick.LatticePolygon} {center : ℝ × ℝ} {s r R : ℝ}
    (hann : P.boundary ⊆ realSquareAnnulus center r R)
    (hin : center ∈ boundedComplementInterior P) (hs : 0 ≤ s) (hsr : s ≤ r) :
    closedBall center s ⊆ boundedComplementInterior P := by
  have hsub : closedBall center s ⊆ P.boundaryᶜ := by
    intro p hp hb
    have hlt : r < dist p center := (hann hb).1
    exact (not_lt_of_ge ((mem_closedBall.mp hp).trans hsr)) hlt
  have hcc := (convex_closedBall center s).isPreconnected.subset_connectedComponentIn
    (mem_closedBall_self hs) hsub
  intro q hq
  refine ⟨hsub hq, ?_⟩
  rw [← connectedComponentIn_eq (hcc hq)]
  exact hin.2

/-- On a centred box the local arrows determine the height up to one even
additive constant. -/
private theorem height_eq_sub_even_of_arrow_agreement {ω η : Environment}
    {center : Lattice} {n : ℕ}
    (h : ∀ z ∈ centeredFaceBox center n, ∀ i, arrow i ω z = arrow i η z) :
    ∃ c : ℤ, Even c ∧ ∀ z ∈ centeredFaceBox center n,
      normalizedHeight ω z = normalizedHeight η z - c := by
  refine ⟨normalizedHeight η center - normalizedHeight ω center, ?_, ?_⟩
  · exact even_iff_two_dvd.mpr
      ((normalizedHeight_modEq_two ω center).trans (normalizedHeight_modEq_two η center).symm).dvd
  · intro z hz
    have hb := mem_centeredFaceBox.mp hz
    have heq := normalizedHeight_sub_eq_of_centeredArrowAgreement center
      (fun x hx hy => by
        have hm := mem_centeredFaceBox.mpr ⟨abs_le.mp hx, abs_le.mp hy⟩
        exact ⟨h x hm 0, h x hm 1⟩) z (abs_le.mpr hb.1) (abs_le.mpr hb.2)
    omega

private theorem evenSpin_eq_mul_of_height_agreement {h g : Lattice → ℤ}
    {center : Lattice} {n : ℕ} {c : ℤ} (hc : Even c)
    (hh : ∀ z ∈ centeredFaceBox center n, h z = g z - c) :
    ∀ z ∈ centeredFaceBox center n, evenSpin g z = signPow (c / 2) * evenSpin h z := by
  intro z hz
  have he : evenSpin h z = signPow (c / 2) * evenSpin g z := by
    unfold evenSpin
    rw [hh z hz]
    exact evenSpin_sub_even g c hc z
  rw [he, ← mul_assoc, signPow_sq, one_mul]

/-- The two possible sign orders of the pair in the real annulus. -/
def protectiveEvent (center : Lattice) (r R : ℝ) : Set Environment :=
  {ω | actualContinuousNestedCircuit ω (Pick.toReal center) r R 1 (-1) ∨
    actualContinuousNestedCircuit ω (Pick.toReal center) r R (-1) 1}

theorem measurableSet_protectiveEvent (center : Lattice) (r R : ℝ) :
    MeasurableSet (protectiveEvent center r R) :=
  (measurableSet_actualContinuousNestedCircuit (Pick.toReal center) r R 1 (-1)).union
    (measurableSet_actualContinuousNestedCircuit (Pick.toReal center) r R (-1) 1)

private theorem continuousNestedCircuit_of_spin_mul
    {h g : Lattice → ℤ} {center : Lattice} {r R : ℝ} {a s t : ℤ}
    (hR : 0 ≤ R) (A : continuousNestedCircuit h (Pick.toReal center) r R s t)
    (hspin : ∀ z ∈ centeredFaceBox center ⌊R⌋₊, evenSpin g z = a * evenSpin h z) :
    continuousNestedCircuit g (Pick.toReal center) r R (a * s) (a * t) := by
  obtain ⟨γ, δ, hγ, hδ, O, I, ho, hi, hd, hc, hn⟩ := A
  have hlocal {κ : ℤ} {γ' : List Lattice} (C : SignedAgreementCircuit h κ γ')
      (hC : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus (Pick.toReal center) r R)
      (z : Lattice) (hz : z ∈ γ') : evenSpin g z = a * evenSpin h z := by
    have hzA := hC (DKKLMAuxiliary.toReal_mem_agreementCircuitPolygon_boundary_of_mem C hz)
    have hdist : dist (Pick.toReal z) (Pick.toReal center) ≤ R := hzA.2
    rw [dist_toReal_eq_latticeRadius] at hdist
    exact hspin z (mem_centeredFaceBox_of_latticeRadius_le ((Nat.le_floor_iff hR).mpr hdist))
  exact ⟨γ, δ, hγ, hδ, signedAgreementCircuit_of_spin_mul_on_vertices O (hlocal O ho),
    signedAgreementCircuit_of_spin_mul_on_vertices I (hlocal I hi), ho, hi, hd, hc, hn⟩

private theorem mem_protectiveEvent_of_arrow_agreement
    {ω η : Environment} {center : Lattice} {r R : ℝ} (hR : 0 ≤ R)
    (h : ∀ z ∈ centeredFaceBox center ⌊R⌋₊, ∀ i, arrow i ω z = arrow i η z)
    (hp : ω ∈ protectiveEvent center r R) : η ∈ protectiveEvent center r R := by
  obtain ⟨c, hc, hh⟩ := height_eq_sub_even_of_arrow_agreement h
  have hspin := evenSpin_eq_mul_of_height_agreement hc hh
  change continuousNestedCircuit (normalizedHeight η) (Pick.toReal center) r R 1 (-1) ∨
    continuousNestedCircuit (normalizedHeight η) (Pick.toReal center) r R (-1) 1
  rcases hp with A | A <;> rcases signPow_eq_or (c / 2) with hsign | hsign
  · exact Or.inl (by simpa only [hsign, one_mul] using
      continuousNestedCircuit_of_spin_mul hR A hspin)
  · exact Or.inr (by simpa only [hsign, mul_one, neg_mul_neg] using
      continuousNestedCircuit_of_spin_mul hR A hspin)
  · exact Or.inr (by simpa only [hsign, one_mul] using
      continuousNestedCircuit_of_spin_mul hR A hspin)
  · exact Or.inl (by simpa only [hsign, mul_one, neg_mul_neg] using
      continuousNestedCircuit_of_spin_mul hR A hspin)

/-- The finite record determines the event on the whole real annulus,
including the support of every circuit edge. -/
theorem mem_protectiveEvent_iff_of_arrow_agreement
    {ω η : Environment} {center : Lattice} {r R : ℝ} (hR : 0 ≤ R)
    (h : ∀ z ∈ centeredFaceBox center ⌊R⌋₊, ∀ i, arrow i ω z = arrow i η z) :
    ω ∈ protectiveEvent center r R ↔ η ∈ protectiveEvent center r R :=
  ⟨mem_protectiveEvent_of_arrow_agreement hR h,
    mem_protectiveEvent_of_arrow_agreement hR (fun z hz i => (h z hz i).symm)⟩

private theorem mem_centeredFaceBox_add_one_of_adjacent
    {a u v : Lattice} {n : ℕ} (hv : v ∈ centeredFaceBox a n) (huv : Adjacent u v) :
    u ∈ centeredFaceBox a (n + 1) := by
  rw [mem_centeredFaceBox] at hv ⊢
  rcases huv with h | h | h | h <;>
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h <;>
    push_cast <;> omega

private theorem componentPotential_eq_mul_of_local_spins
    {h g : Lattice → ℤ} {v : Lattice} {a : ℤ}
    (hf : (complementComponent h v).Finite) (hg : (complementComponent g v).Finite)
    (hcomp : complementComponent g v = complementComponent h v)
    (hspin : ∀ {u w : Lattice}, Adjacent u w → w ∈ complementComponent h v →
      evenSpin g u = a * evenSpin h u) :
    componentPotential g v hg = fun z => a * componentPotential h v hf z := by
  apply finiteSupported_primitive_unique (componentPotential_gradient g v hg)
  · intro u w huw
    rw [hcomp, componentForm_adjacent_eq_mul_of_spin_mul hspin huw]
    change a * componentPotential h v hf w - a * componentPotential h v hf u = _
    rw [← mul_sub, componentPotential_gradient h v hf huw]
  · exact componentPotential_finite g v hg
  · apply (componentPotential_finite h v hf).subset
    intro z hz
    contrapose! hz
    simp only [Function.mem_support, not_ne_iff] at hz ⊢
    rw [hz, mul_zero]

/-- A common arrow record identifies the component and its absolute potential
at every face on the inner side of the protective circuit. Its filled region
and its radius `1 + diam` are consequently identical. -/
theorem planarComponent_and_absPotential_eq_of_protective_arrow_agreement
    {ω η : Environment} {center v : Lattice} {s r R : ℝ}
    (hv : OddFace v) (hvs : Pick.toReal v ∈ closedBall (Pick.toReal center) s)
    (hs : 0 ≤ s) (hsr : s ≤ r) (hR : 0 ≤ R)
    (hω : ω ∈ protectiveEvent center r R)
    (hobs : ∀ z ∈ centeredFaceBox center (⌊R⌋₊ + 1), ∀ i, arrow i ω z = arrow i η z) :
    let h := normalizedHeight ω
    let g := normalizedHeight η
    ∃ (hf : (complementComponent h v).Finite) (hg : (complementComponent g v).Finite),
      connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal v) =
        connectedComponentIn (embeddedAgreementEdges g)ᶜ (Pick.toReal v) ∧
      ∀ z, |componentPotential h v hf z| = |componentPotential g v hg z| := by
  let h := normalizedHeight ω
  let g := normalizedHeight η
  let n := ⌊R⌋₊
  obtain ⟨κ, γ, C, hboundary, hin⟩ :
      ∃ (κ : ℤ) (γ : List Lattice) (C : SignedAgreementCircuit h κ γ),
        (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus (Pick.toReal center) r R ∧
        Pick.toReal center ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
    rcases hω with A | A
    · obtain ⟨_, γ, _, _, _, C, _, hboundary, _, hin, _⟩ := A
      exact ⟨-1, γ, C, hboundary, hin⟩
    · obtain ⟨_, γ, _, _, _, C, _, hboundary, _, hin, _⟩ := A
      exact ⟨1, γ, C, hboundary, hin⟩
  have hvertex {u : Lattice} (hu : u ∈ γ) : u ∈ centeredFaceBox center n := by
    have hm := hboundary (DKKLMAuxiliary.toReal_mem_agreementCircuitPolygon_boundary_of_mem C hu)
    have hdist : dist (Pick.toReal u) (Pick.toReal center) ≤ R := hm.2
    rw [dist_toReal_eq_latticeRadius] at hdist
    exact mem_centeredFaceBox_of_latticeRadius_le ((Nat.le_floor_iff hR).mpr hdist)
  have hann : CircuitInAnnulus center 0 n γ :=
    List.forall_iff_forall_mem.mpr (fun u hu => ⟨hvertex hu, Nat.zero_le _⟩)
  obtain ⟨c, hc, hh⟩ := height_eq_sub_even_of_arrow_agreement hobs
  let k : Lattice → ℤ := fun z => g z - c
  have hmem {u : Lattice} (hu : u ∈ γ) : u ∈ centeredFaceBox center (n + 1) := by
    have hx := hvertex hu
    rw [mem_centeredFaceBox] at hx ⊢
    push_cast
    omega
  have C' : SignedAgreementCircuit k κ γ := by
    simpa only [one_mul] using signedAgreementCircuit_of_spin_mul_on_vertices (a := 1) C
      (k := k) (fun z hz => by
        simp only [one_mul, evenSpin]
        exact congrArg (fun j : ℤ => signPow (j / 2)) (hh z (hmem hz)).symm)
  have hvC := closedBall_subset_boundedComplementInterior_of_annulus hboundary hin hs hsr hvs
  have hvC' : Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon C') := hvC
  have hsub : connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal v) ⊆
      closedBall (Pick.toReal center) (n : ℝ) :=
    (subset_filledPlanarRegion _).trans
      (filledPlanarComponent_subset_closedBall_of_insideAgreementCircuit C hann hvC)
  have hsub' : connectedComponentIn (embeddedAgreementEdges k)ᶜ (Pick.toReal v) ⊆
      closedBall (Pick.toReal center) (n : ℝ) :=
    (subset_filledPlanarRegion _).trans
      (filledPlanarComponent_subset_closedBall_of_insideAgreementCircuit C' hann hvC')
  have hgraph : embeddedAgreementEdges k = embeddedAgreementEdges g :=
    embeddedAgreementEdges_sub_even hc
  have hplane :
      connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal v) =
        connectedComponentIn (embeddedAgreementEdges g)ᶜ (Pick.toReal v) := by
    rw [← hgraph]
    exact planarComponent_eq_of_agree_on_closedBall hv hsub hsub' hh
  have hcomp : complementComponent g v = complementComponent h v := by
    ext z
    by_cases hz : OddFace z
    · rw [mem_complementComponent_iff_toReal_mem_planarComponent hv hz,
        mem_complementComponent_iff_toReal_mem_planarComponent hv hz, hplane]
    · exact iff_of_false
        (fun hm => hz (oddFace_of_mem_complementComponent hv hm))
        (fun hm => hz (oddFace_of_mem_complementComponent hv hm))
  have hf := finite_complementComponent_of_isBounded_planar hv (isBounded_closedBall.subset hsub)
  have hg : (complementComponent g v).Finite := by rwa [hcomp]
  refine ⟨hf, hg, hplane, fun z => ?_⟩
  have hspin : ∀ {u w : Lattice}, Adjacent u w → w ∈ complementComponent h v →
      evenSpin g u = signPow (c / 2) * evenSpin h u := by
    intro u w huw hw
    have hwball := hsub (toReal_mem_planarComponent_of_mem_complementComponent hv hw)
    have hradius : latticeRadius center w ≤ n := by
      rw [mem_closedBall, dist_toReal_eq_latticeRadius] at hwball
      exact_mod_cast hwball
    have hu := mem_centeredFaceBox_add_one_of_adjacent
      (mem_centeredFaceBox_of_latticeRadius_le hradius) huw
    exact evenSpin_eq_mul_of_height_agreement hc hh u hu
  change |componentPotential h v hf z| = |componentPotential g v hg z|
  rw [componentPotential_eq_mul_of_local_spins hf hg hcomp hspin]
  rcases signPow_eq_or (c / 2) with ha | ha <;> simp [ha]

end
end SquareIce.TorusLimit
