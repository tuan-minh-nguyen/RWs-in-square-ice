import SquareIce.DCKMO.Strip.CappedCrossing
import SquareIce.DCKMO.Circuit.SliceObservation
import SquareIce.SixVertex.Cylinder.DomainProduct

/-!
# The upper probability bound on a fixed cylinder exterior

For the upper bound of DCKMO Lemma 4.5, we apply the strip comparison
inside each selected planar component. The conditional cylinder law
then gives a power with exponent equal to the number of components.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SquareIce InfiniteVolume
open SquareIce.Environment.Torus.SixVertexRowTrace
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.AbsoluteCrossingSelection SquareIce.DCKMOStripBoundary
open scoped Classical

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- On a fixed exterior, planar identifications of the selected component
laws with capped traces give the product bound for the required crossings. -/
theorem conditionedCylinderHeights_middleStrip_probability_le_pow {N m k n : ℕ}
    (hhalf : 2 * k = N + 1) (a : ℤ) (D : Finset (Fin (N + 1) × Fin (m + 1)))
    {ξ : Fin (N + 1) → Fin (m + 1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k a)
    (J : Finset (cylinderFaceGraph D).ConnectedComponent)
    (P : (Fin (N + 1) → Fin (m + 1) → ℤ) → Prop)
    (Q : ∀ c : (cylinderFaceGraph D).ConnectedComponent, (c.supp → ℤ) → Prop)
    (hP : ∀ f ∈ conditionedCylinderHeights N m k a D ξ,
      P f → ∀ c ∈ J, Q c (fun x => f x.1.1.1 x.1.1.2))
    (hn : 0 < n) {u v : ℤ} (huv : u < v) {cap level : ℤ} (hcap : Even cap) (hlevel : 0 < level)
    (I : Set ℤ) {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (hplanar : ∀ c ∈ J,
      ∃ (V : Set Lattice) (_ : V ⊆ rectangularPrimalCells u v 0 (3 * n))
        (trace : generatedFaceDomain V → ℤ)
        (e : (cylinderComponentHeights N m k a D ξ c) ≃
          ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) trace),
        (∀ x ∈ generatedFaceBoundary V, trace x ≤ cap) ∧
        ∀ f, Q c f.1 → Crossing {x : generatedFaceDomain V | (n : ℤ) ≤ x.1.2 ∧ x.1.2 ≤ 2 * (n : ℤ)}
          {x | x.1.2 = (n : ℤ) ∧ x.1.1 ∈ I} {x | x.1.2 = 2 * (n : ℤ)} (planarGraph _).Adj
          (fun x => level + 2 + cap ≤ (e f).1 x)) :
    let E := conditionedCylinderHeights N m k a D ξ
    ((E.filter P).card : ℝ) / E.card ≤
      (2 * (ν : Measure (StripHeights (flatStripReference (3 * n)))).real
        (middleStripVerticalEvent I level)) ^ J.card := by
  apply conditionedCylinderHeights_probability_le_pow hhalf a D hξ J P Q hP
  intro c hc
  obtain ⟨V, hV, trace, e, hB, hcross⟩ := hplanar c hc
  let A := cylinderComponentHeights N m k a D ξ c
  let G := generatedFaceDomain V
  have hG : G ⊆ stripRectangle u v (3 * n) :=
    (generatedFaceDomain_mono hV).trans (le_of_eq (generatedFaceDomain_rectangle_eq (n := 3 * n) huv (by omega)))
  let _ : Fintype G := (((Set.finite_Icc u v).prod (Set.finite_Icc (0 : ℤ) (3 * n : ℕ))).subset hG).fintype
  let H := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) trace
  let _ : Finite H := Finite.of_equiv A e
  let _ : Nonempty ↥A := by
    obtain ⟨f, hf⟩ := cylinderComponentHeights_nonempty a D hξ c
    exact ⟨⟨f, hf⟩⟩
  let _ : Nonempty H := Nonempty.map e inferInstance
  let B (g : H) := Crossing {x : G | (n : ℤ) ≤ x.1.2 ∧ x.1.2 ≤ 2 * (n : ℤ)}
    {x | x.1.2 = (n : ℤ) ∧ x.1.1 ∈ I} {x | x.1.2 = 2 * (n : ℤ)} (planarGraph G).Adj
    (fun x => level + 2 + cap ≤ g.1 x)
  let e' : (A.filter (Q c) : Finset _) → {g : H // B g} := fun f =>
    ⟨e ⟨f.1, (Finset.mem_filter.mp f.2).1⟩, hcross _ (Finset.mem_filter.mp f.2).2⟩
  have he' : Function.Injective e' := by
    intro f g h
    have he := e.injective (congrArg (fun z : {g : H // B g} => z.1) h)
    exact Subtype.ext (congrArg (fun z : A => z.1) he)
  have hcount : (Nat.card (A.filter (Q c) : Finset _) : ℝ) ≤ Nat.card {g : H // B g} := by
    exact_mod_cast Nat.card_le_card_of_injective e' he'
  have hmass : ((A.filter (Q c)).card : ℝ) / A.card ≤ finiteUniformMass B := by
    unfold finiteUniformMass
    rw [← Nat.card_congr e]
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at hcount ⊢
    exact div_le_div_of_nonneg_right hcount (by positivity)
  exact hmass.trans (cappedExactBoundary_middleStrip_crossing_le hn huv hV trace
    hcap hlevel hB I hφ hν)

/-- We average the upper bound over the exterior traces of the selected
domains in DCKMO Lemma 4.5. Each trace must determine the unobserved faces
and preserve the low crossings on the whole conditional ensemble. -/
theorem conditionedCylinderHeights_count_upper_of_stable_exterior {N m k : ℕ}
    (a : ℤ) (D : Finset (Fin (N + 1) × Fin (m + 1))) (ξ : Fin (N + 1) → Fin (m + 1) → ℤ)
    (ridge fence : (Fin (N + 1) → Fin (m + 1) → ℤ) → Prop)
    (interior : (Fin (N + 1) → Fin (m + 1) → ℤ) → Finset (Fin (N + 1) × Fin (m + 1)))
    {p : ℝ} :
    let C := conditionedCylinderHeights N m k a D ξ
    (∀ η ∈ C.filter fence, interior η ⊆ D) →
    (∀ η ∈ C.filter fence, ∀ f ∈ conditionedCylinderHeights N m k a (interior η) η,
      fence f ∧ interior f = interior η) →
    (∀ η ∈ C.filter fence, let E := conditionedCylinderHeights N m k a (interior η) η
      ((E.filter ridge).card : ℝ) / E.card ≤ p) →
    ((C.filter (fun f => ridge f ∧ fence f)).card : ℝ) ≤ p * ((C.filter fence).card : ℝ) := by
  intro C hsub hstable hlocal
  let F := C.filter fence
  let G := C.filter (fun f => ridge f ∧ fence f)
  let observe (f : Fin (N + 1) → Fin (m + 1) → ℤ) :=
    (interior f, fun v : Fin (N + 1) × Fin (m + 1) => if v ∈ interior f then 0 else f v.1 v.2)
  let I := F.image observe
  have hFc := Finset.card_eq_sum_card_image observe F
  have hGc : G.card = ∑ i ∈ I, (G.filter fun f => observe f = i).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro f hf
    have hf' := Finset.mem_filter.mp hf
    exact Finset.mem_image_of_mem observe (Finset.mem_filter.mpr ⟨hf'.1, hf'.2.2⟩ : f ∈ F)
  have hbound (i) (hi : i ∈ I) : ((G.filter fun f => observe f = i).card : ℝ) ≤
      p * ((F.filter fun f => observe f = i).card : ℝ) := by
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hi
    have hηC : η ∈ C := (Finset.mem_filter.mp hη).1
    let E := conditionedCylinderHeights N m k a (interior η) η
    have hE : (C.filter fun f => ∀ v ∉ interior η, f v.1 v.2 = η v.1 v.2) = E :=
      conditionedCylinderHeights_filter_eq_of_subset a (hsub η hη) hηC
    have hF : (F.filter fun f => observe f = observe η) = E := by
      rw [← hE]
      ext f
      simp only [F, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hf, _⟩, ho⟩
        have hd : interior f = interior η := congrArg Prod.fst ho
        refine ⟨hf, fun v hv => ?_⟩
        have h := congrFun (congrArg Prod.snd ho) v
        simpa only [observe, hd, if_neg hv] using h
      · rintro ⟨hf, hfix⟩
        have hmem : f ∈ E := by
          rw [← hE]
          exact Finset.mem_filter.mpr ⟨hf, hfix⟩
        obtain ⟨hfence, hd⟩ := hstable η hη f hmem
        refine ⟨⟨hf, hfence⟩, Prod.ext hd ?_⟩
        funext v
        by_cases hv : v ∈ interior η
        · simp only [observe, hd, if_pos hv]
        · simp only [observe, hd, if_neg hv, hfix v hv]
    have hG : (G.filter fun f => observe f = observe η) = E.filter ridge := by
      rw [← hF]
      ext f
      simp only [F, G, Finset.mem_filter]
      exact ⟨fun h => ⟨⟨⟨h.1.1, h.1.2.2⟩, h.2⟩, h.1.2.1⟩,
        fun h => ⟨⟨h.1.1.1, h.2, h.1.1.2⟩, h.1.2⟩⟩
    have hηE : η ∈ E := hE ▸ Finset.mem_filter.mpr ⟨hηC, fun _ _ => rfl⟩
    have hcard : 0 < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨η, hηE⟩
    rw [hF, hG]
    exact (div_le_iff₀ hcard).mp (hlocal η hη)
  change (G.card : ℝ) ≤ p * (F.card : ℝ)
  rw [hFc, hGc, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum hbound

/-- We average the high-crossing bound over the exact observation of
paths above the cap. All heights with the same exterior keep the same
observation and the same event specified by that observation. -/
theorem conditionedCylinderHeights_count_upper_of_superlevelObservation {N m k : ℕ}
    (a : ℤ) (D : Finset (Fin (N + 1) × Fin (m + 1))) (ξ : Fin (N + 1) → Fin (m + 1) → ℤ)
    (starts : Set D) (cap : ℤ) (safe : (D → Option ℤ) → Prop)
    (ridge : (Fin (N + 1) → Fin (m + 1) → ℤ) → Prop) {p : ℝ} :
    let C := conditionedCylinderHeights N m k a D ξ
    let F f := safe (cylinderSuperlevelObservation D starts cap f)
    (∀ η ∈ C.filter F, let E := conditionedCylinderHeights N m k a (cylinderSuperlevelInterior D starts cap η) η
      ((E.filter ridge).card : ℝ) / E.card ≤ p) →
    ((C.filter (fun f => ridge f ∧ F f)).card : ℝ) ≤ p * ((C.filter F).card : ℝ) := by
  intro C F hlocal
  apply conditionedCylinderHeights_count_upper_of_stable_exterior a D ξ ridge F
    (cylinderSuperlevelInterior D starts cap) (fun η _ => cylinderSuperlevelInterior_subset D starts cap η)
    _ hlocal
  intro η hη f hf
  have hηC := (Finset.mem_filter.mp hη).1
  have hf' := (conditionedCylinderHeights_filter_superlevelObservation a D starts cap hηC).symm ▸ hf
  have h := (Finset.mem_filter.mp hf').2
  refine ⟨?_, cylinderSuperlevelInterior_eq_of_observation_eq h⟩
  change safe (cylinderSuperlevelObservation D starts cap f)
  rw [h]
  exact (Finset.mem_filter.mp hη).2

end SquareIce.RaySpinka.DCKMOBoundaryPushing
