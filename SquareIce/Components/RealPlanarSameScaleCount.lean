import SquareIce.Components.Moments.PhysicalCountMoments
import SquareIce.Components.Crossings.PhysicalOrderedFamily
import SquareIce.TorusLimit.PlanarDualRadius

/-!
# Uniform counts at the radius of the filled planar region

The exact planar-radius band uses the same component classes as a
shifted lattice radius band. Using the native exterior circuits,
we compare its count with ordered crossings of the four rectangles.
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set
open scoped ENNReal Classical BigOperators
open SquareIce.OrderedRectangleCrossings
open SquareIce.Analysis.O2NativeCelwideTwoCircuit

namespace SquareIce.TorusLimit

open InfiniteVolume Components O1PhysicalNesting

noncomputable section

private def activeOddSeeds (h : Lattice → ℤ) (x : Lattice) (r R : ℝ) : Finset Lattice :=
  (rootedSeedCandidates x R).filter (fun a => RootedActive h a x r R)

private def activeComponentSets (h : Lattice → ℤ) (x : Lattice) (r R : ℝ) :
    Finset (Set Lattice) :=
  (activeOddSeeds h x r R).image (complementComponent h)

private theorem card_activeComponentSets (h : Lattice → ℤ) (x : Lattice) (r R : ℝ) :
    (activeComponentSets h x r R).card = rootedShellCount h (rootedSeedCandidates x R) x r R := by
  let s := rootedSeedCandidates x R
  let T := {c : RootedComponentClass h s // RootedClassActive h s c x r R}
  let f : T → ↥(activeComponentSets h x r R) := fun c =>
    ⟨complementComponent h (rootedClassRepresentative c.1),
      Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨(Quotient.out c.1).2, c.2⟩, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro c d hcd
    have hc : complementComponent h (rootedClassRepresentative c.1) =
        complementComponent h (rootedClassRepresentative d.1) := congrArg Subtype.val hcd
    apply Subtype.ext
    rw [← Quotient.out_eq c.1, ← Quotient.out_eq d.1]
    exact Quotient.sound hc
  have hsurj : Function.Surjective f := by
    intro C
    obtain ⟨a, ha, hC⟩ := Finset.mem_image.mp C.2
    obtain ⟨has, ha⟩ := Finset.mem_filter.mp ha
    let a' : ↥s := ⟨a, has⟩
    refine ⟨⟨Quotient.mk (rootedSeedSetoid h s) a', (rootedClassActive_mk a' x r R).mpr ha⟩, ?_⟩
    apply Subtype.ext
    exact (rootedClassRepresentative_mk_component a').trans hC
  unfold rootedShellCount
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

private lemma mem_activeComponentSets_of_rootedActive {h : Lattice → ℤ} {a x : Lattice}
    (ha : OddFace a) {r R : ℝ} (hact : RootedActive h a x r R) :
    complementComponent h a ∈ activeComponentSets h x r R := by
  obtain ⟨hC, hp, _, hr⟩ := rootedActive_iff.mp hact
  have hbox := seed_mem_centeredFaceBox_of_active_of_dualRadius_le
    (n := ⌈R - 1⌉₊) ha hC hp (by linarith [Nat.le_ceil (R - 1)])
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
    ⟨mem_rootedSeedCandidates.mpr ⟨hbox, ha⟩, hact⟩, rfl⟩

/-- The shifted lattice interval tests precisely the radius of the filled
planar region. -/
theorem rootedActive_shift_iff_planar {h : Lattice → ℤ} {a x : Lattice}
    (ha : OddFace a) (t : ℝ) :
    RootedActive h a x (t - 2) (2 * t - 2) ↔
      ∃ hC : (complementComponent h a).Finite,
        componentPotential h a hC x ≠ 0 ∧
        let r := 1 + Metric.diam (filledPlanarRegion
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal a)))
        t < r ∧ r ≤ 2 * t := by
  rw [rootedActive_iff]
  constructor
  · rintro ⟨hC, hp, hlo, hup⟩
    refine ⟨hC, hp, ?_⟩
    dsimp only
    rw [filledPlanarComponent_radius_eq_dualRadius_add_two ha hC]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hC, hp, hR⟩
    dsimp only at hR
    rw [filledPlanarComponent_radius_eq_dualRadius_add_two ha hC] at hR
    exact ⟨hC, hp, by linarith [hR.1], by linarith [hR.2]⟩

/-- The duplicate-free count with nonzero potential at the observation face
and filled planar radius in `(t, 2t]`. -/
def planarSameScaleCount (h : Lattice → ℤ) (x : Lattice) (t : ℝ) : ℕ :=
  rootedShellCount h (rootedSeedCandidates x (2 * t - 2)) x (t - 2) (2 * t - 2)

theorem measurable_planarSameScaleCount (x : Lattice) (t : ℝ) :
    Measurable (fun ω : Environment => planarSameScaleCount (normalizedHeight ω) x t) := by
  apply measurable_rootedShellCount
  exact fun a ha => (mem_rootedSeedCandidates.mp ha).2

private def boundedOddComponentOfActiveSeed {h : Lattice → ℤ} {x : Lattice} {r R : ℝ}
    (a : ↥(activeOddSeeds h x r R)) : Comp h := by
  have ha : a.1 ∈ (rootedSeedCandidates x R).filter (fun v => RootedActive h v x r R) :=
    a.2
  exact BoundedOddComponent.ofSeed a.1
    (mem_rootedSeedCandidates.mp (Finset.mem_filter.mp ha).1).2
    (Classical.choose (rootedActive_iff.mp (Finset.mem_filter.mp ha).2))

private def physicalComponentBand (h : Lattice → ℤ) (x : Lattice) (r R : ℝ) :
    Finset (Comp h) :=
  (activeOddSeeds h x r R).attach.image boundedOddComponentOfActiveSeed

private theorem physicalComponentBand_card (h : Lattice → ℤ) (x : Lattice) (r R : ℝ) :
    (physicalComponentBand h x r R).card =
      rootedShellCount h (rootedSeedCandidates x R) x r R := by
  have himage : (physicalComponentBand h x r R).image (fun C => C.1) =
      activeComponentSets h x r R := by
    unfold physicalComponentBand
    rw [Finset.image_image]
    change (activeOddSeeds h x r R).attach.image
        ((complementComponent h) ∘
          (Subtype.val : ↥(activeOddSeeds h x r R) → Lattice)) =
      (activeOddSeeds h x r R).image (complementComponent h)
    rw [← Finset.image_image, Finset.attach_image_val]
  rw [← card_activeComponentSets h x r R, ← himage]
  exact (Finset.card_image_of_injective _
    (show Function.Injective (fun C : Comp h => C.1) from Subtype.val_injective)).symm

private theorem physicalComponentBand_mem_iff {h : Lattice → ℤ}
    (E : ∀ C : Comp h, NativeExteriorEnclosure C)
    (x : Lattice) (r R : ℝ) (C : Comp h) :
    C ∈ physicalComponentBand h x r R ↔
      (physicalGeometry E).Active C x ∧
        r < (physicalGeometry E).radius C ∧ (physicalGeometry E).radius C ≤ R := by
  unfold physicalComponentBand
  constructor
  · intro hC
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
    have ha : a.1 ∈ (rootedSeedCandidates x R).filter (fun v => RootedActive h v x r R) :=
      a.2
    have hoa := (mem_rootedSeedCandidates.mp (Finset.mem_filter.mp ha).1).2
    obtain ⟨hf, hp, hlo, hup⟩ := rootedActive_iff.mp (Finset.mem_filter.mp ha).2
    let C := BoundedOddComponent.ofSeed a.1 hoa hf
    change C.potential x ≠ 0 ∧ r < (physicalGeometry E).radius C ∧
      (physicalGeometry E).radius C ≤ R
    have hrad : (physicalGeometry E).radius C = dualRadius h a.1 hf := by
      change 1 + Metric.diam (integerToPlane '' C.fill) =
        1 + Metric.diam (integerToPlane '' dualFill h a.1 hf)
      exact congrArg (fun S : Set Lattice => 1 + Metric.diam (integerToPlane '' S))
        (BoundedOddComponent.fill_ofSeed a.1 hoa hf)
    have hpot := BoundedOddComponent.potential_ofSeed a.1 hoa hf x
    change C.potential x = _ at hpot
    rw [hpot, hrad]
    exact ⟨hp, hlo, hup⟩
  · rintro ⟨hp, hlo, hup⟩
    have hoa : OddFace C.representative := C.2.2.choose_spec.1
    have hR : dualRadius h C.representative C.finite_complementComponent_representative ≤ R :=
      hup
    have hact : RootedActive h C.representative x r R :=
      rootedActive_iff.mpr ⟨C.finite_complementComponent_representative, hp, hlo, hR⟩
    have hbox : C.representative ∈ centeredFaceBox x ⌈R - 1⌉₊ :=
      seed_mem_centeredFaceBox_of_active_of_dualRadius_le hoa
        C.finite_complementComponent_representative hp
        (by linarith [Nat.le_ceil (R - 1)])
    let a : ↥(activeOddSeeds h x r R) := ⟨C.representative,
      Finset.mem_filter.mpr ⟨mem_rootedSeedCandidates.mpr ⟨hbox, hoa⟩, hact⟩⟩
    refine Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    exact C.complementComponent_representative

/-- Every active component at the real planar radius supplies one crossing
in a common manuscript rectangle. -/
theorem planarSameScaleCount_orderedCrossingFamily
    {ω : Environment}
    (E : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
    (N : DKKLMInput (physicalGeometry E)) (x : Lattice) {t : ℝ} (ht : 32 ≤ t) :
    ∃ (d : Fin 4) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
      HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
        (planarSameScaleCount (normalizedHeight ω) x t) := by
  let G := physicalGeometry E
  let s := physicalComponentBand (normalizedHeight ω) x (t - 2) (2 * t - 2)
  have hcard : s.card = planarSameScaleCount (normalizedHeight ω) x t :=
    physicalComponentBand_card _ _ _ _
  have hmem (C : Comp (normalizedHeight ω)) :
      C ∈ s ↔ G.Active C x ∧ t - 2 < G.radius C ∧ G.radius C ≤ 2 * t - 2 :=
    physicalComponentBand_mem_iff E x _ _ C
  by_cases hne : s.Nonempty
  · have hs : G.FiniteActiveAt s x := fun C => ((hmem C.1).mp C.2).1
    have hinterval : G.IntervalClosedAt s x := by
      intro C D F hC hD hCa hDa hFa hCF hFD
      exact (hmem F).mpr ⟨hFa,
        (((hmem C).mp hC).2.1).trans_le (G.radius_le_of_prec N hCa hFa hCF),
        (G.radius_le_of_prec N hFa hDa hFD).trans ((hmem D).mp hD).2.2⟩
    have hscale (C : Comp (normalizedHeight ω)) (hC : C ∈ s) :
        t - 2 < G.radius C ∧ G.radius C ≤ 2 * t := by
      obtain ⟨_, hlo, hup⟩ := (hmem C).mp hC
      exact ⟨hlo, hup.trans (show 2 * t - 2 ≤ 2 * t by linarith)⟩
    rw [← hcard]
    exact physical_nonempty_orderedCrossingFamily_of_radius_bounds E N x ht s hne hs
      hinterval hscale
  · have hzero : s.card = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    rw [← hcard, hzero]
    exact ⟨0, 1, Or.inl rfl, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- The real planar-radius count is bounded by the actual ordered crossing
counts of the four manuscript rectangles. -/
theorem planarSameScaleCount_le_two_add_actualOrderedCrossingZ
    (ω : Environment) (x : Lattice) {t : ℝ} (ht : 32 ≤ t) :
    ∃ d : Fin 4, planarSameScaleCount (normalizedHeight ω) x t ≤
      2 + actualOrderedCrossingZ ω x t d ∧
      2 + actualOrderedCrossingZ ω x t d ≤ 2 + ∑ d', actualOrderedCrossingZ ω x t d' := by
  let E := fun C : Comp (normalizedHeight ω) => Classical.choice (nonempty_nativeExteriorEnclosure C)
  have N := physicalGeometry_dkklm_of_enclosures (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) E
  obtain ⟨d, sign, hsign, hpaths⟩ := planarSameScaleCount_orderedCrossingFamily E N x ht
  refine ⟨d, ?_, Nat.add_le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ d)) 2⟩
  exact le_two_add_orderedCrossingCount hsign hpaths

private theorem planarSameScaleCount_le_add_sourceCounts
    (h : Lattice → ℤ) (x : Lattice) {t : ℝ} (ht : 4 ≤ t) :
    planarSameScaleCount h x t ≤ sourceSameScaleCount h x (t / 2) +
      sourceSameScaleCount h x t := by
  have hsub : activeComponentSets h x (t - 2) (2 * t - 2) ⊆
      activeComponentSets h x (t / 2) t ∪ activeComponentSets h x t (2 * t) := by
    intro C hC
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨ha, hact⟩ := Finset.mem_filter.mp ha
    have ho := (mem_rootedSeedCandidates.mp ha).2
    obtain ⟨hfinite, hp, hlo, hup⟩ := rootedActive_iff.mp hact
    by_cases hsmall : dualRadius h a hfinite ≤ t
    · exact Finset.mem_union_left _ (mem_activeComponentSets_of_rootedActive ho
        (rootedActive_iff.mpr ⟨hfinite, hp, by linarith, hsmall⟩))
    · exact Finset.mem_union_right _ (mem_activeComponentSets_of_rootedActive ho
        (rootedActive_iff.mpr ⟨hfinite, hp, lt_of_not_ge hsmall, by linarith⟩))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simp only [card_activeComponentSets] at hc
  simpa only [planarSameScaleCount, sourceSameScaleCount, show 2 * (t / 2) = t by ring] using hc

private theorem planarSameScaleCount_le_small
    (h : Lattice → ℤ) (x : Lattice) {t : ℝ} (ht : t < 4) :
    planarSameScaleCount h x t ≤ 121 := by
  have hceil : ⌈(2 * t - 2) - 1⌉₊ ≤ 5 :=
    Nat.ceil_le.mpr (by push_cast; linarith)
  calc
    _ ≤ (rootedSeedCandidates x (2 * t - 2)).card := rootedShellCount_le_card_seeds _ _ _ _ _
    _ ≤ (centeredFaceBox x 5).card := by
      apply Finset.card_le_card
      intro a ha
      have ha' := (mem_rootedSeedCandidates.mp ha).1
      rw [mem_centeredFaceBox] at ha' ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    _ = _ := by norm_num

/-- The exact planar-radius count has a uniform exponential tail. -/
theorem exists_planarSameScaleCount_tail
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x : Lattice) (t : ℝ), 1 ≤ t → ∀ m : ℕ,
      D.π {ω | m ≤ planarSameScaleCount (normalizedHeight ω) x t} ≤
        ENNReal.ofReal (C * Real.exp (-c * (m : ℝ))) := by
  let A := O1AECount.countData D E
  let C₀ := ComponentCountData.uniformTailPrefactor A
  let c₀ := ComponentCountData.countRate A
  let c := c₀ / 2
  let C := max (2 * C₀) (Real.exp (c * 121))
  have hC₀ : 0 < C₀ := ComponentCountData.uniformTailPrefactor_pos A
  have hc₀ : 0 < c₀ := ComponentCountData.countRate_pos A
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := (Real.exp_pos _).trans_le (le_max_right _ _)
  refine ⟨C, c, hC, hc, fun x t ht m => ?_⟩
  by_cases hlarge : 4 ≤ t
  · let k := (m + 1) / 2
    have hk₀ : m ≤ 2 * k := by dsimp [k]; omega
    have hk : (m : ℝ) / 2 ≤ (k : ℝ) := by
      have hkR : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk₀
      linarith
    let A₁ := {ω : Environment | k ≤ sourceSameScaleCount (normalizedHeight ω) x (t / 2)}
    let A₂ := {ω : Environment | k ≤ sourceSameScaleCount (normalizedHeight ω) x t}
    have hsub : {ω : Environment | m ≤ planarSameScaleCount (normalizedHeight ω) x t} ⊆
        A₁ ∪ A₂ := by
      intro ω hω
      have hbound := planarSameScaleCount_le_add_sourceCounts (normalizedHeight ω) x hlarge
      by_contra! hn
      have h₁ : sourceSameScaleCount (normalizedHeight ω) x (t / 2) < k := by
        exact Nat.lt_of_not_ge (fun hh => hn (Or.inl hh))
      have h₂ : sourceSameScaleCount (normalizedHeight ω) x t < k := by
        exact Nat.lt_of_not_ge (fun hh => hn (Or.inr hh))
      change m ≤ planarSameScaleCount (normalizedHeight ω) x t at hω
      dsimp [k] at h₁ h₂
      omega
    have h₁ := O1AECount.measure_sourceSameScaleCount_ge_le_exp D E hcross x
      (t := t / 2) (by linarith) k
    have h₂ := O1AECount.measure_sourceSameScaleCount_ge_le_exp D E hcross x ht k
    calc
      _ ≤ D.π (A₁ ∪ A₂) := measure_mono hsub
      _ ≤ D.π A₁ + D.π A₂ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (C₀ * Real.exp (-c₀ * (k : ℝ))) +
          ENNReal.ofReal (C₀ * Real.exp (-c₀ * (k : ℝ))) := add_le_add h₁ h₂
      _ = ENNReal.ofReal ((2 * C₀) * Real.exp (-c₀ * (k : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr _) (by positivity) hC.le
        dsimp [c]
        linarith only [mul_le_mul_of_nonneg_left hk hc₀.le]
  · by_cases hm : m ≤ 121
    · have hmR : (m : ℝ) ≤ 121 := by exact_mod_cast hm
      have hbound : 1 ≤ C * Real.exp (-c * (m : ℝ)) := by
        calc
          1 = Real.exp (c * (m : ℝ)) * Real.exp (-c * (m : ℝ)) := by
            rw [← Real.exp_add, show c * (m : ℝ) + (-c) * m = 0 by ring, Real.exp_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmR hc.le)).trans
              (le_max_right _ _)) (Real.exp_nonneg _)
      calc
        _ ≤ D.π Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
        _ ≤ _ := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hbound
    · have hempty : {ω : Environment | m ≤ planarSameScaleCount (normalizedHeight ω) x t} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hω
        exact hm (hω.trans (planarSameScaleCount_le_small _ _ (lt_of_not_ge hlarge)))
      rw [hempty, measure_empty]
      exact zero_le

/-- The same uniform count moments hold at the manuscript's planar radii. -/
theorem exists_uniform_planarSameScaleCount_momentBound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Lattice) (t : ℝ), 1 ≤ t →
      (∫ ω, (planarSameScaleCount (normalizedHeight ω) x t : ℝ) ^ p ∂D.π) ≤ C := by
  obtain ⟨C, c, hC, hc, htail⟩ := exists_planarSameScaleCount_tail D E hcross
  let T (x : Lattice) (t : ℝ) (ht : 1 ≤ t) : NatExponentialTail Environment D.π := {
    N := fun ω => planarSameScaleCount (normalizedHeight ω) x t
    measurable_N := measurable_planarSameScaleCount x t
    C := C
    c := c
    C_pos := hC
    c_pos := hc
    tail := htail x t ht }
  refine ⟨(T 0 1 le_rfl).momentBound p, (T 0 1 le_rfl).momentBound_pos p, ?_⟩
  intro x t ht
  have hbound : (T x t ht).momentBound p = (T 0 1 le_rfl).momentBound p := by
    simp only [NatExponentialTail.momentBound, NatExponentialTail.polynomialFactor,
      NatExponentialTail.exponentialMomentBound, NatExponentialTail.weightedTailSum,
      NatExponentialTail.rho, T]
  rw [← hbound]
  exact (T x t ht).integral_moment_le p

end
end SquareIce.TorusLimit
