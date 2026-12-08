import SquareIce.Components.O1AEPhysicalCountMoments
import SquareIce.TorusLimit.PlanarDualRadius

/-!
# Uniform counts at the radius of the filled planar region

We use the same component classes at the planar and lattice radii.
For a planar radius band `(t, 2t]` at large scales, two lattice bands
suffice. A finite box bounds the count at the remaining scales.
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set
open scoped ENNReal Classical

namespace SquareIce.TorusLimit

open InfiniteVolume Components

noncomputable section

private def activeComponentSets (h : Lattice → ℤ) (x : Lattice) (r R : ℝ) :
    Finset (Set Lattice) :=
  ((rootedSeedCandidates x R).filter (fun a => RootedActive h a x r R)).image
    (complementComponent h)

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
        nlinarith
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
  exact (T x t ht).integral_moment_le p

end
end SquareIce.TorusLimit
